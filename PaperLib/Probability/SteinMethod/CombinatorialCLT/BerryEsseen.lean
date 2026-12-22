module

public import PaperLib.Probability.SteinMethod.CombinatorialCLT.SubmatrixConcentration
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Bolthausen's Combinatorial Central Limit Theorem (Explicit Berry–Esseen Bound)

Quantitative Kolmogorov–Smirnov normal approximation for linear permutation statistics
$W(\pi) = \sum_{i = 1}^n a_{i, \pi(i)}$ associated with a doubly centered real $n \times n$ matrix
$a : \mathrm{Fin}\ n \to \mathrm{Fin}\ n \to \mathbb{R}$ under `Equiv.Perm.uniformMeasure (Fin n)`.

Combining Bolthausen's conditional-swap Stein identity (`ConditionalSwap`), the conditional
complementary-submatrix $L^1$ and interval concentration bounds (`SubmatrixConcentration`), and the
indicator normal Stein solution (`NormalEquation.Basic`), we establish the universal Berry–Esseen
inequality with explicit constant `451`.

## Main declarations

- `ProbabilityTheory.bolthausen_combinatorial_clt`: unit-variance Berry–Esseen bound
  `kolmogorovSmirnovDist ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a))
    (gaussianReal 0 1) ≤ (451 / (n : ℝ)) * ∑ i, ∑ j, |a i j| ^ 3`
  for $n \ge 2$, doubly centered $a$, and $\sum_{i, j} a_{i, j}^2 = n - 1$.
- `ProbabilityTheory.bolthausen_combinatorial_clt_general`: general positive-variance standardized
  Berry–Esseen bound against `gaussianReal 0 1` for $\sigma > 0$ with
  $(1 / (n - 1)) \sum_{i, j} a_{i, j}^2 = \sigma^2$.
- `ProbabilityTheory.bolthausen_combinatorial_clt_gaussianReal`: unstandardized Berry–Esseen bound
  comparing `(Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a)` directly against
  `gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩`.
- `ProbabilityTheory.bolthausen_combinatorial_clt_fin_two_witness`: concrete nontrivial $n = 2$
  witness under standard Lean axioms.

## References

* Pandelis Dodos, Konstantinos Tyros, *Anticoncentration and Berry–Esseen bounds for random
  tensors*, arXiv:2205.00708 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Finset NNReal Topology

namespace ProbabilityTheory

section IndicatorSteinSolution

private def indSteinSol (x w : ℝ) : ℝ :=
  if w ≤ x then
    Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w *
      (1 - cdf (gaussianReal 0 1) x)
  else
    Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) x *
      (1 - cdf (gaussianReal 0 1) w)

private def indSteinDeriv (x w : ℝ) : ℝ :=
  w * indSteinSol x w + (if w ≤ x then (1 : ℝ) else 0) - cdf (gaussianReal 0 1) x

private lemma indSteinSol_diag (x : ℝ) :
    indSteinSol x x = Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) *
      cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) x) := by
  simp [indSteinSol]

private lemma indSteinSol_continuous (x : ℝ) : Continuous (indSteinSol x) := by
  have hc_cdf : Continuous (fun w : ℝ ↦ (cdf (gaussianReal 0 1) w : ℝ)) :=
    Differentiable.continuous fun w ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).differentiableAt
  have hL : Continuous (fun w : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
      cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) x)) := by fun_prop
  have hR : Continuous (fun w : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
      cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) w)) := by fun_prop
  exact Continuous.if_le hL hR continuous_id continuous_const fun w hw ↦ by subst hw; ring

private lemma sqrt_two_pi_mul_cdf_eq_integral_Iic (w : ℝ) :
    Real.sqrt (2 * Real.pi) * cdf (gaussianReal 0 1) w = ∫ u in Iic w, Real.exp (-(u ^ 2 / 2)) := by
  have hc : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero w,
    ← TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero w]
  simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← integral_const_mul]
  field_simp [hc]

private lemma sqrt_two_pi_mul_one_sub_cdf_eq_integral_Ioi (w : ℝ) :
    Real.sqrt (2 * Real.pi) * (1 - cdf (gaussianReal 0 1) w) =
      ∫ u in Ioi w, Real.exp (-(u ^ 2 / 2)) := by
  have hc : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsym := TauCeti.Probability.cdf_gaussianReal_zero_one_neg w
  have hm := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero w
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one] at hm
  rw [show 1 - (cdf (gaussianReal 0 1) w : ℝ) = ∫ u in Ioi w, gaussianPDFReal 0 1 u by linarith]
  simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← integral_const_mul]
  field_simp [hc]

private lemma hasDerivAt_sqrt_two_pi_mul_exp_half_sq (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2))
      (Real.sqrt (2 * Real.pi) * (w * Real.exp (w ^ 2 / 2))) w := by
  convert (((hasDerivAt_pow 2 w).div_const 2).exp.const_mul (Real.sqrt (2 * Real.pi))) using 1
  ring

private lemma sqrt_two_pi_exp_mul_gaussianPDFReal_zero_one (w : ℝ) :
    Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * gaussianPDFReal 0 1 w = 1 := by
  have hc : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : Real.exp (w ^ 2 / 2) * Real.exp (-(w ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc _ = (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (w ^ 2 / 2) * Real.exp (-(w ^ 2 / 2))) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hc, hexp, one_mul]

private lemma hasDerivAt_exp_mul_cdf (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) *
        cdf (gaussianReal 0 1) t)
      (w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w) + 1) w := by
  have hd := (hasDerivAt_sqrt_two_pi_mul_exp_half_sq w).mul
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w)
  refine hd.congr_deriv ?_
  linear_combination sqrt_two_pi_exp_mul_gaussianPDFReal_zero_one w

private lemma hasDerivAt_exp_mul_one_sub_cdf (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) *
        (1 - cdf (gaussianReal 0 1) t))
      (w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
        (1 - cdf (gaussianReal 0 1) w)) - 1) w := by
  have hd := (hasDerivAt_sqrt_two_pi_mul_exp_half_sq w).mul
    ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).const_sub 1)
  refine hd.congr_deriv ?_
  linear_combination -sqrt_two_pi_exp_mul_gaussianPDFReal_zero_one w

private lemma indSteinSol_hasDerivAt_of_lt {x w : ℝ} (hw : w < x) :
    HasDerivAt (indSteinSol x) (indSteinDeriv x w) w := by
  have h1 := (hasDerivAt_exp_mul_cdf w).mul_const (1 - (cdf (gaussianReal 0 1) x : ℝ))
  have hev : indSteinSol x =ᶠ[𝓝 w] fun t ↦
      (Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) * cdf (gaussianReal 0 1) t) *
        (1 - cdf (gaussianReal 0 1) x) :=
    Filter.eventually_of_mem (Iio_mem_nhds hw) fun _ ht ↦ by simp [indSteinSol, ht.le]
  refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [indSteinDeriv, indSteinSol, ite_eq_left hw.le]; ring

private lemma indSteinSol_hasDerivAt_of_gt {x w : ℝ} (hw : x < w) :
    HasDerivAt (indSteinSol x) (indSteinDeriv x w) w := by
  have h1 := (hasDerivAt_exp_mul_one_sub_cdf w).mul_const (cdf (gaussianReal 0 1) x : ℝ)
  have hev : indSteinSol x =ᶠ[𝓝 w] fun t ↦
      (Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) t)) *
        cdf (gaussianReal 0 1) x :=
    Filter.eventually_of_mem (Ioi_mem_nhds hw) fun _ (ht : x < _) ↦ by
      simp only [indSteinSol, ite_eq_right (not_le.mpr ht)]; ring
  refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [indSteinDeriv, indSteinSol, ite_eq_right (not_le.mpr hw)]; ring

private lemma one_add_mul_exp_cdf_nonneg (w : ℝ) :
    0 ≤ w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w) + 1 := by
  by_cases hw : 0 ≤ w
  · have hpos : 0 ≤ cdf (gaussianReal 0 1) w :=
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w).le
    positivity
  · push Not at hw
    have h1 := neg_mul_exp_setIntegral_Iic_exp_neg_half_sq_le_one w
    rw [← sqrt_two_pi_mul_cdf_eq_integral_Iic] at h1
    linarith [show (-w) * Real.exp (w ^ 2 / 2) *
      (Real.sqrt (2 * Real.pi) * cdf (gaussianReal 0 1) w) =
      -(w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w)) by ring]

private lemma mul_exp_one_sub_cdf_le_one (w : ℝ) :
    w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w)) ≤ 1 := by
  by_cases hw : w ≤ 0
  · have : 0 ≤ 1 - (cdf (gaussianReal 0 1) w : ℝ) :=
      sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le
    have hnn : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
        (1 - cdf (gaussianReal 0 1) w) := by positivity
    nlinarith
  · push Not at hw
    have h1 := mul_exp_setIntegral_Ioi_exp_neg_half_sq_le_one w
    rw [← sqrt_two_pi_mul_one_sub_cdf_eq_integral_Ioi] at h1
    linarith [show w * Real.exp (w ^ 2 / 2) *
      (Real.sqrt (2 * Real.pi) * (1 - cdf (gaussianReal 0 1) w)) =
      w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
        (1 - cdf (gaussianReal 0 1) w)) by ring]

private lemma mono_exp_mul_cdf :
    Monotone (fun w : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
      cdf (gaussianReal 0 1) w) := by
  refine monotone_of_deriv_nonneg (fun w ↦ (hasDerivAt_exp_mul_cdf w).differentiableAt) fun w ↦ ?_
  rw [(hasDerivAt_exp_mul_cdf w).deriv]; exact one_add_mul_exp_cdf_nonneg w

private lemma anti_exp_mul_one_sub_cdf :
    Antitone (fun w : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
      (1 - cdf (gaussianReal 0 1) w)) := by
  refine antitone_of_deriv_nonpos
    (fun w ↦ (hasDerivAt_exp_mul_one_sub_cdf w).differentiableAt) fun w ↦ ?_
  rw [(hasDerivAt_exp_mul_one_sub_cdf w).deriv]; linarith [mul_exp_one_sub_cdf_le_one w]

private lemma indSteinSol_bounds (x w : ℝ) :
    0 < indSteinSol x w ∧ indSteinSol x w ≤ 3 / 2 := by
  have hΦ_pos : ∀ t, 0 < (cdf (gaussianReal 0 1) t : ℝ) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
  have hΦ_lt1 : ∀ t, (cdf (gaussianReal 0 1) t : ℝ) < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero
  have hsqrt_le : Real.sqrt (Real.pi / 2) ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by linarith [Real.pi_le_four]⟩
  have hdiag_le : indSteinSol x x ≤ Real.sqrt (Real.pi / 2) := by
    rw [indSteinSol_diag]
    by_cases hx : 0 ≤ x
    · have h1 := exp_mul_setIntegral_Ioi_exp_neg_half_sq_le_sqrt_pi_div_two hx
      rw [← sqrt_two_pi_mul_one_sub_cdf_eq_integral_Ioi] at h1
      have hΦ1 : (cdf (gaussianReal 0 1) x : ℝ) ≤ 1 := (hΦ_lt1 x).le
      calc Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x *
              (1 - cdf (gaussianReal 0 1) x)
          ≤ Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * 1 *
              (1 - cdf (gaussianReal 0 1) x) := by gcongr
        _ = Real.exp (x ^ 2 / 2) * (Real.sqrt (2 * Real.pi) *
              (1 - cdf (gaussianReal 0 1) x)) := by ring
        _ ≤ Real.sqrt (Real.pi / 2) := h1
    · push Not at hx
      have h1 := exp_mul_setIntegral_Iic_exp_neg_half_sq_le_sqrt_pi_div_two hx.le
      rw [← sqrt_two_pi_mul_cdf_eq_integral_Iic] at h1
      have h1sub : 1 - (cdf (gaussianReal 0 1) x : ℝ) ≤ 1 := by linarith [hΦ_pos x]
      have h0 : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) *
          cdf (gaussianReal 0 1) x := by have := (hΦ_pos x).le; positivity
      calc Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x *
              (1 - cdf (gaussianReal 0 1) x)
          ≤ Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x * 1 :=
            mul_le_mul_of_nonneg_left h1sub h0
        _ = Real.exp (x ^ 2 / 2) * (Real.sqrt (2 * Real.pi) *
              cdf (gaussianReal 0 1) x) := by ring
        _ ≤ Real.sqrt (Real.pi / 2) := h1
  by_cases hwx : w ≤ x
  · constructor
    · simp only [indSteinSol, ite_eq_left hwx]
      have := hΦ_pos w; have : 0 < 1 - (cdf (gaussianReal 0 1) x : ℝ) := sub_pos.mpr (hΦ_lt1 x)
      positivity
    · have hle : indSteinSol x w ≤ indSteinSol x x := by
        rw [indSteinSol_diag]; simp only [indSteinSol, ite_eq_left hwx]
        exact mul_le_mul_of_nonneg_right (mono_exp_mul_cdf hwx) (sub_nonneg.mpr (hΦ_lt1 x).le)
      exact (hle.trans hdiag_le).trans hsqrt_le
  · push Not at hwx
    constructor
    · simp only [indSteinSol, ite_eq_right (not_le.mpr hwx)]
      have := hΦ_pos x; have : 0 < 1 - (cdf (gaussianReal 0 1) w : ℝ) := sub_pos.mpr (hΦ_lt1 w)
      positivity
    · have hle : indSteinSol x w ≤ indSteinSol x x := by
        rw [indSteinSol_diag]; simp only [indSteinSol, ite_eq_right (not_le.mpr hwx)]
        calc Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) x *
                (1 - cdf (gaussianReal 0 1) w)
            = (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
                (1 - cdf (gaussianReal 0 1) w)) * cdf (gaussianReal 0 1) x := by ring
          _ ≤ (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) *
                (1 - cdf (gaussianReal 0 1) x)) * cdf (gaussianReal 0 1) x :=
              mul_le_mul_of_nonneg_right (anti_exp_mul_one_sub_cdf hwx.le) (hΦ_pos x).le
          _ = Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x *
                (1 - cdf (gaussianReal 0 1) x) := by ring
      exact (hle.trans hdiag_le).trans hsqrt_le

private lemma abs_indSteinDeriv_le_one (x w : ℝ) : |indSteinDeriv x w| ≤ 1 := by
  have hΦ_pos : ∀ t, 0 < (cdf (gaussianReal 0 1) t : ℝ) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
  have hΦ_lt1 : ∀ t, (cdf (gaussianReal 0 1) t : ℝ) < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero
  have hΦ_mono : Monotone (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
  by_cases hwx : w ≤ x
  · simp only [indSteinDeriv, indSteinSol, ite_eq_left hwx]
    have h1sub_nn : 0 ≤ 1 - (cdf (gaussianReal 0 1) x : ℝ) := sub_nonneg.mpr (hΦ_lt1 x).le
    have hlo : 0 ≤ w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
        cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) x)) + 1 -
        cdf (gaussianReal 0 1) x := by
      have h1 := one_add_mul_exp_cdf_nonneg w
      nlinarith
    have hhi : w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
        cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) x)) + 1 -
        cdf (gaussianReal 0 1) x ≤ 1 := by
      by_cases hw0 : w ≤ 0
      · have hprod_nn : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
            cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) x) := by
          have := (hΦ_pos w).le; positivity
        nlinarith [hΦ_pos x]
      · push Not at hw0
        have h1sub_le : 1 - (cdf (gaussianReal 0 1) x : ℝ) ≤ 1 - cdf (gaussianReal 0 1) w := by
          linarith [hΦ_mono hwx]
        have hbase : 0 ≤ w * Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
            cdf (gaussianReal 0 1) w := by have := (hΦ_pos w).le; positivity
        have hstep1 : w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
              cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) x)) ≤
            (w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
              (1 - cdf (gaussianReal 0 1) w))) * cdf (gaussianReal 0 1) w := by
          calc _ = (w * Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
                  cdf (gaussianReal 0 1) w) * (1 - cdf (gaussianReal 0 1) x) := by ring
            _ ≤ (w * Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
                  cdf (gaussianReal 0 1) w) * (1 - cdf (gaussianReal 0 1) w) :=
                mul_le_mul_of_nonneg_left h1sub_le hbase
            _ = _ := by ring
        have hstep2 : (w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
              (1 - cdf (gaussianReal 0 1) w))) * cdf (gaussianReal 0 1) w ≤
            cdf (gaussianReal 0 1) w := by
          nlinarith [mul_exp_one_sub_cdf_le_one w, hΦ_pos w]
        linarith
    exact abs_le.mpr ⟨by linarith, hhi⟩
  · push Not at hwx
    simp only [indSteinDeriv, indSteinSol, ite_eq_right (not_le.mpr hwx)]
    have hhi : w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
        cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) w)) + 0 -
        cdf (gaussianReal 0 1) x ≤ 0 := by
      have h1 := mul_exp_one_sub_cdf_le_one w
      nlinarith [hΦ_pos x]
    have hlo : -1 ≤ w * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
        cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) w)) + 0 -
        cdf (gaussianReal 0 1) x := by
      by_cases hw0 : 0 ≤ w
      · have hprod_nn : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
            cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) w) := by
          have := (hΦ_pos x).le
          have : 0 ≤ 1 - (cdf (gaussianReal 0 1) w : ℝ) := sub_nonneg.mpr (hΦ_lt1 w).le
          positivity
        nlinarith [hΦ_lt1 x]
      · push Not at hw0
        have hΦxw : (cdf (gaussianReal 0 1) x : ℝ) ≤ cdf (gaussianReal 0 1) w := hΦ_mono hwx.le
        have h1sub : 0 ≤ 1 - (cdf (gaussianReal 0 1) w : ℝ) := sub_nonneg.mpr (hΦ_lt1 w).le
        have hnw : 0 ≤ -w := by linarith
        have hbase : 0 ≤ (-w) * Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
            (1 - cdf (gaussianReal 0 1) w) := by positivity
        have hstep1 : (-w) * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
              cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) w)) ≤
            ((-w) * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
              cdf (gaussianReal 0 1) w)) * (1 - cdf (gaussianReal 0 1) w) := by
          calc _ = ((-w) * Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
                  (1 - cdf (gaussianReal 0 1) w)) * cdf (gaussianReal 0 1) x := by ring
            _ ≤ ((-w) * Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
                  (1 - cdf (gaussianReal 0 1) w)) * cdf (gaussianReal 0 1) w :=
                mul_le_mul_of_nonneg_left hΦxw hbase
            _ = _ := by ring
        have hstep2 : ((-w) * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) *
              cdf (gaussianReal 0 1) w)) * (1 - cdf (gaussianReal 0 1) w) ≤
            1 - cdf (gaussianReal 0 1) w := by
          have h1 := one_add_mul_exp_cdf_nonneg w
          nlinarith
        linarith
    exact abs_le.mpr ⟨hlo, by linarith⟩

private lemma measurable_indSteinDeriv (x : ℝ) : Measurable (indSteinDeriv x) := by
  unfold indSteinDeriv
  have hc : Measurable (indSteinSol x) := (indSteinSol_continuous x).measurable
  have h_ind : Measurable (fun w : ℝ ↦ if w ≤ x then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  exact ((measurable_id.mul hc).add h_ind).sub measurable_const

private lemma indSteinDeriv_intervalIntegrable (x a b : ℝ) :
    IntervalIntegrable (indSteinDeriv x) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ))
    (intervalIntegrable_const (c := (1 : ℝ))) (measurable_indSteinDeriv x).aestronglyMeasurable ?_
  exact ae_of_all _ fun w ↦ by dsimp only; rw [Real.norm_eq_abs]; exact abs_indSteinDeriv_le_one x w

private lemma indSteinSol_sub_eq_integral_of_le {x a b : ℝ} (hab : a ≤ b) :
    indSteinSol x b - indSteinSol x a = ∫ y in a..b, indSteinDeriv x y := by
  have hsub_piece : ∀ {u v : ℝ}, u ≤ v → (v ≤ x ∨ x ≤ u) →
      indSteinSol x v - indSteinSol x u = ∫ y in u..v, indSteinDeriv x y := by
    intro u v huv hside
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
        (indSteinSol_continuous x).continuousOn (fun y hy ↦ ?_)
        (indSteinDeriv_intervalIntegrable x u v)
      rcases hside with hvx | hxu
      · exact indSteinSol_hasDerivAt_of_lt (hy.2.trans_le hvx)
      · exact indSteinSol_hasDerivAt_of_gt (hxu.trans_lt hy.1)
  by_cases hbx : b ≤ x
  · exact hsub_piece hab (Or.inl hbx)
  · by_cases hxa : x ≤ a
    · exact hsub_piece hab (Or.inr hxa)
    · push Not at hbx hxa
      have h1 := hsub_piece hxa.le (Or.inl le_rfl)
      have h2 := hsub_piece hbx.le (Or.inr le_rfl)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (indSteinDeriv_intervalIntegrable x a x) (indSteinDeriv_intervalIntegrable x x b)
      linarith

private lemma abs_indSteinSol_sub_le (x a b : ℝ) :
    |indSteinSol x b - indSteinSol x a| ≤ |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (indSteinSol x b), abs_sub_comm b a]
    exact this b a (le_of_not_ge hab)
  rw [indSteinSol_sub_eq_integral_of_le hab, abs_of_nonneg (sub_nonneg.mpr hab)]
  calc |∫ y in a..b, indSteinDeriv x y|
      ≤ ∫ y in a..b, |indSteinDeriv x y| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _ in a..b, (1 : ℝ) := intervalIntegral.integral_mono_on hab
          (indSteinDeriv_intervalIntegrable x a b).abs (intervalIntegrable_const (c := (1 : ℝ)))
          fun y _ ↦ abs_indSteinDeriv_le_one x y
    _ = b - a := by simp

private def jumpInterval (x d : ℝ) : Set ℝ :=
  if 0 ≤ d then Icc (x - d) x else Icc x (x - d)

private lemma indSteinSol_taylor_remainder_le (x w d : ℝ) :
    |indSteinSol x (w + d) - indSteinSol x w - d * indSteinDeriv x w| ≤
      (1 / 2 : ℝ) * (3 / 2 + |w|) * d ^ 2 +
        |d| * (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w := by
  rcases eq_or_lt_of_le (abs_nonneg d) with hd0 | hd_pos
  · have hd : d = 0 := abs_eq_zero.mp hd0.symm
    subst hd; simp
  have hint_diff : indSteinSol x (w + d) - indSteinSol x w =
      ∫ y in w..(w + d), indSteinDeriv x y := by
    by_cases hd : 0 ≤ d
    · exact indSteinSol_sub_eq_integral_of_le (by linarith)
    · push Not at hd
      have h := indSteinSol_sub_eq_integral_of_le (x := x) (a := w + d) (b := w) (by linarith)
      rw [intervalIntegral.integral_symm]; linarith
  have hint0 : IntervalIntegrable (fun u : ℝ ↦ indSteinDeriv x (w + u * d)) volume 0 1 := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ))
      (intervalIntegrable_const (c := (1 : ℝ)))
      ((measurable_indSteinDeriv x).comp (by fun_prop)).aestronglyMeasurable ?_
    exact ae_of_all _ fun u ↦ by
      dsimp only; rw [Real.norm_eq_abs]; exact abs_indSteinDeriv_le_one x _
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ d * indSteinDeriv x (w + u * d)) volume 0 1 :=
    hint0.const_mul d
  have hchange : (∫ y in w..(w + d), indSteinDeriv x y) =
      ∫ u in (0 : ℝ)..1, d * indSteinDeriv x (w + u * d) := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_add (f := indSteinDeriv x)
      (a := (0 : ℝ)) (b := 1) d w
    rw [show d * 0 + w = w by ring, show d * 1 + w = w + d by ring, smul_eq_mul] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    congr 1 with u; ring
  have hconst_int : d * indSteinDeriv x w =
      ∫ _ in (0 : ℝ)..1, d * indSteinDeriv x w := by simp
  have hrepr : indSteinSol x (w + d) - indSteinSol x w - d * indSteinDeriv x w =
      ∫ u in (0 : ℝ)..1, d * (indSteinDeriv x (w + u * d) - indSteinDeriv x w) := by
    rw [hint_diff, hchange, hconst_int,
      ← intervalIntegral.integral_sub hint1 (intervalIntegrable_const (c := d * indSteinDeriv x w))]
    congr 1 with u; ring
  have hjump_bd : ∀ u ∈ Icc (0 : ℝ) 1,
      |(if w + u * d ≤ x then (1 : ℝ) else 0) - (if w ≤ x then (1 : ℝ) else 0)| ≤
        (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w := by
    intro u hu
    by_cases hwJ : w ∈ jumpInterval x d
    · rw [Set.indicator_of_mem hwJ]
      by_cases h1 : w + u * d ≤ x <;> by_cases h2 : w ≤ x <;> simp [h1, h2]
    · rw [Set.indicator_of_notMem hwJ]
      have hsame : (w + u * d ≤ x) ↔ (w ≤ x) := by
        by_cases hd : 0 ≤ d
        · simp only [jumpInterval, ite_eq_left hd, mem_Icc, not_and_or, not_le] at hwJ
          rcases hwJ with hlt | hgt
          · exact ⟨fun _ ↦ by linarith, fun _ ↦ by nlinarith [hu.1, hu.2]⟩
          · exact ⟨fun h ↦ absurd h (not_le.mpr (by nlinarith [hu.1, hu.2])),
              fun h ↦ absurd h (not_le.mpr hgt)⟩
        · push Not at hd
          simp only [jumpInterval, ite_eq_right (not_le.mpr hd), mem_Icc, not_and_or, not_le]
            at hwJ
          rcases hwJ with hlt | hgt
          · exact ⟨fun _ ↦ hlt.le, fun _ ↦ by nlinarith [hu.1, hu.2]⟩
          · exact ⟨fun h ↦ absurd h (not_le.mpr (by nlinarith [hu.1, hu.2])),
              fun h ↦ absurd h (by linarith)⟩
      by_cases h2 : w ≤ x
      · simp [h2, hsame.mpr h2]
      · simp [h2, mt hsame.mp h2]
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
      |d * (indSteinDeriv x (w + u * d) - indSteinDeriv x w)| ≤
        |d| * ((3 / 2 + |w|) * |d| * u +
          (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w) := by
    intro u hu
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg d)
    have hdiff_eq : indSteinDeriv x (w + u * d) - indSteinDeriv x w =
        u * d * indSteinSol x (w + u * d) +
        w * (indSteinSol x (w + u * d) - indSteinSol x w) +
        ((if w + u * d ≤ x then (1 : ℝ) else 0) - (if w ≤ x then (1 : ℝ) else 0)) := by
      simp only [indSteinDeriv]; ring
    have hb1 : |u * d * indSteinSol x (w + u * d)| ≤ (3 / 2 : ℝ) * |d| * u := by
      have hsol := indSteinSol_bounds x (w + u * d)
      have hud : 0 ≤ u * |d| := mul_nonneg hu.1 (abs_nonneg d)
      rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_pos hsol.1]
      nlinarith
    have hb2 : |w * (indSteinSol x (w + u * d) - indSteinSol x w)| ≤ |w| * |d| * u := by
      rw [abs_mul]
      have hlip := abs_indSteinSol_sub_le x w (w + u * d)
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1] at hlip
      calc |w| * |indSteinSol x (w + u * d) - indSteinSol x w|
          ≤ |w| * (u * |d|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg w)
        _ = |w| * |d| * u := by ring
    have hb3 := hjump_bd u hu
    have htri : |indSteinDeriv x (w + u * d) - indSteinDeriv x w| ≤
        |u * d * indSteinSol x (w + u * d)| +
        |w * (indSteinSol x (w + u * d) - indSteinSol x w)| +
        |(if w + u * d ≤ x then (1 : ℝ) else 0) - (if w ≤ x then (1 : ℝ) else 0)| := by
      rw [hdiff_eq]
      linarith [abs_add_le (u * d * indSteinSol x (w + u * d) +
          w * (indSteinSol x (w + u * d) - indSteinSol x w))
          ((if w + u * d ≤ x then (1 : ℝ) else 0) - (if w ≤ x then (1 : ℝ) else 0)),
        abs_add_le (u * d * indSteinSol x (w + u * d))
          (w * (indSteinSol x (w + u * d) - indSteinSol x w))]
    linarith
  have hint_abs : IntervalIntegrable
      (fun u : ℝ ↦ |d * (indSteinDeriv x (w + u * d) - indSteinDeriv x w)|) volume 0 1 := by
    have h0 := (hint1.sub (intervalIntegrable_const (c := d * indSteinDeriv x w))).abs
    convert h0 using 2 with u; rw [mul_sub]
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ (3 / 2 + |w|) * |d| * u) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint_c : IntervalIntegrable
      (fun _ : ℝ ↦ (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w) volume 0 1 :=
    intervalIntegrable_const (c := (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w)
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ ↦ |d| * ((3 / 2 + |w|) * |d| * u +
        (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w)) volume 0 1 :=
    (hint_u.add hint_c).const_mul |d|
  rw [hrepr]
  calc |∫ u in (0 : ℝ)..1, d * (indSteinDeriv x (w + u * d) - indSteinDeriv x w)|
      ≤ ∫ u in (0 : ℝ)..1, |d * (indSteinDeriv x (w + u * d) - indSteinDeriv x w)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ u in (0 : ℝ)..1, |d| * ((3 / 2 + |w|) * |d| * u +
          (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w) :=
        intervalIntegral.integral_mono_on zero_le_one hint_abs hint_rhs hpt
    _ = |d| * ∫ u in (0 : ℝ)..1, ((3 / 2 + |w|) * |d| * u +
          (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w) :=
        intervalIntegral.integral_const_mul |d| _
    _ = |d| * ((∫ u in (0 : ℝ)..1, (3 / 2 + |w|) * |d| * u) +
          ∫ _ in (0 : ℝ)..1, (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w) := by
        rw [intervalIntegral.integral_add hint_u hint_c]
    _ = |d| * (((3 / 2 + |w|) * |d|) * (∫ u in (0 : ℝ)..1, u) +
          ∫ _ in (0 : ℝ)..1, (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w) := by
        rw [intervalIntegral.integral_const_mul]
    _ = (1 / 2 : ℝ) * (3 / 2 + |w|) * d ^ 2 +
          |d| * (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w := by
        rw [integral_id, intervalIntegral.integral_const, smul_eq_mul]
        have hsq_d : |d| ^ 2 = d ^ 2 := sq_abs d
        calc |d| * (((3 / 2 + |w|) * |d|) * ((1 ^ 2 - 0 ^ 2) / 2) +
              (1 - 0) * (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w)
            = (1 / 2 : ℝ) * (3 / 2 + |w|) * |d| ^ 2 +
              |d| * (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) w := by ring
          _ = _ := by rw [hsq_d]

end IndicatorSteinSolution

section QuadrupleMatrixSums

private lemma four_term_sq_le (x y z w : ℝ) :
    (x + y - z - w) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + z), sq_nonneg (x + w),
    sq_nonneg (y + z), sq_nonneg (y + w), sq_nonneg (z - w)]

private lemma sum_quad_swap_indices {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, f i k p j =
      ∑ j : Fin n, ∑ p : Fin n, ∑ k : Fin n, ∑ i : Fin n, f i k p j := by
  calc _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ p : Fin n, f i k p j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, f i k p j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, f i k p j := Finset.sum_comm
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, f i k p j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin n, ∑ p : Fin n, ∑ i : Fin n, ∑ k : Fin n, f i k p j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_quad_const_kp {n : ℕ} (g : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ _ : Fin n, ∑ _ : Fin n, ∑ j : Fin n, g i j =
      (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, g i j := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]; ring

private lemma sum_quad_prod {n : ℕ} (g h : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, g i j * h k p =
      (∑ i : Fin n, ∑ j : Fin n, g i j) * ∑ k : Fin n, ∑ p : Fin n, h k p := by
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_mul]
  calc ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, g i j * h k p
      = ∑ k : Fin n, ∑ j : Fin n, ∑ p : Fin n, g i j * h k p :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, g i j * h k p := Finset.sum_comm
    _ = ∑ j : Fin n, g i j * ∑ k : Fin n, ∑ p : Fin n, h k p :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_quad_row_prod {n : ℕ} (g h : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ _ : Fin n, ∑ p : Fin n, ∑ j : Fin n, g i j * h i p =
      (n : ℝ) * ∑ i : Fin n, (∑ j : Fin n, g i j) * ∑ p : Fin n, h i p := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_quad_abs_mul_diff_le {n : ℕ} (hn : 2 ≤ n) (a : Fin n → Fin n → ℝ)
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
      |a i j| * |a i j + a k p - a i p - a k j| ≤ 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpt (i k p j : Fin n) : |a i j| * |a i j + a k p - a i p - a k j| ≤
      a i j ^ 2 + |a i j| * |a k p| + |a i j| * |a i p| + |a i j| * |a k j| := by
    have habs : |a i j + a k p - a i p - a k j| ≤ |a i j| + |a k p| + |a i p| + |a k j| := by
      linarith [abs_sub (a i j + a k p - a i p) (a k j),
        abs_sub (a i j + a k p) (a i p), abs_add_le (a i j) (a k p)]
    have hmul := mul_le_mul_of_nonneg_left habs (abs_nonneg (a i j))
    rw [mul_add, mul_add, mul_add, ← sq, sq_abs] at hmul; exact hmul
  have h1 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, a i j ^ 2 =
      (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by rw [sum_quad_const_kp, hsq]
  have h2 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * |a k p| ≤
      (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    rw [sum_quad_prod, ← sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun _ ↦ (1 : ℝ)) (fun x ↦ |a x.1 x.2|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Fintype.sum_prod_type, sq_abs] at hcs
    rw [hsq] at hcs; linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
  have h3_gen (b : Fin n → Fin n → ℝ) (hsq_b : ∑ i : Fin n, ∑ j : Fin n, b i j ^ 2 = (n : ℝ) - 1) :
      ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |b i j| * |b i p| ≤
        (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    rw [sum_quad_row_prod]; simp_rw [← sq]
    have hrow_sq : ∑ i : Fin n, (∑ j : Fin n, |b i j|) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have h1' (i : Fin n) : (∑ j : Fin n, |b i j|) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, b i j ^ 2 := by
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
            (fun _ ↦ (1 : ℝ)) (fun j ↦ |b i j|)
      exact (Finset.sum_le_sum fun i _ ↦ h1' i).trans_eq (by rw [← Finset.mul_sum, hsq_b])
    calc (n : ℝ) * ∑ i : Fin n, (∑ j : Fin n, |b i j|) ^ 2
        ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left hrow_sq hn_pos.le
      _ = (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by ring
  have h3 := h3_gen a hsq
  have h4 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * |a k j| ≤
      (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    rw [sum_quad_swap_indices]
    exact h3_gen (fun r s ↦ a s r) (by rw [Finset.sum_comm]; exact hsq)
  calc _ ≤ ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
          (a i j ^ 2 + |a i j| * |a k p| + |a i j| * |a i p| + |a i j| * |a k j|) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i k p j
    _ = (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, a i j ^ 2) +
          (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * |a k p|) +
          (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * |a i p|) +
          (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * |a k j|) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by linarith

private lemma sum_quad_abs_mul_diff_sq_le {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
      |a i j| * (a i j + a k p - a i p - a k j) ^ 2 ≤
      16 * (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3 := by
  set Λ : ℝ := ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpt (i k p j : Fin n) : |a i j| * (a i j + a k p - a i p - a k j) ^ 2 ≤
      4 * (|a i j| ^ 3 + |a i j| * a k p ^ 2 + |a i j| * a i p ^ 2 + |a i j| * a k j ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (four_term_sq_le (a i j) (a k p) (a i p) (a k j))
      (abs_nonneg (a i j))
    have hcube : |a i j| * a i j ^ 2 = |a i j| ^ 3 := by rw [← sq_abs (a i j)]; ring
    linarith [show |a i j| * (4 * (a i j ^ 2 + a k p ^ 2 + a i p ^ 2 + a k j ^ 2)) =
      4 * (|a i j| * a i j ^ 2 + |a i j| * a k p ^ 2 +
        |a i j| * a i p ^ 2 + |a i j| * a k j ^ 2) by ring]
  have h1 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| ^ 3 =
      (n : ℝ) ^ 2 * Λ := sum_quad_const_kp _
  have h2 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * a k p ^ 2 ≤
      (n : ℝ) ^ 2 * Λ := by
    rw [sum_quad_prod]
    have hh := sum_abs_mul_sum_sq_le_card_mul_sum_cube (Finset.univ : Finset (Fin n × Fin n))
      (fun x ↦ a x.1 x.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Fintype.sum_prod_type] at hh
    exact hh.trans_eq (by rw [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring])
  have h3_gen (b : Fin n → Fin n → ℝ) :
      ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |b i j| * b i p ^ 2 ≤
        (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |b r s| ^ 3 := by
    rw [sum_quad_row_prod]
    have hrow (i : Fin n) : (∑ j : Fin n, |b i j|) * ∑ p : Fin n, b i p ^ 2 ≤
        (n : ℝ) * ∑ j : Fin n, |b i j| ^ 3 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        sum_abs_mul_sum_sq_le_card_mul_sum_cube (Finset.univ : Finset (Fin n)) (b i)
    calc (n : ℝ) * ∑ i : Fin n, (∑ j : Fin n, |b i j|) * ∑ p : Fin n, b i p ^ 2
        ≤ (n : ℝ) * ∑ i : Fin n, (n : ℝ) * ∑ j : Fin n, |b i j| ^ 3 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i) hn_pos.le
      _ = (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |b r s| ^ 3 := by
          simp_rw [← Finset.mul_sum]; ring
  have h3 := h3_gen a
  have h4 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * a k j ^ 2 ≤
      (n : ℝ) ^ 2 * Λ := by
    rw [sum_quad_swap_indices]
    exact (h3_gen (fun r s ↦ a s r)).trans_eq (by rw [Finset.sum_comm])
  calc _ ≤ ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
          4 * (|a i j| ^ 3 + |a i j| * a k p ^ 2 + |a i j| * a i p ^ 2 + |a i j| * a k j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i k p j
    _ = 4 * ((∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| ^ 3) +
          (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * a k p ^ 2) +
          (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * a i p ^ 2) +
          (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * a k j ^ 2)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 16 * (n : ℝ) ^ 2 * Λ := by linarith

private lemma sum_quad_abs_aij_aip_diff_sq_le {n : ℕ} (hn : 2 ≤ n) (a : Fin n → Fin n → ℝ)
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
      |a i j| * |a i p| * (a i j + a k p - a i p - a k j) ^ 2 ≤
      16 * (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3 := by
  set Λ : ℝ := ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨_, _, _, habs_tot, _, hrow_abs, _⟩ := matrix_entry_norm_bounds hn a hsq
  have hyoung (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      u * v ^ 2 ≤ (1 / 3 : ℝ) * u ^ 3 + (2 / 3 : ℝ) * v ^ 3 := by
    have h1 := mul_nonneg (sq_nonneg (u - v)) (show 0 ≤ u + 2 * v by linarith)
    linarith
  have hpt (i k p j : Fin n) :
      |a i j| * |a i p| * (a i j + a k p - a i p - a k j) ^ 2 ≤
        4 * (|a i j| ^ 3 * |a i p| + |a i p| ^ 3 * |a i j| +
          ((1 / 3 : ℝ) * |a i j| * |a i p| ^ 3 + (2 / 3 : ℝ) * |a i j| * |a k p| ^ 3) +
          ((1 / 3 : ℝ) * |a i j| * |a i p| ^ 3 + (2 / 3 : ℝ) * |a i j| * |a k j| ^ 3)) := by
    have hmul := mul_le_mul_of_nonneg_left (four_term_sq_le (a i j) (a k p) (a i p) (a k j))
      (mul_nonneg (abs_nonneg (a i j)) (abs_nonneg (a i p)))
    have ha1 : |a i j| * |a i p| * a i j ^ 2 = |a i j| ^ 3 * |a i p| := by
      rw [← sq_abs (a i j)]; ring
    have ha2 : |a i j| * |a i p| * a i p ^ 2 = |a i p| ^ 3 * |a i j| := by
      rw [← sq_abs (a i p)]; ring
    have hy (x : ℝ) : |a i j| * |a i p| * x ^ 2 ≤
        (1 / 3 : ℝ) * |a i j| * |a i p| ^ 3 + (2 / 3 : ℝ) * |a i j| * |x| ^ 3 := by
      rw [← sq_abs x]
      have h := mul_le_mul_of_nonneg_left
        (hyoung |a i p| |x| (abs_nonneg _) (abs_nonneg _)) (abs_nonneg (a i j))
      linarith [show |a i j| * (|a i p| * |x| ^ 2) = |a i j| * |a i p| * |x| ^ 2 by ring,
        show |a i j| * ((1 / 3 : ℝ) * |a i p| ^ 3 + (2 / 3 : ℝ) * |x| ^ 3) =
          (1 / 3 : ℝ) * |a i j| * |a i p| ^ 3 + (2 / 3 : ℝ) * |a i j| * |x| ^ 3 by ring]
    have hy1 := hy (a k p)
    have hy2 := hy (a k j)
    linarith [show |a i j| * |a i p| * (4 * (a i j ^ 2 + a k p ^ 2 + a i p ^ 2 + a k j ^ 2)) =
      4 * (|a i j| * |a i p| * a i j ^ 2 + |a i j| * |a i p| * a i p ^ 2 +
        |a i j| * |a i p| * a k p ^ 2 + |a i j| * |a i p| * a k j ^ 2) by ring]
  have hT1_gen (b : Fin n → Fin n → ℝ) (hb : ∀ i : Fin n, ∑ j : Fin n, |b i j| ≤ (n : ℝ)) :
      ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |b i j| ^ 3 * |b i p| ≤
        (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |b r s| ^ 3 := by
    rw [sum_quad_row_prod]
    calc (n : ℝ) * ∑ i : Fin n, (∑ j : Fin n, |b i j| ^ 3) * ∑ p : Fin n, |b i p|
        ≤ (n : ℝ) * ∑ i : Fin n, (∑ j : Fin n, |b i j| ^ 3) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hb i)
              (Finset.sum_nonneg fun _ _ ↦ by positivity)) hn_pos.le
      _ = (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |b r s| ^ 3 := by
          simp_rw [mul_comm _ (n : ℝ), ← Finset.mul_sum]; ring
  have hT1 := hT1_gen a hrow_abs
  have hT2 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i p| ^ 3 * |a i j| ≤
      (n : ℝ) ^ 2 * Λ := by
    have hswap : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i p| ^ 3 * |a i j| =
        ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| ^ 3 * |a i p| :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]; exact hT1
  have hT3 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * |a k p| ^ 3 ≤
      (n : ℝ) ^ 2 * Λ := by
    rw [sum_quad_prod]
    have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    calc (∑ i : Fin n, ∑ j : Fin n, |a i j|) * Λ
        ≤ ((n : ℝ) * ((n : ℝ) - 1)) * Λ := mul_le_mul_of_nonneg_right habs_tot hΛ_nn
      _ ≤ (n : ℝ) ^ 2 * Λ := by nlinarith [mul_nonneg hn_pos.le hΛ_nn]
  have hT4 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * |a k j| ^ 3 ≤
      (n : ℝ) ^ 2 * Λ := by
    obtain ⟨_, _, _, _, _, _, hcol_abs⟩ := matrix_entry_norm_bounds hn a hsq
    rw [sum_quad_swap_indices]
    have htr : ∑ j : Fin n, ∑ p : Fin n, ∑ i : Fin n, ∑ k : Fin n, |a k j| ^ 3 * |a i j| ≤
        (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |a s r| ^ 3 :=
      hT1_gen (fun r s ↦ a s r) hcol_abs
    calc ∑ j : Fin n, ∑ p : Fin n, ∑ k : Fin n, ∑ i : Fin n, |a i j| * |a k j| ^ 3
        = ∑ j : Fin n, ∑ p : Fin n, ∑ i : Fin n, ∑ k : Fin n, |a k j| ^ 3 * |a i j| :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |a s r| ^ 3 := htr
      _ = (n : ℝ) ^ 2 * Λ := by rw [Finset.sum_comm]
  have hpull (c : ℝ) (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
      ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, c * f i k p j =
      c * ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, f i k p j := by
    simp_rw [← Finset.mul_sum]
  have hswap_cubed (i j p : Fin n) : |a i j| * |a i p| ^ 3 = |a i p| ^ 3 * |a i j| :=
    mul_comm _ _
  calc _ ≤ ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
          4 * (|a i j| ^ 3 * |a i p| + |a i p| ^ 3 * |a i j| +
            ((1 / 3 : ℝ) * |a i j| * |a i p| ^ 3 + (2 / 3 : ℝ) * |a i j| * |a k p| ^ 3) +
            ((1 / 3 : ℝ) * |a i j| * |a i p| ^ 3 + (2 / 3 : ℝ) * |a i j| * |a k j| ^ 3)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i k p j
    _ = 4 * ((∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| ^ 3 * |a i p|) +
          (5 / 3 : ℝ) * (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
            |a i p| ^ 3 * |a i j|) +
          (2 / 3 : ℝ) * (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
            |a i j| * |a k p| ^ 3) +
          (2 / 3 : ℝ) * (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
            |a i j| * |a k j| ^ 3)) := by
        rw [hpull 4]; congr 1
        set Q1 := ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| ^ 3 * |a i p|
        set Q2 := ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i p| ^ 3 * |a i j|
        set Q3 := ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * |a k p| ^ 3
        set Q4 := ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, |a i j| * |a k j| ^ 3
        simp only [Finset.sum_add_distrib, hswap_cubed, mul_assoc]
        rw [hpull, hpull, hpull]
        change Q1 + Q2 + ((1 / 3 : ℝ) * Q2 + (2 / 3 : ℝ) * Q3) +
          ((1 / 3 : ℝ) * Q2 + (2 / 3 : ℝ) * Q4) =
          Q1 + (5 / 3 : ℝ) * Q2 + (2 / 3 : ℝ) * Q3 + (2 / 3 : ℝ) * Q4
        ring
    _ ≤ 16 * (n : ℝ) ^ 2 * Λ := by linarith

private lemma sum_quad_abs_aij_akj_diff_sq_le {n : ℕ} (hn : 2 ≤ n) (a : Fin n → Fin n → ℝ)
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
      |a i j| * |a k j| * (a i j + a k p - a i p - a k j) ^ 2 ≤
      16 * (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3 := by
  rw [sum_quad_swap_indices]
  have htr := sum_quad_abs_aij_aip_diff_sq_le hn (fun r s ↦ a s r)
    (by rw [Finset.sum_comm]; exact hsq)
  calc ∑ j : Fin n, ∑ p : Fin n, ∑ k : Fin n, ∑ i : Fin n,
        |a i j| * |a k j| * (a i j + a k p - a i p - a k j) ^ 2
      = ∑ j : Fin n, ∑ p : Fin n, ∑ k : Fin n, ∑ i : Fin n,
          |a i j| * |a k j| * (a i j + a k p - a k j - a i p) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [sub_right_comm]
    _ ≤ 16 * (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |a s r| ^ 3 := htr
    _ = 16 * (n : ℝ) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3 := by rw [Finset.sum_comm]

end QuadrupleMatrixSums

section MainTheorems

private lemma large_n_of_cube_sum_le {n : ℕ} (hn : 2 ≤ n) (a : Fin n → Fin n → ℝ)
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (hγ : (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ≤ 1 / 451) :
    1000 ≤ n ∧ (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ≤ 1 / 100 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set Λ : ℝ := ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hγ100 : Λ / (n : ℝ) ≤ 1 / 100 := by linarith
  obtain ⟨hcube, _, _, _, _, _, _⟩ := matrix_entry_norm_bounds hn a hsq
  have hΛ_le : Λ ≤ (n : ℝ) / 451 := by have := (div_le_iff₀ hn_pos).mp hγ; linarith
  have hpoly : 451 ^ 2 * ((n : ℝ) - 1) ^ 3 ≤ (n : ℝ) ^ 4 := by
    calc 451 ^ 2 * ((n : ℝ) - 1) ^ 3
        ≤ 451 ^ 2 * ((n : ℝ) ^ 2 * Λ ^ 2) := mul_le_mul_of_nonneg_left hcube (by positivity)
      _ ≤ 451 ^ 2 * ((n : ℝ) ^ 2 * ((n : ℝ) / 451) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hΛ_nn hΛ_le 2) (sq_nonneg _)) (by positivity)
      _ = (n : ℝ) ^ 4 := by ring
  have hn1000 : 1000 ≤ n := by
    by_contra hlt; push Not at hlt
    have hnr : (n : ℝ) ≤ 999 := by exact_mod_cast (by omega : n ≤ 999)
    have hnr2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) ^ 2 ≤ 999 * (n : ℝ) := by nlinarith
    have h2 : (n : ℝ) ^ 3 ≤ 999 ^ 2 * (n : ℝ) := by nlinarith
    have h3 : (n : ℝ) ^ 4 ≤ 999 ^ 3 * (n : ℝ) := by nlinarith
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  exact ⟨hn1000, hγ100⟩

private lemma linear_term_error_le {n : ℕ} (hn : 6 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a)
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (hγ : (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ≤ 1 / 100) (x : ℝ) :
    |∫ σ, indSteinDeriv x (permLinearStat a σ) *
        (1 - (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
          a i j * (permLinearStat a (σ * Equiv.swap i (σ⁻¹ j)) - permLinearStat a σ))
        ∂Equiv.Perm.uniformMeasure (Fin n)| ≤
      20 * ((∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨_, hΛ_ge, _, _, _, _, _⟩ := matrix_entry_norm_bounds (by omega : 2 ≤ n) a hsq
  let B_off (σ : Equiv.Perm (Fin n)) : ℝ :=
    ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, a i (σ k) * a k (σ i)
  let D (σ : Equiv.Perm (Fin n)) : ℝ :=
    (1 / (n : ℝ)) * (1 - ∑ i : Fin n, a i (σ i) ^ 2) - (1 / (n : ℝ)) * B_off σ
  have hD_eq (σ : Equiv.Perm (Fin n)) :
      1 - (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
          a i j * (permLinearStat a (σ * Equiv.swap i (σ⁻¹ j)) - permLinearStat a σ) = D σ := by
    rw [bolthausen_linear_term_eq ha hsq σ]; dsimp only [D, B_off]; field_simp [hn_pos.ne']; ring
  have hpt (σ : Equiv.Perm (Fin n)) :
      |indSteinDeriv x (permLinearStat a σ) * D σ| ≤
        (1 / (n : ℝ)) + (1 / (n : ℝ)) * (∑ i : Fin n, a i (σ i) ^ 2) +
          (1 / (n : ℝ)) * |B_off σ| := by
    rw [abs_mul]
    have hd_le := abs_indSteinDeriv_le_one x (permLinearStat a σ)
    have hD_abs : |D σ| ≤
        (1 / (n : ℝ)) + (1 / (n : ℝ)) * (∑ i : Fin n, a i (σ i) ^ 2) +
          (1 / (n : ℝ)) * |B_off σ| := by
      dsimp only [D]
      have h1 : |(1 / (n : ℝ)) * (1 - ∑ i : Fin n, a i (σ i) ^ 2)| ≤
          (1 / (n : ℝ)) + (1 / (n : ℝ)) * (∑ i : Fin n, a i (σ i) ^ 2) := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
        have hsum_nn : 0 ≤ ∑ i : Fin n, a i (σ i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have habs1 : |1 - ∑ i : Fin n, a i (σ i) ^ 2| ≤ 1 + ∑ i : Fin n, a i (σ i) ^ 2 := by
          linarith [abs_sub (1 : ℝ) (∑ i : Fin n, a i (σ i) ^ 2),
            abs_of_pos (zero_lt_one : (0 : ℝ) < 1), abs_of_nonneg hsum_nn]
        linarith [mul_le_mul_of_nonneg_left habs1 (one_div_pos.mpr hn_pos).le]
      have h2 : |(1 / (n : ℝ)) * B_off σ| = (1 / (n : ℝ)) * |B_off σ| := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
      linarith [abs_sub ((1 / (n : ℝ)) * (1 - ∑ i : Fin n, a i (σ i) ^ 2))
        ((1 / (n : ℝ)) * B_off σ)]
    exact (mul_le_mul_of_nonneg_right hd_le (abs_nonneg _)).trans (by linarith)
  have hdiag : (∫ σ, (∑ i : Fin n, a i (σ i) ^ 2) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤ 1 := by
    rw [integral_finsetSum _ fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _]
    conv_lhs => arg 2; ext i; rw [integral_perm_apply i (fun p ↦ a i p ^ 2)]
    rw [← Finset.mul_sum, hsq, one_div_mul_eq_div, div_le_one hn_pos]; linarith
  have hoff_sq := integral_bilinear_off_sq_le hn ha hsq hγ
  have hoff : (∫ σ, |B_off σ| ∂Equiv.Perm.uniformMeasure (Fin n)) ≤ 8 := by
    calc _ ≤ ∫ σ, ((64 + B_off σ ^ 2) / 16) ∂Equiv.Perm.uniformMeasure (Fin n) :=
            integral_mono (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ by
                rw [le_div_iff₀ (by positivity)]
                have := sq_abs (B_off σ); nlinarith [sq_nonneg (|B_off σ| - 8)]
      _ = (64 + ∫ σ, B_off σ ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n)) / 16 := by
          rw [integral_div, integral_add (integrable_const 64)
            (Equiv.Perm.integrable_uniformMeasure _), integral_const, probReal_univ, one_smul]
      _ ≤ (64 + 56) / 16 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 8 := by norm_num
  simp_rw [hD_eq]
  calc _ ≤ ∫ σ, |indSteinDeriv x (permLinearStat a σ) * D σ| ∂Equiv.Perm.uniformMeasure (Fin n) :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ σ, ((1 / (n : ℝ)) + (1 / (n : ℝ)) * (∑ i : Fin n, a i (σ i) ^ 2) +
          (1 / (n : ℝ)) * |B_off σ|) ∂Equiv.Perm.uniformMeasure (Fin n) :=
        integral_mono (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _) hpt
    _ = (1 / (n : ℝ)) +
          (1 / (n : ℝ)) * (∫ σ, (∑ i : Fin n, a i (σ i) ^ 2) ∂Equiv.Perm.uniformMeasure (Fin n)) +
          (1 / (n : ℝ)) * (∫ σ, |B_off σ| ∂Equiv.Perm.uniformMeasure (Fin n)) := by
        rw [integral_add
              ((Equiv.Perm.integrable_uniformMeasure _).add
                (Equiv.Perm.integrable_uniformMeasure _))
              (Equiv.Perm.integrable_uniformMeasure _),
            integral_add (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    _ ≤ (1 / (n : ℝ)) + (1 / (n : ℝ)) * 1 + (1 / (n : ℝ)) * 8 := by
        have hpos : 0 ≤ (1 / (n : ℝ)) := by positivity
        linarith [mul_le_mul_of_nonneg_left hdiag hpos, mul_le_mul_of_nonneg_left hoff hpos]
    _ = 10 / (n : ℝ) := by ring
    _ ≤ 20 * ((∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ)) := by
        rw [show 20 * ((∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ)) =
            (20 * ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) by ring,
          div_le_div_iff₀ hn_pos hn_pos]
        nlinarith

private lemma taylor_remainder_error_le {n : ℕ} (hn : 1000 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a)
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (hγ : (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ≤ 1 / 451) (x : ℝ) :
    |(1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, a i j *
        ∫ σ, (indSteinSol x (permLinearStat a (σ * Equiv.swap i (σ⁻¹ j))) -
          indSteinSol x (permLinearStat a σ) -
          (permLinearStat a (σ * Equiv.swap i (σ⁻¹ j)) - permLinearStat a σ) *
            indSteinDeriv x (permLinearStat a σ))
          ∂Equiv.Perm.uniformMeasure (Fin n)| ≤
      364 * ((∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ)) := by
  set Λ : ℝ := ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3
  have hnr : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hΛ_le : Λ ≤ (n : ℝ) / 451 := by have := (div_le_iff₀ hn_pos).mp hγ; linarith
  have hentry_le (r s : Fin n) : |a r s| ≤ ((n : ℝ) - 2) / 6 := by
    have hpt : |a r s| ^ 3 ≤ Λ :=
      (Finset.single_le_sum (f := fun s' ↦ |a r s'| ^ 3) (fun _ _ ↦ by positivity)
        (Finset.mem_univ s)).trans (Finset.single_le_sum
          (f := fun r' ↦ ∑ s' : Fin n, |a r' s'| ^ 3)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ r))
    have hcub : |a r s| ^ 3 ≤ (((n : ℝ) - 2) / 6) ^ 3 := by
      have h900 : (900 : ℝ) ≤ (n : ℝ) - 2 := by linarith
      have h2 : (900 : ℝ) ^ 2 ≤ ((n : ℝ) - 2) ^ 2 := by nlinarith
      have h3 : (900 : ℝ) ^ 2 * ((n : ℝ) - 2) ≤ ((n : ℝ) - 2) ^ 3 := by nlinarith
      linarith
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)]
  let Δ (i j : Fin n) (σ : Equiv.Perm (Fin n)) : ℝ :=
    permLinearStat a (σ * Equiv.swap i (σ⁻¹ j)) - permLinearStat a σ
  let rem (i j : Fin n) (σ : Equiv.Perm (Fin n)) : ℝ :=
    indSteinSol x (permLinearStat a σ + Δ i j σ) - indSteinSol x (permLinearStat a σ) -
      Δ i j σ * indSteinDeriv x (permLinearStat a σ)
  have hrem_zero_of_inv (i j : Fin n) (σ : Equiv.Perm (Fin n)) (hpi : σ⁻¹ j = i) :
      rem i j σ = 0 := by
    have hΔ0 : Δ i j σ = 0 := by dsimp only [Δ]; rw [hpi, Equiv.swap_self]; simp
    simp [rem, hΔ0]
  have hpair_bd (i j : Fin n) :
      |∫ σ, rem i j σ ∂Equiv.Perm.uniformMeasure (Fin n)| ≤
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∑ k ∈ Finset.univ.erase i, ∑ p ∈ Finset.univ.erase j,
            let d := a i j + a k p - a i p - a k j
            ((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) * d ^ 2 +
              (20 / 19 : ℝ) * d ^ 2 + 74 * (Λ / (n : ℝ)) * |d|) := by
    have hdecomp : (∫ σ, rem i j σ ∂Equiv.Perm.uniformMeasure (Fin n)) =
        ∑ k : Fin n, ∑ p : Fin n,
          ∫ σ, (if σ i = p ∧ σ k = j then rem i j σ else 0)
            ∂Equiv.Perm.uniformMeasure (Fin n) := by
      have hpt (σ : Equiv.Perm (Fin n)) : rem i j σ =
          ∑ k : Fin n, ∑ p : Fin n, if σ i = p ∧ σ k = j then rem i j σ else 0 := by
        rw [Finset.sum_eq_single (σ⁻¹ j)
            (fun k _ hk ↦ Finset.sum_eq_zero fun p _ ↦ by
              have hne : σ k ≠ j := fun h ↦ hk (σ.injective (h.trans (σ.apply_symm_apply j).symm))
              simp [hne]) (by simp),
          Finset.sum_eq_single (σ i) (fun p _ hp ↦ by simp [Ne.symm hp]) (by simp)]
        simp
      conv_lhs => arg 2; ext σ; rw [hpt σ]
      rw [integral_finsetSum _ fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _]
      exact Finset.sum_congr rfl fun _ _ ↦
        integral_finsetSum _ fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _
    have hdiag_i : ∑ p : Fin n, ∫ σ, (if σ i = p ∧ σ i = j then rem i j σ else 0)
        ∂Equiv.Perm.uniformMeasure (Fin n) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have h0 : (fun σ : Equiv.Perm (Fin n) ↦ if σ i = p ∧ σ i = j then rem i j σ else 0) = 0 := by
        ext σ; simp only [Pi.zero_apply]
        split_ifs with h
        · exact hrem_zero_of_inv i j σ (σ.injective (by simp [h.2]))
        · rfl
      rw [h0]; simp
    have hdiag_p (k : Fin n) : ∫ σ, (if σ i = j ∧ σ k = j then rem i j σ else 0)
        ∂Equiv.Perm.uniformMeasure (Fin n) = 0 := by
      have h0 : (fun σ : Equiv.Perm (Fin n) ↦ if σ i = j ∧ σ k = j then rem i j σ else 0) = 0 := by
        ext σ; simp only [Pi.zero_apply]
        split_ifs with h
        · exact hrem_zero_of_inv i j σ (σ.injective (by simp [h.1]))
        · rfl
      rw [h0]; simp
    rw [hdecomp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag_i, zero_add,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag_p k, zero_add,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    have hpj : p ≠ j := (Finset.mem_erase.mp hp).1
    dsimp only []
    set d : ℝ := a i j + a k p - a i p - a k j
    obtain ⟨hL1, hconc⟩ := cond_submatrix_W_and_conc_le hn ha hsq hγ hik hpj
    have hΔ_on (σ : Equiv.Perm (Fin n)) (hσ : σ i = p ∧ σ k = j) : Δ i j σ = d := by
      have hinv : σ⁻¹ j = k := σ.injective (by simp [hσ.2])
      have hsw := permLinearStat_sub_swap a σ i k
      rw [permTransDiff_apply, hσ.1, hσ.2] at hsw
      simp only [Δ, hinv, d]; linarith
    have hpt_bd (σ : Equiv.Perm (Fin n)) :
        |if σ i = p ∧ σ k = j then rem i j σ else 0| ≤
          (if σ i = p ∧ σ k = j then
            (1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2 +
              ((1 / 2 : ℝ) * d ^ 2) * |permLinearStat a σ - a i p - a k j| else 0) +
          |d| * (if σ i = p ∧ σ k = j then
            (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) (permLinearStat a σ) else 0) := by
      by_cases hσ : σ i = p ∧ σ k = j
      · rw [ite_eq_left hσ, ite_eq_left hσ, ite_eq_left hσ]
        have hrem_eq : rem i j σ = indSteinSol x (permLinearStat a σ + d) -
            indSteinSol x (permLinearStat a σ) - d * indSteinDeriv x (permLinearStat a σ) := by
          simp only [rem, hΔ_on σ hσ]
        rw [hrem_eq]
        have htay := indSteinSol_taylor_remainder_le x (permLinearStat a σ) d
        have hw_abs : |permLinearStat a σ| ≤
            |permLinearStat a σ - a i p - a k j| + |a i p| + |a k j| := by
          have h1 := abs_add_le ((permLinearStat a σ - a i p - a k j) + a i p) (a k j)
          have h2 := abs_add_le (permLinearStat a σ - a i p - a k j) (a i p)
          have heq : (permLinearStat a σ - a i p - a k j) + a i p + a k j = permLinearStat a σ := by
            ring
          rw [heq] at h1; linarith
        have hmul_w : (1 / 2 : ℝ) * (3 / 2 + |permLinearStat a σ|) * d ^ 2 ≤
            (1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2 +
              ((1 / 2 : ℝ) * d ^ 2) * |permLinearStat a σ - a i p - a k j| := by
          nlinarith [sq_nonneg d]
        linarith
      · rw [ite_eq_right hσ, ite_eq_right hσ, ite_eq_right hσ, abs_zero, mul_zero, add_zero]
    have hconst_meas :
        (∫ σ, (if σ i = p ∧ σ k = j then
            (1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2 else 0)
            ∂Equiv.Perm.uniformMeasure (Fin n)) =
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2) := by
      have heq : (fun σ : Equiv.Perm (Fin n) ↦ if σ i = p ∧ σ k = j then
            (1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2 else 0) =
          {σ : Equiv.Perm (Fin n) | σ i = p ∧ σ k = j}.indicator
            (fun _ ↦ (1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2) := by
        ext σ; by_cases h : σ i = p ∧ σ k = j <;> simp [h]
      rw [heq, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul,
        Equiv.Perm.uniformMeasure_real_apply_pair_eq hik hpj, Fintype.card_fin]
    have hjump_meas :
        (∫ σ, (if σ i = p ∧ σ k = j then
            (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) (permLinearStat a σ) else 0)
            ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ((20 / 19 : ℝ) * |d| + 74 * (Λ / (n : ℝ))) := by
      let u₀ : ℝ := if 0 ≤ d then x - d else x
      let S_j : Set (Equiv.Perm (Fin n)) :=
        {σ | σ i = p ∧ σ k = j ∧ u₀ ≤ permLinearStat a σ ∧ permLinearStat a σ ≤ u₀ + |d|}
      have hiff (σ : Equiv.Perm (Fin n)) :
          (σ i = p ∧ σ k = j ∧ permLinearStat a σ ∈ jumpInterval x d) ↔ σ ∈ S_j := by
        by_cases hd : 0 ≤ d
        · simp only [S_j, u₀, jumpInterval, ite_eq_left hd, mem_Icc, abs_of_nonneg hd,
            sub_add_cancel, Set.mem_ofPred_eq]
        · push Not at hd
          simp only [S_j, u₀, jumpInterval, ite_eq_right (not_le.mpr hd), mem_Icc, abs_of_neg hd,
            sub_eq_add_neg, Set.mem_ofPred_eq]
      have heq : (fun σ : Equiv.Perm (Fin n) ↦ if σ i = p ∧ σ k = j then
            (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) (permLinearStat a σ) else 0) =
          S_j.indicator (fun _ ↦ (1 : ℝ)) := by
        ext σ
        by_cases h1 : σ i = p ∧ σ k = j
        · rw [ite_eq_left h1]
          by_cases h2 : permLinearStat a σ ∈ jumpInterval x d
          · rw [Set.indicator_of_mem h2, Set.indicator_of_mem ((hiff σ).mp ⟨h1.1, h1.2, h2⟩)]
          · rw [Set.indicator_of_notMem h2,
              Set.indicator_of_notMem (fun hc : σ ∈ S_j ↦ h2 ((hiff σ).mpr hc).2.2)]
        · rw [ite_eq_right h1, Set.indicator_of_notMem (fun hc : σ ∈ S_j ↦ h1 ⟨hc.1, hc.2.1⟩)]
      rw [heq, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one]
      exact hconc u₀ (abs_nonneg d)
    have hL1_small : 2 + (1 / ((n : ℝ) - 2)) * (|a i p| + |a i j| + |a k p| + |a k j|) ≤
        8 / 3 := by
      have h4 : |a i p| + |a i j| + |a k p| + |a k j| ≤ 4 * (((n : ℝ) - 2) / 6) := by
        linarith [hentry_le i p, hentry_le i j, hentry_le k p, hentry_le k j]
      have hdiv : (1 / ((n : ℝ) - 2)) * (|a i p| + |a i j| + |a k p| + |a k j|) ≤ 4 / 6 := by
        calc _ ≤ (1 / ((n : ℝ) - 2)) * (4 * (((n : ℝ) - 2) / 6)) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = 4 / 6 := by field_simp [hn2_pos.ne']
      linarith
    have hL1_term : (∫ σ, (if σ i = p ∧ σ k = j then
          ((1 / 2 : ℝ) * d ^ 2) * |permLinearStat a σ - a i p - a k j| else 0)
          ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) * (((1 / 2 : ℝ) * d ^ 2) * (8 / 3)) := by
      have hpull : (fun σ : Equiv.Perm (Fin n) ↦ if σ i = p ∧ σ k = j then
            ((1 / 2 : ℝ) * d ^ 2) * |permLinearStat a σ - a i p - a k j| else 0) =
          fun σ ↦ ((1 / 2 : ℝ) * d ^ 2) *
            (if σ i = p ∧ σ k = j then |permLinearStat a σ - a i p - a k j| else 0) := by
        ext σ; split_ifs <;> ring
      rw [hpull, integral_const_mul]
      have hnn : 0 ≤ (1 / 2 : ℝ) * d ^ 2 := by positivity
      calc _ ≤ ((1 / 2 : ℝ) * d ^ 2) * ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
              (2 + (1 / ((n : ℝ) - 2)) * (|a i p| + |a i j| + |a k p| + |a k j|))) :=
            mul_le_mul_of_nonneg_left hL1 hnn
        _ ≤ ((1 / 2 : ℝ) * d ^ 2) * ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * (8 / 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL1_small (by positivity)) hnn
        _ = (1 / ((n : ℝ) * ((n : ℝ) - 1))) * (((1 / 2 : ℝ) * d ^ 2) * (8 / 3)) := by ring
    calc _ ≤ ∫ σ, |if σ i = p ∧ σ k = j then rem i j σ else 0| ∂Equiv.Perm.uniformMeasure (Fin n) :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ σ, ((if σ i = p ∧ σ k = j then
            (1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2 +
              ((1 / 2 : ℝ) * d ^ 2) * |permLinearStat a σ - a i p - a k j| else 0) +
            |d| * (if σ i = p ∧ σ k = j then
              (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) (permLinearStat a σ) else 0))
            ∂Equiv.Perm.uniformMeasure (Fin n) :=
          integral_mono (Equiv.Perm.integrable_uniformMeasure _)
            (Equiv.Perm.integrable_uniformMeasure _) hpt_bd
      _ = (∫ σ, (if σ i = p ∧ σ k = j then
              (1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2 else 0)
            ∂Equiv.Perm.uniformMeasure (Fin n)) +
          (∫ σ, (if σ i = p ∧ σ k = j then
              ((1 / 2 : ℝ) * d ^ 2) * |permLinearStat a σ - a i p - a k j| else 0)
            ∂Equiv.Perm.uniformMeasure (Fin n)) +
          |d| * (∫ σ, (if σ i = p ∧ σ k = j then
              (jumpInterval x d).indicator (fun _ ↦ (1 : ℝ)) (permLinearStat a σ) else 0)
            ∂Equiv.Perm.uniformMeasure (Fin n)) := by
          have hite_add : (fun σ : Equiv.Perm (Fin n) ↦ if σ i = p ∧ σ k = j then
                (1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2 +
                  ((1 / 2 : ℝ) * d ^ 2) * |permLinearStat a σ - a i p - a k j| else 0) =
              fun σ ↦ (if σ i = p ∧ σ k = j then
                  (1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2 else 0) +
                (if σ i = p ∧ σ k = j then
                  ((1 / 2 : ℝ) * d ^ 2) * |permLinearStat a σ - a i p - a k j| else 0) := by
            ext σ; split_ifs <;> ring
          rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _),
            hite_add, integral_add (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _), integral_const_mul]
      _ ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((1 / 2 : ℝ) * (3 / 2 + |a i p| + |a k j|) * d ^ 2) +
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) * (((1 / 2 : ℝ) * d ^ 2) * (8 / 3)) +
          |d| * ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((20 / 19 : ℝ) * |d| + 74 * (Λ / (n : ℝ)))) := by
          linarith [mul_le_mul_of_nonneg_left hjump_meas (abs_nonneg d)]
      _ = (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) * d ^ 2 +
              (20 / 19 : ℝ) * d ^ 2 + 74 * (Λ / (n : ℝ)) * |d|) := by
          have hd2 : |d| * |d| = d ^ 2 := by rw [← sq, sq_abs]
          calc _ = (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
                  ((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) * d ^ 2 +
                    (20 / 19 : ℝ) * (|d| * |d|) + 74 * (Λ / (n : ℝ)) * |d|) := by ring
            _ = _ := by rw [hd2]
  have hS1 := sum_quad_abs_mul_diff_le (by omega) a hsq
  have hS2 := sum_quad_abs_mul_diff_sq_le (by omega) a
  have hS3a := sum_quad_abs_aij_aip_diff_sq_le (by omega) a hsq
  have hS3b := sum_quad_abs_aij_akj_diff_sq_le (by omega) a hsq
  have hquad_tot :
      ∑ i : Fin n, ∑ j : Fin n, |a i j| *
        (∑ k ∈ Finset.univ.erase i, ∑ p ∈ Finset.univ.erase j,
          let d := a i j + a k p - a i p - a k j
          ((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) * d ^ 2 +
            (20 / 19 : ℝ) * d ^ 2 + 74 * (Λ / (n : ℝ)) * |d|)) ≤
      ((16 / 5 : ℝ) * 16 + 16) * (n : ℝ) ^ 2 * Λ +
        74 * (Λ / (n : ℝ)) * (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
    have hsub (i j : Fin n) :
        (∑ k ∈ Finset.univ.erase i, ∑ p ∈ Finset.univ.erase j,
          let d := a i j + a k p - a i p - a k j
          ((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) * d ^ 2 +
            (20 / 19 : ℝ) * d ^ 2 + 74 * (Λ / (n : ℝ)) * |d|)) ≤
        ∑ k : Fin n, ∑ p : Fin n,
          let d := a i j + a k p - a i p - a k j
          ((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) * d ^ 2 +
            (20 / 19 : ℝ) * d ^ 2 + 74 * (Λ / (n : ℝ)) * |d|) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity).trans
        (Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
            positivity)
    have hfull : ∑ i : Fin n, ∑ j : Fin n, |a i j| *
        (∑ k : Fin n, ∑ p : Fin n,
          let d := a i j + a k p - a i p - a k j
          ((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) * d ^ 2 +
            (20 / 19 : ℝ) * d ^ 2 + 74 * (Λ / (n : ℝ)) * |d|)) ≤
        ((16 / 5 : ℝ) * 16 + 16) * (n : ℝ) ^ 2 * Λ +
          74 * (Λ / (n : ℝ)) * (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
      have hcomm : ∑ i : Fin n, ∑ j : Fin n, |a i j| *
          (∑ k : Fin n, ∑ p : Fin n,
            let d := a i j + a k p - a i p - a k j
            ((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) * d ^ 2 +
              (20 / 19 : ℝ) * d ^ 2 + 74 * (Λ / (n : ℝ)) * |d|)) =
          (25 / 12 + 20 / 19 : ℝ) * (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
            |a i j| * (a i j + a k p - a i p - a k j) ^ 2) +
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
            |a i j| * |a i p| * (a i j + a k p - a i p - a k j) ^ 2) +
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
            |a i j| * |a k j| * (a i j + a k p - a i p - a k j) ^ 2) +
          (74 * (Λ / (n : ℝ))) * (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
            |a i j| * |a i j + a k p - a i p - a k j|) := by
        have hpt_term (i j k p : Fin n) :
            |a i j| * (((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) *
                (a i j + a k p - a i p - a k j) ^ 2 +
              (20 / 19 : ℝ) * (a i j + a k p - a i p - a k j) ^ 2 +
              74 * (Λ / (n : ℝ)) * |a i j + a k p - a i p - a k j|)) =
            (25 / 12 + 20 / 19 : ℝ) * (|a i j| * (a i j + a k p - a i p - a k j) ^ 2) +
              (1 / 2 : ℝ) * (|a i j| * |a i p| * (a i j + a k p - a i p - a k j) ^ 2) +
              (1 / 2 : ℝ) * (|a i j| * |a k j| * (a i j + a k p - a i p - a k j) ^ 2) +
              (74 * (Λ / (n : ℝ))) * (|a i j| * |a i j + a k p - a i p - a k j|) := by ring
        have hswap_sum (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
            ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, f i j k p =
            ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, f i j k p := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, f i j k p
              = ∑ k : Fin n, ∑ j : Fin n, ∑ p : Fin n, f i j k p := Finset.sum_comm
            _ = ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n, f i j k p :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        simp_rw [Finset.mul_sum, hpt_term]
        simp only [Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (hswap_sum _) (hswap_sum _)) (hswap_sum _)) (hswap_sum _)
      rw [hcomm]
      have hc1 : (25 / 12 + 20 / 19 : ℝ) ≤ 16 / 5 := by norm_num
      have hnn2 : 0 ≤ ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ j : Fin n,
          |a i j| * (a i j + a k p - a i p - a k j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith [mul_le_mul_of_nonneg_right hc1 hnn2,
        mul_le_mul_of_nonneg_left hS2 (by norm_num : (0 : ℝ) ≤ 16 / 5),
        mul_le_mul_of_nonneg_left hS3a (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_le_mul_of_nonneg_left hS3b (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_le_mul_of_nonneg_left hS1 (show 0 ≤ 74 * (Λ / (n : ℝ)) by positivity)]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hsub i j) (abs_nonneg _)).trans hfull
  calc _ = (1 / (n : ℝ)) * |∑ i : Fin n, ∑ j : Fin n, a i j *
          ∫ σ, rem i j σ ∂Equiv.Perm.uniformMeasure (Fin n)| := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]; congr 2
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1; refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
        dsimp only [rem, Δ]; ring_nf
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
          |a i j * ∫ σ, rem i j σ ∂Equiv.Perm.uniformMeasure (Fin n)| :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |a i j| *
          ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
            ∑ k ∈ Finset.univ.erase i, ∑ p ∈ Finset.univ.erase j,
              let d := a i j + a k p - a i p - a k j
              ((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) * d ^ 2 +
                (20 / 19 : ℝ) * d ^ 2 + 74 * (Λ / (n : ℝ)) * |d|)) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpair_bd i j) (abs_nonneg _)
    _ = (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
          ∑ i : Fin n, ∑ j : Fin n, |a i j| *
            (∑ k ∈ Finset.univ.erase i, ∑ p ∈ Finset.univ.erase j,
              let d := a i j + a k p - a i p - a k j
              ((1 / 2 : ℝ) * (25 / 6 + |a i p| + |a k j|) * d ^ 2 +
                (20 / 19 : ℝ) * d ^ 2 + 74 * (Λ / (n : ℝ)) * |d|)) := by
        simp_rw [mul_left_comm (|a _ _|), ← Finset.mul_sum]; rw [← mul_assoc]; congr 1
        field_simp [hn_pos.ne', hn1_pos.ne']
    _ ≤ (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
          (((16 / 5 : ℝ) * 16 + 16) * (n : ℝ) ^ 2 * Λ +
            74 * (Λ / (n : ℝ)) * (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hquad_tot (by positivity)
    _ = ((336 / 5 : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) + 296) * (Λ / (n : ℝ)) := by
        field_simp [hn_pos.ne', hn1_pos.ne']; ring
    _ ≤ 364 * (Λ / (n : ℝ)) := by
        have hratio : (n : ℝ) / ((n : ℝ) - 1) ≤ 1000 / 999 := by
          rw [div_le_div_iff₀ hn1_pos (by positivity)]; linarith
        exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hΛ_nn hn_pos.le)

/-- **Bolthausen's Combinatorial Central Limit Theorem (Unit-Variance Form)**: for $n \ge 2$, any
doubly centered real $n \times n$ matrix $a$ normalized so that
$\sum_{i, j} a_{i, j}^2 = n - 1$, the Kolmogorov–Smirnov distance between the law of
$W(\pi) = \sum_{i = 1}^n a_{i, \pi(i)}$ under `Equiv.Perm.uniformMeasure (Fin n)` and the
standard normal distribution $\mathcal{N}(0, 1)$ satisfies
$$d_{\mathrm{KS}}\bigl(\mathcal{L}(W), \mathcal{N}(0, 1)\bigr)
  \le \frac{451}{n} \sum_{i = 1}^n \sum_{j = 1}^n |a_{i, j}|^3.$$ -/
theorem bolthausen_combinatorial_clt {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a)
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1) :
    kolmogorovSmirnovDist
        ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a)) (gaussianReal 0 1) ≤
      (451 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set Λ : ℝ := ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  by_cases hγ : Λ / (n : ℝ) ≤ 1 / 451
  · obtain ⟨hn1000, hγ100⟩ := large_n_of_cube_sum_le hn a hsq hγ
    rw [kolmogorovSmirnovDist_le_iff]; intro x
    let Δ (i j : Fin n) (σ : Equiv.Perm (Fin n)) : ℝ :=
      permLinearStat a (σ * Equiv.swap i (σ⁻¹ j)) - permLinearStat a σ
    let L : ℝ := ∫ σ, indSteinDeriv x (permLinearStat a σ) *
        (1 - (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, a i j * Δ i j σ)
      ∂Equiv.Perm.uniformMeasure (Fin n)
    let R : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, a i j *
      ∫ σ, (indSteinSol x (permLinearStat a (σ * Equiv.swap i (σ⁻¹ j))) -
        indSteinSol x (permLinearStat a σ) - Δ i j σ * indSteinDeriv x (permLinearStat a σ))
        ∂Equiv.Perm.uniformMeasure (Fin n)
    have hcdf_W : cdf ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a)) x =
        ∫ σ, (if permLinearStat a σ ≤ x then (1 : ℝ) else 0)
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
      rw [Measure.cdf_map _ _ (measurable_permLinearStat a).aemeasurable x]
      have heq : (fun σ : Equiv.Perm (Fin n) ↦ if permLinearStat a σ ≤ x then (1 : ℝ) else 0) =
          (permLinearStat a ⁻¹' Iic x).indicator (fun _ ↦ (1 : ℝ)) := by
        ext σ; simp only [Set.indicator, mem_preimage, mem_Iic]
      rw [heq, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one]
    have hdiff_cdf :
        cdf ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a)) x -
          cdf (gaussianReal 0 1) x =
        ∫ σ, (indSteinDeriv x (permLinearStat a σ) -
            permLinearStat a σ * indSteinSol x (permLinearStat a σ))
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
      have hc_int : (cdf (gaussianReal 0 1) x : ℝ) =
          ∫ _, (cdf (gaussianReal 0 1) x : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) := by
        rw [integral_const, probReal_univ, one_smul]
      rw [hcdf_W, hc_int,
        ← integral_sub (Equiv.Perm.integrable_uniformMeasure _)
          (integrable_const (cdf (gaussianReal 0 1) x : ℝ))]
      congr 1 with σ; simp only [indSteinDeriv]; ring
    have hstein := integral_permLinearStat_mul_eq_cond_swap (by omega : 1 ≤ n) ha (indSteinSol x)
    have hdecomp :
        ∫ σ, (indSteinDeriv x (permLinearStat a σ) -
            permLinearStat a σ * indSteinSol x (permLinearStat a σ))
          ∂Equiv.Perm.uniformMeasure (Fin n) = L - R := by
      rw [integral_sub (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _), hstein]
      have hexpand : L =
          (∫ σ, indSteinDeriv x (permLinearStat a σ) ∂Equiv.Perm.uniformMeasure (Fin n)) -
            (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, a i j *
              ∫ σ, Δ i j σ * indSteinDeriv x (permLinearStat a σ)
                ∂Equiv.Perm.uniformMeasure (Fin n) := by
        have hpt (σ : Equiv.Perm (Fin n)) :
            indSteinDeriv x (permLinearStat a σ) *
              (1 - (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, a i j * Δ i j σ) =
            indSteinDeriv x (permLinearStat a σ) -
              (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
                a i j * (Δ i j σ * indSteinDeriv x (permLinearStat a σ)) := by
          rw [mul_one_sub]
          refine congrArg (indSteinDeriv x (permLinearStat a σ) - ·) ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        dsimp only [L]; simp_rw [hpt]
        rw [integral_sub (Equiv.Perm.integrable_uniformMeasure _)
            (Equiv.Perm.integrable_uniformMeasure _),
          integral_const_mul,
          integral_finsetSum _ fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _]
        congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _]
        exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
      rw [hexpand]; dsimp only [R]
      have hint_sub (i j : Fin n) :
          (∫ σ, (indSteinSol x (permLinearStat a (σ * Equiv.swap i (σ⁻¹ j))) -
              indSteinSol x (permLinearStat a σ) - Δ i j σ * indSteinDeriv x (permLinearStat a σ))
              ∂Equiv.Perm.uniformMeasure (Fin n)) =
          (∫ σ, (indSteinSol x (permLinearStat a (σ * Equiv.swap i (σ⁻¹ j))) -
              indSteinSol x (permLinearStat a σ)) ∂Equiv.Perm.uniformMeasure (Fin n)) -
            (∫ σ, Δ i j σ * indSteinDeriv x (permLinearStat a σ)
              ∂Equiv.Perm.uniformMeasure (Fin n)) :=
        integral_sub (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _)
      simp_rw [hint_sub, mul_sub, Finset.sum_sub_distrib]; ring
    have hlin : |L| ≤ 20 * (Λ / (n : ℝ)) := linear_term_error_le (by omega) ha hsq hγ100 x
    have hrem : |R| ≤ 364 * (Λ / (n : ℝ)) := taylor_remainder_error_le hn1000 ha hsq hγ x
    rw [hdiff_cdf, hdecomp]
    have h384 : (20 + 364 : ℝ) * (Λ / (n : ℝ)) ≤ (451 / (n : ℝ)) * Λ := by
      rw [show (20 + 364 : ℝ) * (Λ / (n : ℝ)) = (384 / (n : ℝ)) * Λ by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hn_pos.le) hΛ_nn
    linarith [abs_sub L R]
  · push Not at hγ
    have h1 := kolmogorovSmirnovDist_le_one
      ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a)) (gaussianReal 0 1)
    have h2 : (1 : ℝ) ≤ (451 / (n : ℝ)) * Λ := by
      have hgt : 1 < 451 * (Λ / (n : ℝ)) := by linarith
      linarith [show 451 * (Λ / (n : ℝ)) = (451 / (n : ℝ)) * Λ by ring]
    exact h1.trans h2

/-- **Bolthausen's Combinatorial Central Limit Theorem (General Positive-Variance Standardized
Form)**: for $n \ge 2$, any doubly centered real $n \times n$ matrix $a$, and $\sigma > 0$ with
$\frac{1}{n - 1} \sum_{i, j} a_{i, j}^2 = \sigma^2$, the standardized linear permutation statistic
$W(\pi) / \sigma$ satisfies
$$d_{\mathrm{KS}}\bigl(\mathcal{L}(W / \sigma), \mathcal{N}(0, 1)\bigr)
  \le \frac{451}{n\,\sigma^3} \sum_{i = 1}^n \sum_{j = 1}^n |a_{i, j}|^3.$$ -/
theorem bolthausen_combinatorial_clt_general {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a)
    {σ : ℝ} (hσ : 0 < σ)
    (hvar : (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = σ ^ 2) :
    kolmogorovSmirnovDist
        ((Equiv.Perm.uniformMeasure (Fin n)).map (fun π ↦ permLinearStat a π / σ))
        (gaussianReal 0 1) ≤
      (451 / ((n : ℝ) * σ ^ 3)) * ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := (by exact_mod_cast hn); linarith
  have haNorm_sq : ∑ i : Fin n, ∑ j : Fin n, (σ⁻¹ * a i j) ^ 2 = (n : ℝ) - 1 := by
    simp only [mul_pow, ← Finset.mul_sum]
    have hsum : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = ((n : ℝ) - 1) * σ ^ 2 := by
      have hmul := congrArg (((n : ℝ) - 1) * ·) hvar
      field_simp [hn1_ne] at hmul; linarith
    rw [hsum, inv_pow]; field_simp [hσ.ne']
  rw [show (fun π : Equiv.Perm (Fin n) ↦ permLinearStat a π / σ) =
      permLinearStat (fun i j ↦ σ⁻¹ * a i j) by
    ext π; rw [permLinearStat_const_mul σ⁻¹ a π, div_eq_inv_mul]]
  refine (bolthausen_combinatorial_clt hn (ha.const_mul σ⁻¹) haNorm_sq).trans_eq ?_
  simp only [abs_mul, abs_of_pos (inv_pos.mpr hσ), mul_pow, ← Finset.mul_sum]
  field_simp [hn_pos.ne', hσ.ne']

/-- **Bolthausen's Combinatorial Central Limit Theorem (Unstandardized Gaussian Comparison Form)**:
for $n \ge 2$, any doubly centered real $n \times n$ matrix $a$, and $\sigma > 0$ with
$\frac{1}{n - 1} \sum_{i, j} a_{i, j}^2 = \sigma^2$,
$$d_{\mathrm{KS}}\bigl(\mathcal{L}(W), \mathcal{N}(0, \sigma^2)\bigr)
  \le \frac{451}{n\,\sigma^3} \sum_{i = 1}^n \sum_{j = 1}^n |a_{i, j}|^3.$$ -/
theorem bolthausen_combinatorial_clt_gaussianReal {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a)
    {σ : ℝ} (hσ : 0 < σ)
    (hvar : (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = σ ^ 2) :
    kolmogorovSmirnovDist
        ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a))
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      (451 / ((n : ℝ) * σ ^ 3)) * ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hsqrt : Real.sqrt (v : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  have hpre : (fun π ↦ permLinearStat a π / σ) ⁻¹' Iic (x / σ) = permLinearStat a ⁻¹' Iic x :=
    Set.ext fun π ↦ div_le_div_iff_of_pos_right hσ
  change |cdf ((Equiv.Perm.uniformMeasure (Fin n)).map (permLinearStat a)) x -
    cdf (gaussianReal 0 v) x| ≤ _
  rw [Measure.cdf_map _ _ (measurable_permLinearStat a).aemeasurable x,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv x, sub_zero, hsqrt, ← hpre,
    ← Measure.cdf_map _ _ ((measurable_permLinearStat a).div_const σ).aemeasurable (x / σ)]
  exact (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ (x / σ)).trans
    (bolthausen_combinatorial_clt_general hn ha hσ hvar)

/-- Concrete nontrivial $n = 2$ witness for `bolthausen_combinatorial_clt` on the doubly centered
matrix $a_{i, j} = \frac{1}{2}$ ($i = j$), $-\frac{1}{2}$ ($i \ne j$). -/
theorem bolthausen_combinatorial_clt_fin_two_witness :
    ∃ (inst : MeasurableSpace (Equiv.Perm (Fin 2)))
      (_ : @MeasurableSingletonClass (Equiv.Perm (Fin 2)) inst) (a : Fin 2 → Fin 2 → ℝ),
      IsDoublyCenteredMatrix a ∧
      (∑ i : Fin 2, ∑ j : Fin 2, a i j ^ 2 = (2 : ℝ) - 1) ∧
      @kolmogorovSmirnovDist
          ((@Equiv.Perm.uniformMeasure (Fin 2) inst).map (permLinearStat a))
          (gaussianReal 0 1) ≤
        (451 / (2 : ℝ)) * ∑ i : Fin 2, ∑ j : Fin 2, |a i j| ^ 3 :=
  @Exists.intro (MeasurableSpace (Equiv.Perm (Fin 2))) _ ⊤
    ⟨@MeasurableSingletonClass.mk (Equiv.Perm (Fin 2)) ⊤ fun _ ↦ trivial, _,
      isDoublyCenteredMatrix_fin_two_witness.1, isDoublyCenteredMatrix_fin_two_witness.2,
      @bolthausen_combinatorial_clt 2 le_rfl ⊤
        (@MeasurableSingletonClass.mk (Equiv.Perm (Fin 2)) ⊤ fun _ ↦ trivial) _
        isDoublyCenteredMatrix_fin_two_witness.1 isDoublyCenteredMatrix_fin_two_witness.2⟩

end MainTheorems

end ProbabilityTheory
