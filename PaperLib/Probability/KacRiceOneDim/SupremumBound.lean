module

public import PaperLib.Probability.KacRiceOneDim.FirstMoment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# One-Dimensional Kac–Rice Supremum Bound (Azaïs–Wschebor Proposition 4.1)

Formalization under standard Lean axioms of the Rice supremum bound (Azaïs–Wschebor
Proposition 4.1) for centered, sample-path continuous, unit-variance Gaussian processes with `C²`
covariance kernel on compact intervals:
1. **Bivariate Gaussian upcrossing-quadrant bound (`measureReal_le_and_gt_of_hasGaussianLaw`)**:
   for a centered bivariate unit-variance Gaussian vector `(X, Y)` with correlation `ρ` (`|ρ| < 1`),
   proves `P.real {ω | X ω ≤ u ∧ u < Y ω} ≤ Real.arccos ρ / (2 * Real.pi) * Real.exp (-(u ^ 2) / 2)`
   for every `u : ℝ` via polar coordinates on a symmetric rotational decomposition and reflection
   symmetry for `u < 0`.
2. **One-sided and two-sided Rice supremum bounds (`prob_exists_gt_Icc_le_rice`,
   `prob_sSup_gt_Icc_le_rice`, `prob_exists_abs_gt_Icc_le_rice`, `prob_sSup_abs_gt_Icc_le_rice`)**:
   exhausts the crossing event by monotone dyadic upcrossing events, applies the bivariate
   quadrant bound on each dyadic subinterval, and passes to the Riemann integral limit via uniform
   second-order difference-quotient convergence of `1 - r(t, t + h)`.
3. **Non-vacuity and sharpness witnesses (`prob_exists_gt_cos_witness`,
   `prob_exists_gt_singleton_eq`)**:
   instantiates the bound on the stationary cosine process `Z t ω = ω 0 * cos t + ω 1 * sin t`
   over `[0, π]` and proves exact equality at degenerate intervals `a = b`.

## Main declarations

- `ProbabilityTheory`: `measureReal_le_and_gt_of_hasGaussianLaw`, `prob_exists_gt_Icc_le_rice`,
  `prob_sSup_gt_Icc_le_rice`, `prob_exists_abs_gt_Icc_le_rice`, `prob_sSup_abs_gt_Icc_le_rice`,
  `prob_exists_gt_cos_witness`, `prob_exists_gt_singleton_eq`

## References

* Thomas Bonis, Frédéric Chazal, Bertrand Michel, Wojciech Reise, *Topological phase estimation
  method for reparameterized periodic functions*, arXiv:2205.14390 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### Bivariate Gaussian Upcrossing-Quadrant Bound -/

private lemma hasDerivAt_neg_exp_neg_sq_div_two (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) (r * Real.exp (-(r ^ 2) / 2)) r := by
  have hp := ((hasDerivAt_pow 2 r).neg).div_const (2 : ℝ)
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-r) r := by convert hp using 1; ring
  convert h1.exp.neg using 1; ring

private lemma tendsto_neg_exp_neg_sq_div_two_atTop :
    Tendsto (fun x : ℝ ↦ -Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun r : ℝ ↦ -(r ^ 2) / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (n := 2) two_ne_zero).atTop_div_const two_pos)).congr fun r ↦ by
        dsimp; ring
  simpa using (Real.tendsto_exp_atBot.comp hsq).neg

private lemma integrableOn_radial_Ioi_zero :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-(r ^ 2) / 2)) (Set.Ioi (0 : ℝ)) volume :=
  integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousAt (by fun_prop)).continuousWithinAt
    (fun r _ ↦ hasDerivAt_neg_exp_neg_sq_div_two r)
    (fun r hr ↦ mul_nonneg hr.out.le (Real.exp_nonneg _))
    tendsto_neg_exp_neg_sq_div_two_atTop

private lemma radial_integral_Ioi_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    (∫ r in Set.Ioi a, r * Real.exp (-(r ^ 2) / 2)) = Real.exp (-(a ^ 2) / 2) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
    (fun r _ ↦ hasDerivAt_neg_exp_neg_sq_div_two r)
    (fun r hr ↦ mul_nonneg (ha.trans hr.out.le) (Real.exp_nonneg _))
    tendsto_neg_exp_neg_sq_div_two_atTop]
  simp

private lemma radial_integral_Ioc_of_nonneg {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) :
    (∫ r in Set.Ioc a₁ a₂, r * Real.exp (-(r ^ 2) / 2)) =
      Real.exp (-(a₁ ^ 2) / 2) - Real.exp (-(a₂ ^ 2) / 2) := by
  have _ := ha₁
  rw [← intervalIntegral.integral_of_le ha₁₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ -Real.exp (-(r ^ 2) / 2))
      (fun r _ ↦ hasDerivAt_neg_exp_neg_sq_div_two r)
      ((by fun_prop : Continuous fun r : ℝ ↦ r * Real.exp (-(r ^ 2) / 2)).intervalIntegrable _ _)]
  ring

private lemma radial_indicator_integral_sub {θ₀ u α : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2))
    (hu : 0 ≤ u) (hα : α ∈ Set.Ioo 0 (Real.pi / 2 - θ₀)) :
    (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 2) / 2) *
      (if r * Real.cos (α + θ₀) ≤ u ∧ u < r * Real.cos (α - θ₀) then (1 : ℝ) else 0)) =
      Real.exp (-(u ^ 2) / (2 * Real.cos (α - θ₀) ^ 2)) -
        Real.exp (-(u ^ 2) / (2 * Real.cos (α + θ₀) ^ 2)) := by
  have hc_add : 0 < Real.cos (α + θ₀) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hα.1, hθ₀.1, Real.pi_pos], by linarith [hα.2]⟩
  have hc_sub : 0 < Real.cos (α - θ₀) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hα.1, hθ₀.2], by linarith [hα.2, hθ₀.1]⟩
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1
    (hα.2.trans (by linarith [hθ₀.1, Real.pi_pos]))
  have hsin_θ : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀.1
    (hθ₀.2.trans (half_lt_self Real.pi_pos))
  have hc_lt : Real.cos (α + θ₀) < Real.cos (α - θ₀) := by
    have hd : Real.cos (α - θ₀) - Real.cos (α + θ₀) = 2 * Real.sin α * Real.sin θ₀ := by
      rw [Real.cos_sub, Real.cos_add]; ring
    linarith [mul_pos (mul_pos two_pos hsin_α) hsin_θ]
  let a₁ := u / Real.cos (α - θ₀)
  let a₂ := u / Real.cos (α + θ₀)
  have ha₁_nn : 0 ≤ a₁ := div_nonneg hu hc_sub.le
  have ha₁₂ : a₁ ≤ a₂ := div_le_div_of_nonneg_left hu hc_add hc_lt.le
  have hfun : (fun r : ℝ ↦ r * Real.exp (-(r ^ 2) / 2) *
      (if r * Real.cos (α + θ₀) ≤ u ∧ u < r * Real.cos (α - θ₀) then (1 : ℝ) else 0)) =
      (Set.Ioc a₁ a₂).indicator (fun r ↦ r * Real.exp (-(r ^ 2) / 2)) := by
    ext r
    have hiff : (r * Real.cos (α + θ₀) ≤ u ∧ u < r * Real.cos (α - θ₀)) ↔ r ∈ Set.Ioc a₁ a₂ := by
      simp only [Set.mem_Ioc, a₁, a₂, div_lt_iff₀ hc_sub, le_div_iff₀ hc_add]
      exact and_comm
    by_cases h : r ∈ Set.Ioc a₁ a₂
    · rw [Set.indicator_of_mem h]; split_ifs with h'
      · exact mul_one _
      · exact absurd (hiff.2 h) h'
    · rw [Set.indicator_of_notMem h]; split_ifs with h'
      · exact absurd (hiff.1 h') h
      · exact mul_zero _
  rw [hfun, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha₁_nn)),
    radial_integral_Ioc_of_nonneg ha₁_nn ha₁₂]
  simp only [a₁, a₂, div_pow]; ring_nf

private lemma radial_indicator_integral_mid {θ₀ u α : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2))
    (hu : 0 ≤ u) (hα : α ∈ Set.Ioo (Real.pi / 2 - θ₀) (Real.pi / 2 + θ₀)) :
    (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 2) / 2) *
      (if r * Real.cos (α + θ₀) ≤ u ∧ u < r * Real.cos (α - θ₀) then (1 : ℝ) else 0)) =
      Real.exp (-(u ^ 2) / (2 * Real.cos (α - θ₀) ^ 2)) := by
  have hc_sub : 0 < Real.cos (α - θ₀) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hα.1, hθ₀.2], by linarith [hα.2]⟩
  have hc_add : Real.cos (α + θ₀) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [hα.1]) (by linarith [hα.2, hθ₀.2])
  let a₁ := u / Real.cos (α - θ₀)
  have ha₁_nn : 0 ≤ a₁ := div_nonneg hu hc_sub.le
  have heq : Set.EqOn
      (fun r : ℝ ↦ r * Real.exp (-(r ^ 2) / 2) *
        (if r * Real.cos (α + θ₀) ≤ u ∧ u < r * Real.cos (α - θ₀) then (1 : ℝ) else 0))
      ((Set.Ioi a₁).indicator (fun r ↦ r * Real.exp (-(r ^ 2) / 2)))
      (Set.Ioi (0 : ℝ)) := by
    intro r hr
    dsimp only
    have hneg : r * Real.cos (α + θ₀) ≤ u :=
      (mul_neg_of_pos_of_neg hr.out hc_add).le.trans hu
    have hiff : (r * Real.cos (α + θ₀) ≤ u ∧ u < r * Real.cos (α - θ₀)) ↔ r ∈ Set.Ioi a₁ := by
      simp only [Set.mem_Ioi, a₁, div_lt_iff₀ hc_sub]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hneg, h⟩⟩
    by_cases h : r ∈ Set.Ioi a₁
    · rw [Set.indicator_of_mem h]; split_ifs with h'
      · exact mul_one _
      · exact absurd (hiff.2 h) h'
    · rw [Set.indicator_of_notMem h]; split_ifs with h'
      · exact absurd (hiff.1 h') h
      · exact mul_zero _
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi ha₁_nn),
    radial_integral_Ioi_of_nonneg ha₁_nn]
  simp only [a₁, div_pow]; ring_nf

private lemma polar_quadrant_angular_integral {θ₀ u : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2))
    (hu : 0 ≤ u) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 * Real.exp (-(p.1 ^ 2) / 2) *
        (if p.1 * Real.cos (p.2 + θ₀) ≤ u ∧ u < p.1 * Real.cos (p.2 - θ₀) then (1 : ℝ) else 0)) ≤
      2 * θ₀ * Real.exp (-(u ^ 2) / 2) := by
  let S : Set (ℝ × ℝ) := {p | p.1 * Real.cos (p.2 + θ₀) ≤ u ∧ u < p.1 * Real.cos (p.2 - θ₀)}
  have hcont_add : Continuous fun p : ℝ × ℝ ↦ p.1 * Real.cos (p.2 + θ₀) :=
    continuous_fst.mul (Real.continuous_cos.comp (continuous_snd.add continuous_const))
  have hcont_sub : Continuous fun p : ℝ × ℝ ↦ p.1 * Real.cos (p.2 - θ₀) :=
    continuous_fst.mul (Real.continuous_cos.comp (continuous_snd.sub continuous_const))
  have hS_meas : MeasurableSet S :=
    (isClosed_le hcont_add continuous_const).measurableSet.inter
      (isOpen_lt continuous_const hcont_sub).measurableSet
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.exp (-(p.1 ^ 2) / 2) *
    (if p.1 * Real.cos (p.2 + θ₀) ≤ u ∧ u < p.1 * Real.cos (p.2 - θ₀) then (1 : ℝ) else 0)
  have hf_meas : Measurable f :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * Real.exp (-(p.1 ^ 2) / 2)).mul
      (measurable_const.piecewise hS_meas measurable_const)
  have hmaj_int : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 * Real.exp (-(p.1 ^ 2) / 2)) * (1 : ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict]
    exact integrableOn_radial_Ioi_zero.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    refine hmaj_int.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hp.1.out.le (Real.exp_nonneg _)),
      mul_one]
    split_ifs with h
    · rw [abs_one, mul_one]
    · rw [abs_zero, mul_zero]
      exact mul_nonneg hp.1.out.le (Real.exp_nonneg _)
  let I : ℝ → ℝ := fun α ↦ ∫ r in Set.Ioi (0 : ℝ), f (r, α)
  have hf_prod : Integrable f ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfub : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, f p) =
      ∫ α in Set.Ioo (-Real.pi) Real.pi, I α := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm f hf_prod]
  have hI_int_all : IntegrableOn I (Set.Ioo (-Real.pi) Real.pi) volume :=
    hf_prod.integral_prod_right
  have hI_interval : ∀ c d : ℝ, -Real.pi ≤ c → c ≤ d → d ≤ Real.pi →
      IntervalIntegrable I volume c d := fun c d h1 h2 h3 ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h2]
    exact hI_int_all.mono_set (Set.Ioo_subset_Ioo h1 h3)
  have h_neg : (∫ α in (-Real.pi)..(0 : ℝ), I α) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    have heq : Set.EqOn I (fun _ ↦ (0 : ℝ)) (Set.Ioo (-Real.pi) 0) := fun α hα ↦ by
      have hsin_α : Real.sin α < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hα.2 hα.1
      have hsin_θ : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀.1
        (hθ₀.2.trans (half_lt_self Real.pi_pos))
      have hc_lt : Real.cos (α - θ₀) < Real.cos (α + θ₀) := by
        have hd : Real.cos (α - θ₀) - Real.cos (α + θ₀) = 2 * Real.sin α * Real.sin θ₀ := by
          rw [Real.cos_sub, Real.cos_add]; ring
        linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hsin_α) hsin_θ]
      have hf0 : Set.EqOn (fun r ↦ f (r, α)) 0 (Set.Ioi (0 : ℝ)) := fun r hr ↦ by
        have hnot : ¬ (r * Real.cos (α + θ₀) ≤ u ∧ u < r * Real.cos (α - θ₀)) := fun h ↦ by
          linarith [h.1, h.2, mul_lt_mul_of_pos_left hc_lt hr.out]
        simp [f, hnot]
      simp [I, setIntegral_congr_fun measurableSet_Ioi hf0]
    rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_zero]
  have h_pos_hi : (∫ α in (Real.pi / 2 + θ₀)..Real.pi, I α) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [hθ₀.2]), integral_Ioc_eq_integral_Ioo]
    have heq : Set.EqOn I (fun _ ↦ (0 : ℝ)) (Set.Ioo (Real.pi / 2 + θ₀) Real.pi) := fun α hα ↦ by
      have hc_neg : Real.cos (α - θ₀) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [hα.1]) (by linarith [hα.2, hθ₀.1, Real.pi_pos])
      have hf0 : Set.EqOn (fun r ↦ f (r, α)) 0 (Set.Ioi (0 : ℝ)) := fun r hr ↦ by
        have hnot : ¬ (r * Real.cos (α + θ₀) ≤ u ∧ u < r * Real.cos (α - θ₀)) := fun h ↦
          not_lt.2 ((mul_neg_of_pos_of_neg hr.out hc_neg).le.trans hu) h.2
        simp [f, hnot]
      simp [I, setIntegral_congr_fun measurableSet_Ioi hf0]
    rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_zero]
  let g : ℝ → ℝ := fun β ↦ Real.exp (-(u ^ 2) / (2 * Real.cos β ^ 2))
  have hg_int : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d ↦ by
    rw [intervalIntegrable_iff, Set.uIoc]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      (by fun_prop : Measurable g).aestronglyMeasurable (Eventually.of_forall fun β ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg u)) ?_)
    positivity
  have h_sub : (∫ α in (0 : ℝ)..(Real.pi / 2 - θ₀), I α) =
      ∫ α in (0 : ℝ)..(Real.pi / 2 - θ₀), (g (α - θ₀) - g (α + θ₀)) := by
    rw [intervalIntegral.integral_of_le (by linarith [hθ₀.2]),
      intervalIntegral.integral_of_le (by linarith [hθ₀.2]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun α hα ↦
      radial_indicator_integral_sub hθ₀ hu hα
  have h_mid : (∫ α in (Real.pi / 2 - θ₀)..(Real.pi / 2 + θ₀), I α) =
      ∫ α in (Real.pi / 2 - θ₀)..(Real.pi / 2 + θ₀), g (α - θ₀) := by
    rw [intervalIntegral.integral_of_le (by linarith [hθ₀.1]),
      intervalIntegral.integral_of_le (by linarith [hθ₀.1]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun α hα ↦
      radial_indicator_integral_mid hθ₀ hu hα
  have hsplit : (∫ α in (-Real.pi)..Real.pi, I α) =
      (∫ α in (-Real.pi)..(0 : ℝ), I α) +
        (∫ α in (0 : ℝ)..(Real.pi / 2 - θ₀), I α) +
        (∫ α in (Real.pi / 2 - θ₀)..(Real.pi / 2 + θ₀), I α) +
        (∫ α in (Real.pi / 2 + θ₀)..Real.pi, I α) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hI_interval (-Real.pi) 0 le_rfl (by linarith [Real.pi_pos]) Real.pi_pos.le)
      (hI_interval 0 Real.pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) le_rfl)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hI_interval 0 (Real.pi / 2 - θ₀) (by linarith [Real.pi_pos])
        (by linarith [hθ₀.2]) (by linarith [hθ₀.1, Real.pi_pos]))
      (hI_interval (Real.pi / 2 - θ₀) Real.pi (by linarith [hθ₀.2, Real.pi_pos])
        (by linarith [hθ₀.1, Real.pi_pos]) le_rfl)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hI_interval (Real.pi / 2 - θ₀) (Real.pi / 2 + θ₀) (by linarith [hθ₀.2, Real.pi_pos])
        (by linarith [hθ₀.1]) (by linarith [hθ₀.2]))
      (hI_interval (Real.pi / 2 + θ₀) Real.pi (by linarith [hθ₀.1, Real.pi_pos])
        (by linarith [hθ₀.2]) le_rfl)
    linarith
  have hteles : (∫ α in (0 : ℝ)..(Real.pi / 2 - θ₀), (g (α - θ₀) - g (α + θ₀))) +
      (∫ α in (Real.pi / 2 - θ₀)..(Real.pi / 2 + θ₀), g (α - θ₀)) =
      ∫ β in (-θ₀)..θ₀, g β := by
    have hsub1 : (∫ α in (0 : ℝ)..(Real.pi / 2 - θ₀), (g (α - θ₀) - g (α + θ₀))) =
        (∫ α in (0 : ℝ)..(Real.pi / 2 - θ₀), g (α - θ₀)) -
          (∫ α in (0 : ℝ)..(Real.pi / 2 - θ₀), g (α + θ₀)) :=
      intervalIntegral.integral_sub
        (by simpa using (hg_int (0 - θ₀) (Real.pi / 2 - θ₀ - θ₀)).comp_sub_right θ₀)
        (by simpa using (hg_int (0 + θ₀) (Real.pi / 2 - θ₀ + θ₀)).comp_add_right θ₀)
    have hsh1 : (∫ α in (0 : ℝ)..(Real.pi / 2 - θ₀), g (α - θ₀)) =
        ∫ β in (-θ₀)..(Real.pi / 2 - 2 * θ₀), g β := by
      simp [show (0 : ℝ) - θ₀ = -θ₀ by ring,
        show Real.pi / 2 - θ₀ - θ₀ = Real.pi / 2 - 2 * θ₀ by ring]
    have hsh2 : (∫ α in (0 : ℝ)..(Real.pi / 2 - θ₀), g (α + θ₀)) =
        ∫ β in θ₀..(Real.pi / 2), g β := by
      simp [show (0 : ℝ) + θ₀ = θ₀ by ring,
        show Real.pi / 2 - θ₀ + θ₀ = Real.pi / 2 by ring]
    have hsh3 : (∫ α in (Real.pi / 2 - θ₀)..(Real.pi / 2 + θ₀), g (α - θ₀)) =
        ∫ β in (Real.pi / 2 - 2 * θ₀)..(Real.pi / 2), g β := by
      simp [show Real.pi / 2 - θ₀ - θ₀ = Real.pi / 2 - 2 * θ₀ by ring,
        show Real.pi / 2 + θ₀ - θ₀ = Real.pi / 2 by ring]
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int (-θ₀) (Real.pi / 2 - 2 * θ₀)) (hg_int (Real.pi / 2 - 2 * θ₀) (Real.pi / 2))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int (-θ₀) θ₀) (hg_int θ₀ (Real.pi / 2))
    linarith
  have hbound : (∫ β in (-θ₀)..θ₀, g β) ≤ 2 * θ₀ * Real.exp (-(u ^ 2) / 2) := by
    have hle := intervalIntegral.integral_mono_on (by linarith [hθ₀.1]) (hg_int (-θ₀) θ₀)
      (intervalIntegrable_const (c := Real.exp (-(u ^ 2) / 2))) fun β hβ ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    · have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hβ.1, hθ₀.2], by linarith [hβ.2, hθ₀.2]⟩
      have hcos_sq_le : Real.cos β ^ 2 ≤ 1 :=
        pow_le_one₀ hcos_pos.le (Real.cos_le_one β)
      have hdiv_le : u ^ 2 / 2 ≤ u ^ 2 / (2 * Real.cos β ^ 2) := by
        rw [div_le_div_iff₀ two_pos (by positivity)]
        nlinarith [sq_nonneg u]
      exact Real.exp_le_exp.2 (by linarith [show -(u ^ 2) / (2 * Real.cos β ^ 2) =
        -(u ^ 2 / (2 * Real.cos β ^ 2)) by ring, show -(u ^ 2) / 2 = -(u ^ 2 / 2) by ring])
  rw [hfub, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    hsplit, h_neg, h_pos_hi, h_sub, h_mid, zero_add, add_zero, hteles]
  exact hbound

private lemma hasLaw_gaussianReal_zero_one_of_unit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hmX : ∫ ω, X ω ∂P = 0) (hu : ∫ ω, X ω ^ 2 ∂P = 1) :
    HasLaw X (gaussianReal 0 1) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hvar : Var[X; P] = 1 := by
    rw [variance_eq_sub hX.memLp_two, hmX, zero_pow two_ne_zero, sub_zero]
    exact hu
  refine ⟨hX.aemeasurable, ?_⟩
  rw [hX.map_eq_gaussianReal, hmX, hvar, Real.toNNReal_one]

private lemma measureReal_Ioi_of_unit_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hmX : ∫ ω, X ω ∂P = 0) (hu : ∫ ω, X ω ^ 2 ∂P = 1) (u : ℝ) :
    P.real {ω | u < X ω} = 1 - cdf (gaussianReal 0 1) u := by
  have hlaw := hasLaw_gaussianReal_zero_one_of_unit hX hmX hu
  have hpre : {ω | u < X ω} = X ⁻¹' Set.Ioi u := by ext ω; simp
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi,
    hlaw.map_eq]
  simp [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero u,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg u]

private lemma measureReal_le_and_gt_of_hasGaussianLaw_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]) P)
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0)
    (hu : ∫ ω, X ω ^ 2 ∂P = 1) (hv : ∫ ω, Y ω ^ 2 ∂P = 1)
    {ρ : ℝ} (hρ_eq : ρ = ∫ ω, X ω * Y ω ∂P) (hρ : |ρ| < 1) {u : ℝ} (hu0 : 0 ≤ u) :
    P.real {ω | X ω ≤ u ∧ u < Y ω} ≤ Real.arccos ρ / (2 * Real.pi) * Real.exp (-(u ^ 2) / 2) := by
  have : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  let V : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]
  have hlaw := hasLaw_multivariateGaussian_of_hasGaussianLaw hXY
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun x := x 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun x := x 1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hX_g : HasGaussianLaw X P := hXY.map_fun π₀
  have hY_g : HasGaussianLaw Y P := hXY.map_fun π₁
  have hm0 : ∫ ω, V ω ∂P = 0 := by
    ext i; rw [eval_integral_piLp (f := V) (μ := P) fun j ↦
      (hXY.memLp_two.eval_piLp j).integrable one_le_two]
    fin_cases i <;> simp [V, hmX, hmY]
  have hS_apply : ∀ i j : Fin 2, TauCeti.covMatrix (P.map V) i j =
      cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P] := fun i j ↦ by
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hXY.aemeasurable]; rfl
  have hS00 : TauCeti.covMatrix (P.map V) 0 0 = 1 := by
    rw [hS_apply 0 0]; change cov[X, X; P] = 1
    rw [covariance_eq_sub hX_g.memLp_two hX_g.memLp_two, hmX, mul_zero, sub_zero, ← hu]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ (sq (X ω)).symm)
  have hS11 : TauCeti.covMatrix (P.map V) 1 1 = 1 := by
    rw [hS_apply 1 1]; change cov[Y, Y; P] = 1
    rw [covariance_eq_sub hY_g.memLp_two hY_g.memLp_two, hmY, mul_zero, sub_zero, ← hv]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ (sq (Y ω)).symm)
  have hS01 : TauCeti.covMatrix (P.map V) 0 1 = ρ := by
    rw [hS_apply 0 1]; change cov[X, Y; P] = ρ
    rw [covariance_eq_sub hX_g.memLp_two hY_g.memLp_two, hmX, zero_mul, sub_zero, hρ_eq]; rfl
  have hS10 : TauCeti.covMatrix (P.map V) 1 0 = ρ := by rw [TauCeti.covMatrix_apply_comm, hS01]
  have hρ_lt : -1 < ρ ∧ ρ < 1 := abs_lt.1 hρ
  let θ₀ : ℝ := Real.arccos ρ / 2
  have hθ₀_mem : θ₀ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨half_pos (Real.arccos_pos.2 hρ_lt.2),
      div_lt_div_of_pos_right (Real.arccos_lt_pi.2 hρ_lt.1) two_pos⟩
  have hcos_2θ : Real.cos (2 * θ₀) = ρ := by
    dsimp [θ₀]; rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos hρ_lt.1.le hρ_lt.2.le]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ₀ | 0, 1 => -Real.sin θ₀
    | 1, 0 => Real.cos θ₀ | 1, 1 => Real.sin θ₀
  have hLLT : L * 1 * Lᵀ = TauCeti.covMatrix (P.map V) := by
    rw [Matrix.mul_one]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, L, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, hS00, hS01, hS10, hS11]
    · linear_combination Real.cos_sq_add_sin_sq θ₀
    · calc Real.cos θ₀ * Real.cos θ₀ + -Real.sin θ₀ * Real.sin θ₀
          = Real.cos (θ₀ + θ₀) := by rw [Real.cos_add]; ring
        _ = ρ := by rw [← two_mul, hcos_2θ]
    · calc Real.cos θ₀ * Real.cos θ₀ + Real.sin θ₀ * -Real.sin θ₀
          = Real.cos (θ₀ + θ₀) := by rw [Real.cos_add]; ring
        _ = ρ := by rw [← two_mul, hcos_2θ]
    · linear_combination Real.cos_sq_add_sin_sq θ₀
  have hmap_S : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map L.toEuclideanLin = P.map V := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one L 0
    rw [map_zero, add_zero, hLLT, multivariateGaussian_zero_one] at h
    rw [hlaw.map_eq, hm0]; simpa only [add_zero] using h
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ≤ u ∧ u < p 1}
  have hA_meas : MeasurableSet A :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).measurableSet.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).measurableSet
  let B : Set (EuclideanSpace ℝ (Fin 2)) := L.toEuclideanLin ⁻¹' A
  have hB_meas : MeasurableSet B := hA_meas.preimage (by fun_prop)
  have hP_eq : P.real {ω | X ω ≤ u ∧ u < Y ω} = (P.map V).real A :=
    (map_measureReal_apply_of_aemeasurable hXY.aemeasurable hA_meas).symm
  rw [hP_eq, ← hmap_S, map_measureReal_apply (by fun_prop) hA_meas]
  change (stdGaussian (EuclideanSpace ℝ (Fin 2))).real B ≤ _
  have htoReal : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real B =
      ∫ z, B.indicator (fun _ ↦ (1 : ℝ)) z ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
    rw [integral_indicator_const (1 : ℝ) hB_meas, smul_eq_mul, mul_one, Measure.real_def]
  rw [htoReal, TauCeti.Probability.stdGaussian_eq_withDensity]
  simp only [Fintype.card_fin, Nat.cast_ofNat, show (-(2 : ℝ) / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2))).toReal •
        B.indicator (fun _ ↦ (1 : ℝ)) z) =
      fun z ↦ (2 * Real.pi)⁻¹ *
        (B.indicator (fun _ ↦ (1 : ℝ)) z * Real.exp (-‖z‖ ^ 2 / 2)) :=
    funext fun z ↦ by rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  rw [hsmul, integral_const_mul]
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  rw [← he_mp.integral_comp', ← integral_comp_polarCoord_symm, polarCoord_target]
  have heq_polar : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (B.indicator (fun _ ↦ (1 : ℝ)) (e (polarCoord.symm p)) *
        Real.exp (-‖e (polarCoord.symm p)‖ ^ 2 / 2)))
      (fun p : ℝ × ℝ ↦ p.1 * Real.exp (-(p.1 ^ 2) / 2) *
        (if p.1 * Real.cos (p.2 + θ₀) ≤ u ∧ u < p.1 * Real.cos (p.2 - θ₀)
          then (1 : ℝ) else 0))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, α⟩ ⟨hr, _⟩; dsimp at hr ⊢
    have h0 : (e (polarCoord.symm (r, α))) 0 = r * Real.cos α := rfl
    have h1 : (e (polarCoord.symm (r, α))) 1 = r * Real.sin α := rfl
    have hnorm : ‖e (polarCoord.symm (r, α))‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, h1]
      calc (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2
          = r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hL0 : (L.toEuclideanLin (e (polarCoord.symm (r, α)))) 0 = r * Real.cos (α + θ₀) := by
      simp only [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, h0, h1, Real.cos_add]
      ring
    have hL1 : (L.toEuclideanLin (e (polarCoord.symm (r, α)))) 1 = r * Real.cos (α - θ₀) := by
      simp only [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, h0, h1, Real.cos_sub]
      ring
    have hmem : e (polarCoord.symm (r, α)) ∈ B ↔
        r * Real.cos (α + θ₀) ≤ u ∧ u < r * Real.cos (α - θ₀) := by
      simp only [B, Set.mem_preimage, A, Set.mem_ofPred_eq, hL0, hL1]
    rw [hnorm]
    split_ifs with hm
    · rw [Set.indicator_of_mem (hmem.2 hm)]; ring
    · rw [Set.indicator_of_notMem (mt hmem.1 hm)]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq_polar]
  have hang := polar_quadrant_angular_integral hθ₀_mem hu0
  calc (2 * Real.pi)⁻¹ * _
      ≤ (2 * Real.pi)⁻¹ * (2 * θ₀ * Real.exp (-(u ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left hang (by positivity)
    _ = Real.arccos ρ / (2 * Real.pi) * Real.exp (-(u ^ 2) / 2) := by
        dsimp [θ₀]; field_simp [Real.pi_ne_zero]

/-- **Bivariate Gaussian upcrossing-quadrant bound**: for a centered unit-variance bivariate
Gaussian vector `(X, Y)` with correlation `ρ` (`|ρ| < 1`) and any level `u : ℝ`,
`P.real {ω | X ω ≤ u ∧ u < Y ω} ≤ Real.arccos ρ / (2 * Real.pi) * Real.exp (-(u ^ 2) / 2)`. -/
theorem measureReal_le_and_gt_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]) P)
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0)
    (hu : ∫ ω, X ω ^ 2 ∂P = 1) (hv : ∫ ω, Y ω ^ 2 ∂P = 1)
    {ρ : ℝ} (hρ_eq : ρ = ∫ ω, X ω * Y ω ∂P) (hρ : |ρ| < 1) (u : ℝ) :
    P.real {ω | X ω ≤ u ∧ u < Y ω} ≤ Real.arccos ρ / (2 * Real.pi) * Real.exp (-(u ^ 2) / 2) := by
  have : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  rcases le_or_gt 0 u with hu0 | hu_neg
  · exact measureReal_le_and_gt_of_hasGaussianLaw_nonneg hXY hmX hmY hu hv hρ_eq hρ hu0
  · let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      { toFun x := x 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have hX_law : HasLaw X (gaussianReal 0 1) P :=
      hasLaw_gaussianReal_zero_one_of_unit (hXY.map_fun π₀) hmX hu
    have hnull_X : P.real {ω | X ω = u} = 0 := by
      have hpre : {ω | X ω = u} = X ⁻¹' {u} := by ext ω; simp
      have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      rw [hpre, ← map_measureReal_apply_of_aemeasurable hX_law.aemeasurable
        (measurableSet_singleton u), hX_law.map_eq, Measure.real_def, measure_singleton,
        ENNReal.toReal_zero]
    let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun z := WithLp.toLp 2 ![-z 1, -z 0]
        map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
        map_smul' c x := by ext i; fin_cases i <;> simp }
    have hXY' : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![-Y ω, -X ω]) P := by
      simpa [Function.comp_def, S] using hXY.map S.toContinuousLinearMap
    have hsub : {ω | X ω ≤ u ∧ u < Y ω} ⊆ {ω | -Y ω ≤ -u ∧ -u < -X ω} ∪ {ω | X ω = u} := by
      rintro ω ⟨h1, h2⟩
      rcases lt_or_eq_of_le h1 with hlt | heq
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr heq
    have hbound := measureReal_le_and_gt_of_hasGaussianLaw_nonneg hXY'
      (by rw [integral_neg, hmY, neg_zero]) (by rw [integral_neg, hmX, neg_zero])
      (by simpa using hv) (by simpa using hu)
      (by rw [hρ_eq]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring))
      hρ (neg_nonneg.2 hu_neg.le)
    calc P.real {ω | X ω ≤ u ∧ u < Y ω}
        ≤ P.real ({ω | -Y ω ≤ -u ∧ -u < -X ω} ∪ {ω | X ω = u}) := measureReal_mono hsub
      _ ≤ P.real {ω | -Y ω ≤ -u ∧ -u < -X ω} + P.real {ω | X ω = u} :=
          measureReal_union_le _ _
      _ ≤ Real.arccos ρ / (2 * Real.pi) * Real.exp (-((-u) ^ 2) / 2) + 0 := by
          rw [hnull_X]; gcongr
      _ = Real.arccos ρ / (2 * Real.pi) * Real.exp (-(u ^ 2) / 2) := by ring_nf

/-! ### Dyadic Upcrossing Exhaustion and Uniform Difference-Quotient Convergence -/

private lemma exists_step_le_and_gt {g : ℕ → ℝ} {u : ℝ} {n : ℕ}
    (h0 : g 0 ≤ u) (hn : u < g n) : ∃ k < n, g k ≤ u ∧ u < g (k + 1) := by
  induction n with
  | zero => linarith
  | succ m ih =>
    rcases le_or_gt (g m) u with hm | hm
    · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩
    · obtain ⟨k, hk, h1, h2⟩ := ih hm
      exact ⟨k, hk.trans (Nat.lt_succ_self m), h1, h2⟩

private lemma pow_two_step_lt {L δ : ℝ} (hL : 0 < L) {N p : ℕ} (hp : N ≤ p)
    (hN : (1 / 2 : ℝ) ^ N < δ / L) : L / (2 ^ p : ℝ) < δ := by
  have hpow : (2 ^ N : ℝ) ≤ (2 ^ p : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hp
  have h1 := div_le_div_of_nonneg_left hL.le (by positivity : (0 : ℝ) < 2 ^ N) hpow
  have hm := (mul_lt_mul_of_pos_left hN hL).trans_eq (mul_div_cancel₀ δ hL.ne')
  exact h1.trans_lt (by simpa [one_div_pow, div_eq_mul_inv] using hm)

private lemma exists_gt_Icc_iff_dyadic {a b u : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∃ t ∈ Set.Icc a b, u < f t) ↔
      u < f a ∨ ∃ p : ℕ, ∃ k ∈ Finset.range (2 ^ p),
        f (dyadicGridPoint a b p k) ≤ u ∧ u < f (dyadicGridPoint a b p (k + 1)) := by
  constructor
  · rintro ⟨t, ht, hut⟩
    by_cases hfa : u < f a
    · exact Or.inl hfa
    · refine Or.inr ?_
      push Not at hfa
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.1 hf t ht (f t - u) (sub_pos.2 hut)
      obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos (sub_pos.2 hab))
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hstep : (b - a) / (2 ^ p : ℝ) < δ := pow_two_step_lt (sub_pos.2 hab) le_rfl hp
      have hex_m : ∃ m ≤ 2 ^ p, |dyadicGridPoint a b p m - t| < δ := by
        rcases eq_or_lt_of_le ht.2 with rfl | htb
        · refine ⟨2 ^ p, le_rfl, ?_⟩
          rw [dyadicGridPoint_pow_two, sub_self, abs_zero]; exact hδ_pos
        · have h0 : dyadicGridPoint a b p 0 ≤ t := by rw [dyadicGridPoint_zero]; exact ht.1
          have hn : t < dyadicGridPoint a b p (2 ^ p) := by rwa [dyadicGridPoint_pow_two]
          obtain ⟨j, hj_lt, hj1, hj2⟩ := exists_step_le_and_gt h0 hn
          refine ⟨j + 1, by omega, ?_⟩
          rw [abs_of_pos (sub_pos.2 hj2)]
          linarith [dyadicGridPoint_sub a b p j]
      obtain ⟨m, hm_le, hm_dist⟩ := hex_m
      have hum : u < f (dyadicGridPoint a b p m) := by
        have hd := hδ (dyadicGridPoint a b p m) (dyadicGridPoint_mem_Icc hab.le p hm_le)
          (by simpa [Real.dist_eq] using hm_dist)
        rw [Real.dist_eq, abs_sub_lt_iff] at hd
        linarith
      have h0' : f (dyadicGridPoint a b p 0) ≤ u := by rwa [dyadicGridPoint_zero]
      obtain ⟨k, hk_lt, hk1, hk2⟩ :=
        exists_step_le_and_gt (g := fun j ↦ f (dyadicGridPoint a b p j)) h0' hum
      exact ⟨p, k, Finset.mem_range.2 (hk_lt.trans_le hm_le), hk1, hk2⟩
  · rintro (hfa | ⟨p, k, hk, _, hgt⟩)
    · exact ⟨a, Set.left_mem_Icc.2 hab.le, hfa⟩
    · have hk_lt : k < 2 ^ p := Finset.mem_range.1 hk
      exact ⟨dyadicGridPoint a b p (k + 1), dyadicGridPoint_mem_Icc hab.le p (by omega), hgt⟩

private def dyadicUpcrossingSet {Ω : Type*} (Z : ℝ → Ω → ℝ) (a b u : ℝ) (p : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (2 ^ p),
    {ω | Z (dyadicGridPoint a b p k) ω ≤ u ∧ u < Z (dyadicGridPoint a b p (k + 1)) ω}

private lemma dyadicUpcrossingSet_monotone {Ω : Type*} (Z : ℝ → Ω → ℝ) (a b u : ℝ) :
    Monotone (dyadicUpcrossingSet Z a b u) :=
  monotone_nat_of_le_succ fun p ω hω ↦ by
    simp only [dyadicUpcrossingSet, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨k, hk, hle, hgt⟩ := hω
    rcases le_or_gt (Z (dyadicGridPoint a b (p + 1) (2 * k + 1)) ω) u with hmid | hmid
    · refine ⟨2 * k + 1, by rw [pow_succ']; omega, hmid, ?_⟩
      rwa [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega, dyadicGridPoint_succ_two_mul]
    · refine ⟨2 * k, by rw [pow_succ']; omega, ?_, hmid⟩
      rwa [dyadicGridPoint_succ_two_mul]

private lemma tendsto_dyadic_riemann_sum_1d {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {q : ℕ → ℕ → ℝ}
    (hq : ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ k < 2 ^ p, |q p k - g (dyadicGridPoint a b p k)| < ε) :
    Tendsto (fun p : ℕ ↦ ∑ k ∈ Finset.range (2 ^ p), ((b - a) / (2 ^ p : ℝ)) * q p k)
      atTop (𝓝 (∫ s in a..b, g s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hba : 0 < b - a := sub_pos.2 hab
  let ε₁ := ε / (2 * (b - a))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε₁ hε₁
  obtain ⟨p₀, hp₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hba) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨p₁, hp₁⟩ := hq ε₁ hε₁
  refine ⟨max p₀ p₁, fun p hp ↦ ?_⟩
  let h : ℝ := (b - a) / (2 ^ p : ℝ)
  have hh_pos : 0 < h := div_pos hba (by positivity)
  have hh_lt : h < δ := pow_two_step_lt hba ((le_max_left _ _).trans hp) hp₀
  have hint_sub : ∀ k < 2 ^ p,
      IntervalIntegrable g volume (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1)) :=
    fun k hk ↦ (hg.mono (by
      rw [Set.uIcc_of_le (dyadicGridPoint_strictMono hab p (Nat.lt_succ_self k)).le]
      exact Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab.le p (by omega)).1
        (dyadicGridPoint_mem_Icc hab.le p (by omega)).2)).intervalIntegrable
  have hsum_int : ∫ s in a..b, g s = ∑ k ∈ Finset.range (2 ^ p),
      ∫ s in (dyadicGridPoint a b p k)..(dyadicGridPoint a b p (k + 1)), g s := by
    have hs := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ p) hint_sub
    rw [dyadicGridPoint_zero, dyadicGridPoint_pow_two] at hs; exact hs.symm
  rw [Real.dist_eq, hsum_int, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (2 ^ p),
      |h * q p k - ∫ s in (dyadicGridPoint a b p k)..(dyadicGridPoint a b p (k + 1)), g s| <
        2 * h * ε₁ := fun k hk ↦ by
    have hk_lt : k < 2 ^ p := Finset.mem_range.1 hk
    let tk := dyadicGridPoint a b p k
    let tk1 := dyadicGridPoint a b p (k + 1)
    have htk_le : tk ≤ tk1 := (dyadicGridPoint_strictMono hab p (Nat.lt_succ_self k)).le
    have htk_sub : tk1 - tk = h := dyadicGridPoint_sub a b p k
    have hdiff_int : |∫ s in tk..tk1, (g tk - g s)| ≤ h * ε₁ := by
      rw [intervalIntegral.integral_of_le htk_le, ← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := ε₁)
        (by rw [Real.volume_Ioc, htk_sub]; exact ENNReal.ofReal_lt_top) fun s hs ↦ ?_).trans_eq ?_
      · exact (huc tk (dyadicGridPoint_mem_Icc hab.le p (by omega)) s
          ⟨(dyadicGridPoint_mem_Icc hab.le p (by omega)).1.trans hs.1.le,
            hs.2.trans (dyadicGridPoint_mem_Icc hab.le p (by omega)).2⟩
          (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1]), neg_sub]
              linarith [hs.2, htk_sub, hh_lt])).le
      · rw [Real.volume_real_Ioc, htk_sub, max_eq_left hh_pos.le, mul_comm]
    have hsub_int : h * g tk - ∫ s in tk..tk1, g s = ∫ s in tk..tk1, (g tk - g s) := by
      rw [show h * g tk = ∫ _ in tk..tk1, g tk by
        rw [intervalIntegral.integral_const, smul_eq_mul, htk_sub],
        ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k hk_lt)]
    have hq_err := mul_lt_mul_of_pos_left (hp₁ p ((le_max_right _ _).trans hp) k hk_lt) hh_pos
    have htri : |h * q p k - ∫ s in tk..tk1, g s| ≤
        h * |q p k - g tk| + |∫ s in tk..tk1, (g tk - g s)| :=
      calc |h * q p k - ∫ s in tk..tk1, g s|
          = |h * (q p k - g tk) + (h * g tk - ∫ s in tk..tk1, g s)| := by ring_nf
        _ ≤ |h * (q p k - g tk)| + |h * g tk - ∫ s in tk..tk1, g s| := abs_add_le _ _
        _ = h * |q p k - g tk| + |∫ s in tk..tk1, (g tk - g s)| := by
            rw [abs_mul, abs_of_pos hh_pos, hsub_int]
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
    ((Finset.sum_lt_sum_of_nonempty (by simp) hterm).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  dsimp [h, ε₁]; field_simp [hba.ne', (by positivity : (2 : ℝ) ^ p ≠ 0)]

private lemma abs_sqrt_sub_sqrt_le_of_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |√x - √y| ≤ |x - y| / √c := by
  have hsq : x - y = (√x - √y) * (√x + √y) := by
    calc x - y = √x ^ 2 - √y ^ 2 := by
          rw [Real.sq_sqrt (hc.le.trans hx), Real.sq_sqrt (hc.le.trans hy)]
      _ = (√x - √y) * (√x + √y) := by ring
  have hsum : √c ≤ √x + √y := by
    linarith [Real.sqrt_le_sqrt hx, Real.sqrt_le_sqrt hy, Real.sqrt_pos.2 hc]
  have habs : |x - y| = |√x - √y| * (√x + √y) := by
    rw [hsq, abs_mul, abs_of_pos (lt_of_lt_of_le (Real.sqrt_pos.2 hc) hsum)]
  rw [le_div_iff₀ (Real.sqrt_pos.2 hc), habs]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

private lemma continuousAt_sincInv_zero :
    ContinuousAt (fun θ : ℝ ↦ if θ = 0 then (1 : ℝ) else θ / Real.sin θ) 0 := by
  have hd := hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_sin 0)
  rw [Real.cos_zero] at hd
  have hinv : Tendsto (fun x : ℝ ↦ x / Real.sin x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [one_div] using (hd.congr fun x ↦ by simp [slope_def_field] :
      Tendsto (fun x ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1)).inv₀ one_ne_zero
  refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hinv ε hε
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0, hε]
  · simpa [hx0] using hδ hx0 hx

private lemma tendsto_rice_upper_diffQuotient {a b : ℝ} (hab_lt : a < b)
    {r : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hvar : ∀ t ∈ Set.Icc a b, r t t = 1) (hr11_pos : ∀ t ∈ Set.Icc a b, 0 < r11 r t t)
    (u : ℝ) :
    (∃ p₀, ∀ p ≥ p₀, ∀ k < 2 ^ p,
        |r (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1))| < 1) ∧
      (∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ k < 2 ^ p,
        |((b - a) / (2 ^ p : ℝ))⁻¹ *
            (Real.arccos (r (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1))) /
              (2 * Real.pi) * Real.exp (-(u ^ 2) / 2)) -
          (Real.exp (-(u ^ 2) / 2) / (2 * Real.pi)) *
            √(r11 r (dyadicGridPoint a b p k) (dyadicGridPoint a b p k))| < ε) := by
  obtain ⟨_, _, _, _, _, _, _, hcr11⟩ :=
    hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  have hcr11_d : ContinuousOn (fun t ↦ r11 r t t) (Set.Icc a b) :=
    hcr11.comp (continuous_id.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hab_U ht, hab_U ht⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.2 hab_lt.le⟩ hcr11_d
  let c₀ : ℝ := r11 r t₀ t₀
  have hc₀ : 0 < c₀ := hr11_pos t₀ ht₀_mem
  obtain ⟨M₁₁, hM₁₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcr11_d
  let M : ℝ := max M₁₁ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ t ∈ Set.Icc a b, |r11 r t t| ≤ M := fun t ht ↦
    (Real.norm_eq_abs _ ▸ hM₁₁ t ht).trans (le_max_left _ _)
  let M_sqrt : ℝ := √M
  have hM_sqrt_bound : ∀ t ∈ Set.Icc a b, √(r11 r t t) ≤ M_sqrt := fun t ht ↦
    Real.sqrt_le_sqrt ((le_abs_self _).trans (hM_bound t ht))
  let Q : ℝ → ℝ → ℝ := fun t h ↦ (1 + r t (t + h)) * ((h * h)⁻¹ * (1 - r t (t + h)))
  have h_unif_Q : ∀ η > 0, ∃ δ > 0, ∀ t ∈ Set.Icc a b, ∀ h : ℝ,
      0 < h → t + h ∈ Set.Icc a b → h < δ →
        |r t (t + h) - 1| < η ∧ |Q t h - r11 r t t| < η := by
    intro η hη
    let η₀ : ℝ := min η (min 1 (η / (M + 3)))
    have hη₀_pos : 0 < η₀ := by positivity
    obtain ⟨δ, hδ_pos, hdq⟩ := exists_uniform_diff_quotients_c2 hab_lt.le hU hab_U hr_symm hcov_reg
      η₀ hη₀_pos
    refine ⟨δ, hδ_pos, fun t ht h hh_pos hth hh_lt ↦ ?_⟩
    obtain ⟨_, hdiff1, _, _, hdiff2⟩ :=
      hdq t ht t ht h h hh_pos.ne' hh_pos.ne'
        (by rwa [abs_of_pos hh_pos]) (by rwa [abs_of_pos hh_pos])
    have hρ1 : |r t (t + h) - 1| < η₀ := by simpa [hvar t ht] using hdiff1
    have hη₀_le1 : η₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hη₀_leη : η₀ ≤ η := min_le_left _ _
    have hD2_eq : (h * h)⁻¹ * (r (t + h) (t + h) - r (t + h) t - r t (t + h) + r t t) =
        2 * ((h * h)⁻¹ * (1 - r t (t + h))) := by
      rw [hvar (t + h) hth, hvar t ht, hr_symm (t + h) t]; ring
    set ρ := r t (t + h)
    set D₂ := 2 * ((h * h)⁻¹ * (1 - ρ))
    have hD2_err : |D₂ - r11 r t t| < η₀ := by rw [hD2_eq] at hdiff2; exact hdiff2
    have hsplit : Q t h - r11 r t t =
        ((1 + ρ) / 2) * (D₂ - r11 r t t) + ((ρ - 1) / 2) * r11 r t t := by
      dsimp [Q, D₂, ρ]; ring
    have h1ρ : |(1 + ρ) / 2| ≤ 2 := by
      have habs_ρ : |ρ - 1| ≤ 1 := hρ1.le.trans hη₀_le1
      rw [abs_le] at habs_ρ ⊢
      constructor <;> linarith
    have hρ1_half : |(ρ - 1) / 2| ≤ η₀ := by
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      rw [abs_div, h2]; linarith
    have hterm1 : |((1 + ρ) / 2) * (D₂ - r11 r t t)| ≤ 2 * η₀ := by
      rw [abs_mul]; exact mul_le_mul h1ρ hD2_err.le (abs_nonneg _) zero_le_two
    have hterm2 : |((ρ - 1) / 2) * r11 r t t| ≤ η₀ * M := by
      rw [abs_mul]; exact mul_le_mul hρ1_half (hM_bound t ht) (abs_nonneg _) hη₀_pos.le
    have hM3 : (M + 3) * η₀ ≤ η := by
      have hle : η₀ ≤ η / (M + 3) := (min_le_right _ _).trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
        (mul_div_cancel₀ η (by positivity))
    refine ⟨hρ1.trans_le hη₀_leη, ?_⟩
    rw [hsplit]
    have htri := abs_add_le (((1 + ρ) / 2) * (D₂ - r11 r t t)) (((ρ - 1) / 2) * r11 r t t)
    nlinarith
  have hQ_small : ∀ {t h : ℝ}, t ∈ Set.Icc a b → 0 < h → t + h ∈ Set.Icc a b →
      |r t (t + h) - 1| < 1 / 2 → |Q t h - r11 r t t| < c₀ / 2 →
      0 < r t (t + h) ∧ c₀ / 2 < Q t h ∧ |r t (t + h)| < 1 ∧
        1 - r t (t + h) ^ 2 = h ^ 2 * Q t h := by
    intro t h ht hh_pos hth hρ_half hQ_half
    have hρ_pos : 0 < r t (t + h) := by linarith [(abs_lt.1 hρ_half).1]
    have hQ_pos : c₀ / 2 < Q t h := by
      linarith [(abs_lt.1 hQ_half).1, show c₀ ≤ r11 r t t from ht₀_min ht]
    have h1_sub : 1 - r t (t + h) ^ 2 = h ^ 2 * Q t h := by
      dsimp [Q]; field_simp [hh_pos.ne']; ring
    have hρ_lt1 : |r t (t + h)| < 1 := (sq_lt_one_iff_abs_lt_one _).1
      (by linarith [mul_pos (sq_pos_of_pos hh_pos) (lt_trans (half_pos hc₀) hQ_pos), h1_sub])
    exact ⟨hρ_pos, hQ_pos, hρ_lt1, h1_sub⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := h_unif_Q (min (1 / 2) (c₀ / 2)) (by positivity)
    obtain ⟨p₀, hp₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ₀_pos (sub_pos.2 hab_lt))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨p₀, fun p hp k hk ↦ ?_⟩
    let t := dyadicGridPoint a b p k
    let h := (b - a) / (2 ^ p : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.2 hab_lt) (by positivity)
    have hth_eq : dyadicGridPoint a b p (k + 1) = t + h := by linarith [dyadicGridPoint_sub a b p k]
    obtain ⟨h1, h2⟩ := hδ₀ t (dyadicGridPoint_mem_Icc hab_lt.le p (by omega)) h hh_pos
      (hth_eq ▸ dyadicGridPoint_mem_Icc hab_lt.le p (by omega))
      (pow_two_step_lt (sub_pos.2 hab_lt) hp hp₀)
    rw [hth_eq]
    exact (hQ_small (dyadicGridPoint_mem_Icc hab_lt.le p (by omega)) hh_pos
      (hth_eq ▸ dyadicGridPoint_mem_Icc hab_lt.le p (by omega))
      (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_right _ _))).2.2.1
  · intro ε hε
    let C_u : ℝ := Real.exp (-(u ^ 2) / 2) / (2 * Real.pi)
    have hCu_pos : 0 < C_u := by positivity
    let η : ℝ := ε / C_u
    have hη_pos : 0 < η := div_pos hε hCu_pos
    let η₁ : ℝ := min (1 / 2) (η / (M_sqrt + 3))
    have hη₁_pos : 0 < η₁ := by positivity
    let sincInv : ℝ → ℝ := fun θ ↦ if θ = 0 then 1 else θ / Real.sin θ
    have hsinc_arccos : ContinuousAt (fun ρ ↦ sincInv (Real.arccos ρ)) 1 :=
      ContinuousAt.comp (f := Real.arccos) (g := sincInv)
        (by simpa [Real.arccos_one] using continuousAt_sincInv_zero)
        Real.continuous_arccos.continuousAt
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1 hsinc_arccos η₁ hη₁_pos
    let η₂ : ℝ := min (min (1 / 2) δ₁) (min (c₀ / 2) (η₁ * √(c₀ / 2)))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h_unif_Q η₂ (by positivity)
    obtain ⟨p₁, hp₁⟩ := exists_pow_lt_of_lt_one (div_pos hδ₂_pos (sub_pos.2 hab_lt))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨p₁, fun p hp k hk ↦ ?_⟩
    let t := dyadicGridPoint a b p k
    let h := (b - a) / (2 ^ p : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.2 hab_lt) (by positivity)
    have ht_icc : t ∈ Set.Icc a b := dyadicGridPoint_mem_Icc hab_lt.le p (by omega)
    have hth_eq : dyadicGridPoint a b p (k + 1) = t + h := by linarith [dyadicGridPoint_sub a b p k]
    have hth_icc : t + h ∈ Set.Icc a b := hth_eq ▸ dyadicGridPoint_mem_Icc hab_lt.le p (by omega)
    obtain ⟨h1, h2⟩ := hδ₂ t ht_icc h hh_pos hth_icc (pow_two_step_lt (sub_pos.2 hab_lt) hp hp₁)
    obtain ⟨hρ_pos, hQ_pos, hρ_lt1, h1_sub⟩ := hQ_small ht_icc hh_pos hth_icc
      (h1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (h2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    let ρ := r t (t + h)
    have hsin_eq : Real.sin (Real.arccos ρ) = h * √(Q t h) := by
      rw [Real.sin_arccos, h1_sub, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh_pos.le]
    have harccos_ne : Real.arccos ρ ≠ 0 := (Real.arccos_pos.2 (abs_lt.1 hρ_lt1).2).ne'
    have hsqrtQ_pos : 0 < √(Q t h) := Real.sqrt_pos.2 (lt_trans (half_pos hc₀) hQ_pos)
    have hrewrite : h⁻¹ * (Real.arccos ρ / (2 * Real.pi) * Real.exp (-(u ^ 2) / 2)) =
        C_u * (sincInv (Real.arccos ρ) * √(Q t h)) := by
      dsimp only [sincInv, C_u]
      rw [ite_eq_right harccos_ne, hsin_eq]
      field_simp [hh_pos.ne', Real.pi_ne_zero, hsqrtQ_pos.ne']
    have hsinc_err : |sincInv (Real.arccos ρ) - 1| < η₁ := by
      have hd : dist (sincInv (Real.arccos ρ)) (sincInv (Real.arccos 1)) < η₁ :=
        hδ₁ (by rw [Real.dist_eq]; exact h1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      simpa [sincInv, Real.arccos_one, Real.dist_eq] using hd
    have hsqrt_err : |√(Q t h) - √(r11 r t t)| < η₁ := by
      have hle := abs_sqrt_sub_sqrt_le_of_le (half_pos hc₀) hQ_pos.le
        ((half_le_self hc₀.le).trans (ht₀_min ht_icc))
      have hQ_lt : |Q t h - r11 r t t| < η₁ * √(c₀ / 2) :=
        h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact hle.trans_lt ((div_lt_iff₀ (Real.sqrt_pos.2 (half_pos hc₀))).2 hQ_lt)
    have hsqrtQ_le : |√(Q t h)| ≤ M_sqrt + 1 := by
      have h1' : |√(Q t h) - √(r11 r t t)| ≤ 1 :=
        hsqrt_err.le.trans ((min_le_left _ _).trans (by norm_num))
      have h2' : 0 ≤ √(Q t h) := Real.sqrt_nonneg _
      rw [abs_of_nonneg h2']
      linarith [(abs_le.1 h1').2, hM_sqrt_bound t ht_icc]
    have hprod_err : |sincInv (Real.arccos ρ) * √(Q t h) - √(r11 r t t)| < η := by
      have hsplit : sincInv (Real.arccos ρ) * √(Q t h) - √(r11 r t t) =
          (sincInv (Real.arccos ρ) - 1) * √(Q t h) + (√(Q t h) - √(r11 r t t)) := by ring
      have ht1 : |(sincInv (Real.arccos ρ) - 1) * √(Q t h)| ≤ η₁ * (M_sqrt + 1) := by
        rw [abs_mul]; exact mul_le_mul hsinc_err.le hsqrtQ_le (abs_nonneg _) hη₁_pos.le
      have hM3 : (M_sqrt + 3) * η₁ ≤ η := by
        have hle : η₁ ≤ η / (M_sqrt + 3) := min_le_right _ _
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
          (mul_div_cancel₀ η (by positivity))
      rw [hsplit]
      have htri := abs_add_le ((sincInv (Real.arccos ρ) - 1) * √(Q t h))
        (√(Q t h) - √(r11 r t t))
      nlinarith [Real.sqrt_nonneg M]
    rw [hth_eq, hrewrite, ← mul_sub, abs_mul, abs_of_pos hCu_pos]
    exact (mul_lt_mul_of_pos_left hprod_err hCu_pos).trans_eq (mul_div_cancel₀ ε hCu_pos.ne')

/-! ### One-Sided and Two-Sided Rice Supremum Bounds -/

/-- **Degenerate-interval sharpness of the Rice supremum bound**: at `a = b`, the tail probability
equals `1 - cdf (gaussianReal 0 1) u`, matching the Rice upper bound with equality. -/
theorem prob_exists_gt_singleton_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} {r : ℝ → ℝ → ℝ} (a u : ℝ) (hZ : IsGaussianProcess Z P)
    (hmean : ∀ t, ∫ ω, Z t ω ∂P = 0) (hr : ∀ s t, r s t = ∫ ω, Z s ω * Z t ω ∂P)
    (hvar : r a a = 1) :
    P.real {ω | ∃ t ∈ Set.Icc a a, u < Z t ω} =
      Real.exp (-(u ^ 2) / 2) / (2 * Real.pi) * (∫ t in a..a, √(r11 r t t)) +
        (1 - cdf (gaussianReal 0 1) u) := by
  have hset : {ω | ∃ t ∈ Set.Icc a a, u < Z t ω} = {ω | u < Z a ω} := by ext ω; simp
  rw [hset, measureReal_Ioi_of_unit_gaussian (hZ.hasGaussianLaw_eval a) (hmean a)
    (by rw [← hvar, hr a a]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq (Z a ω))) u,
    intervalIntegral.integral_same, mul_zero, zero_add]

/-- **One-dimensional Rice supremum bound**: for a centered, sample-path
continuous, unit-variance Gaussian process `Z` on `[a, b]` (`a ≤ b`) with `C²` covariance kernel
`r` on an open neighborhood `U ⊇ [a, b]` and `0 < r11 r t t` on `[a, b]`,
`P.real {ω | ∃ t ∈ Set.Icc a b, u < Z t ω} ≤
  Real.exp (-(u ^ 2) / 2) / (2 * Real.pi) * (∫ t in a..b, √(r11 r t t)) +
    (1 - cdf (gaussianReal 0 1) u)`. -/
theorem prob_exists_gt_Icc_le_rice {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} {r : ℝ → ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ : IsGaussianProcess Z P) (hmean : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Z s ω * Z t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hvar : ∀ t ∈ Set.Icc a b, r t t = 1) (hr11_pos : ∀ t ∈ Set.Icc a b, 0 < r11 r t t)
    (hcont : ∀ ω, ContinuousOn (Z · ω) (Set.Icc a b)) (u : ℝ) :
    P.real {ω | ∃ t ∈ Set.Icc a b, u < Z t ω} ≤
      Real.exp (-(u ^ 2) / 2) / (2 * Real.pi) * (∫ t in a..b, √(r11 r t t)) +
        (1 - cdf (gaussianReal 0 1) u) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact (prob_exists_gt_singleton_eq a u hZ hmean hr
      (hvar a (Set.left_mem_Icc.2 le_rfl))).le
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  let B : ℕ → Set Ω := dyadicUpcrossingSet Z a b u
  have hsub : {ω | ∃ t ∈ Set.Icc a b, u < Z t ω} ⊆ {ω | u < Z a ω} ∪ ⋃ p, B p := by
    intro ω hω
    rcases (exists_gt_Icc_iff_dyadic hab_lt (hcont ω)).1 hω with hfa | ⟨p, k, hk, hle, hgt⟩
    · exact Or.inl hfa
    · exact Or.inr (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk, ⟨hle, hgt⟩⟩⟩⟩)
  have ha_prob : P.real {ω | u < Z a ω} = 1 - cdf (gaussianReal 0 1) u :=
    measureReal_Ioi_of_unit_gaussian (hZ.hasGaussianLaw_eval a) (hmean a)
      (by rw [← hvar a (Set.left_mem_Icc.2 hab), hr a a]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq (Z a ω))) u
  have hB_tend : Tendsto (fun p ↦ P.real (B p)) atTop (𝓝 (P.real (⋃ p, B p))) :=
    ((ENNReal.continuousAt_toReal (measure_ne_top P (⋃ p, B p))).tendsto).comp
      (tendsto_measure_iUnion_atTop (dyadicUpcrossingSet_monotone Z a b u))
  obtain ⟨⟨p₀, hp₀⟩, hp₁⟩ := tendsto_rice_upper_diffQuotient hab_lt hU hab_U hr_symm hcov_reg hvar
    hr11_pos u
  obtain ⟨_, _, _, _, _, _, _, hcr11⟩ :=
    hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  have hcont_g : ContinuousOn (fun t ↦ (Real.exp (-(u ^ 2) / 2) / (2 * Real.pi)) * √(r11 r t t))
      (Set.Icc a b) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (hcr11.comp (continuous_id.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hab_U ht, hab_U ht⟩))
  let step : ℕ → ℝ := fun p ↦ (b - a) / (2 ^ p : ℝ)
  let q : ℕ → ℕ → ℝ := fun p k ↦ (step p)⁻¹ *
    (Real.arccos (r (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1))) /
      (2 * Real.pi) * Real.exp (-(u ^ 2) / 2))
  have hriem := tendsto_dyadic_riemann_sum_1d hab_lt hcont_g (q := q) hp₁
  have hBp_le : ∀ p ≥ p₀, P.real (B p) ≤
      ∑ k ∈ Finset.range (2 ^ p), step p * q p k := fun p hp ↦ by
    refine (measureReal_biUnion_finset_le (Finset.range (2 ^ p)) _).trans
      (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_lt : k < 2 ^ p := Finset.mem_range.1 hk
    let tk := dyadicGridPoint a b p k
    let tk1 := dyadicGridPoint a b p (k + 1)
    let I_pair : Finset ℝ := {tk, tk1}
    let L_pair : (I_pair → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun f := WithLp.toLp 2 ![f ⟨tk, by simp [I_pair]⟩, f ⟨tk1, by simp [I_pair]⟩]
        map_add' _ _ := by ext i; fin_cases i <;> rfl
        map_smul' _ _ := by ext i; fin_cases i <;> rfl }
    have hg_pair : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![Z tk ω, Z tk1 ω]) P := by
      simpa [Function.comp_def, L_pair] using
        (hZ.hasGaussianLaw I_pair).map L_pair.toContinuousLinearMap
    have hstep_pos : 0 < step p := div_pos (sub_pos.2 hab_lt) (by positivity)
    have hterm := measureReal_le_and_gt_of_hasGaussianLaw hg_pair (hmean tk) (hmean tk1)
      (by rw [← hvar tk (dyadicGridPoint_mem_Icc hab_lt.le p (by omega)), hr tk tk]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq (Z tk ω)))
      (by rw [← hvar tk1 (dyadicGridPoint_mem_Icc hab_lt.le p (by omega)), hr tk1 tk1]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ sq (Z tk1 ω)))
      (hr tk tk1) (hp₀ p hp k hk_lt) u
    refine hterm.trans_eq ?_
    dsimp [q]
    rw [← mul_assoc, mul_inv_cancel₀ hstep_pos.ne', one_mul]
  have hB_bound : P.real (⋃ p, B p) ≤
      Real.exp (-(u ^ 2) / 2) / (2 * Real.pi) * (∫ t in a..b, √(r11 r t t)) := by
    have hle := le_of_tendsto_of_tendsto hB_tend hriem (eventually_atTop.2 ⟨p₀, hBp_le⟩)
    rwa [intervalIntegral.integral_const_mul] at hle
  calc P.real {ω | ∃ t ∈ Set.Icc a b, u < Z t ω}
      ≤ P.real ({ω | u < Z a ω} ∪ ⋃ p, B p) := measureReal_mono hsub
    _ ≤ P.real {ω | u < Z a ω} + P.real (⋃ p, B p) := measureReal_union_le _ _
    _ ≤ (1 - cdf (gaussianReal 0 1) u) +
          Real.exp (-(u ^ 2) / 2) / (2 * Real.pi) * (∫ t in a..b, √(r11 r t t)) := by
        rw [ha_prob]; gcongr
    _ = Real.exp (-(u ^ 2) / 2) / (2 * Real.pi) * (∫ t in a..b, √(r11 r t t)) +
          (1 - cdf (gaussianReal 0 1) u) := add_comm _ _

/-- **Rice supremum bound in terms of `sSup`**: under the hypotheses of
`prob_exists_gt_Icc_le_rice`,
`P.real {ω | u < sSup ((Z · ω) '' Set.Icc a b)} ≤
  Real.exp (-(u ^ 2) / 2) / (2 * Real.pi) * (∫ t in a..b, √(r11 r t t)) +
    (1 - cdf (gaussianReal 0 1) u)`. -/
theorem prob_sSup_gt_Icc_le_rice {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} {r : ℝ → ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ : IsGaussianProcess Z P) (hmean : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Z s ω * Z t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hvar : ∀ t ∈ Set.Icc a b, r t t = 1) (hr11_pos : ∀ t ∈ Set.Icc a b, 0 < r11 r t t)
    (hcont : ∀ ω, ContinuousOn (Z · ω) (Set.Icc a b)) (u : ℝ) :
    P.real {ω | u < sSup ((Z · ω) '' Set.Icc a b)} ≤
      Real.exp (-(u ^ 2) / 2) / (2 * Real.pi) * (∫ t in a..b, √(r11 r t t)) +
        (1 - cdf (gaussianReal 0 1) u) := by
  have hset : {ω | u < sSup ((Z · ω) '' Set.Icc a b)} = {ω | ∃ t ∈ Set.Icc a b, u < Z t ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [lt_csSup_iff (isCompact_Icc.image_of_continuousOn (hcont ω)).bddAbove
      ((Set.nonempty_Icc.2 hab).image (Z · ω))]
    simp
  rw [hset]
  exact prob_exists_gt_Icc_le_rice hab hZ hmean hr hU hab_U hcov_reg hvar hr11_pos hcont u

/-- **Two-sided Rice supremum bound**: under the hypotheses of `prob_exists_gt_Icc_le_rice`,
`P.real {ω | ∃ t ∈ Set.Icc a b, u < |Z t ω|} ≤
  Real.exp (-(u ^ 2) / 2) / Real.pi * (∫ t in a..b, √(r11 r t t)) +
    2 * cdf (gaussianReal 0 1) (-u)`. -/
theorem prob_exists_abs_gt_Icc_le_rice {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} {r : ℝ → ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ : IsGaussianProcess Z P) (hmean : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Z s ω * Z t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hvar : ∀ t ∈ Set.Icc a b, r t t = 1) (hr11_pos : ∀ t ∈ Set.Icc a b, 0 < r11 r t t)
    (hcont : ∀ ω, ContinuousOn (Z · ω) (Set.Icc a b)) (u : ℝ) :
    P.real {ω | ∃ t ∈ Set.Icc a b, u < |Z t ω|} ≤
      Real.exp (-(u ^ 2) / 2) / Real.pi * (∫ t in a..b, √(r11 r t t)) +
        2 * cdf (gaussianReal 0 1) (-u) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let Zneg : ℝ → Ω → ℝ := fun t ω ↦ -Z t ω
  have hZneg : IsGaussianProcess Zneg P := ⟨fun I ↦ by
    let negLin : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun x u := -x u, map_add' _ _ := by ext u; simp; ring
        map_smul' _ _ := by ext u; simp }
    exact (hZ.hasGaussianLaw I).map negLin.toContinuousLinearMap⟩
  have hsub : {ω | ∃ t ∈ Set.Icc a b, u < |Z t ω|} ⊆
      {ω | ∃ t ∈ Set.Icc a b, u < Z t ω} ∪ {ω | ∃ t ∈ Set.Icc a b, u < Zneg t ω} := by
    rintro ω ⟨t, ht, hut⟩
    rcases lt_abs.1 hut with hpos | hneg
    · exact Or.inl ⟨t, ht, hpos⟩
    · exact Or.inr ⟨t, ht, hneg⟩
  have hb1 := prob_exists_gt_Icc_le_rice hab hZ hmean hr hU hab_U hcov_reg hvar hr11_pos hcont u
  have hb2 := prob_exists_gt_Icc_le_rice hab hZneg
    (fun t ↦ by simp [Zneg, integral_neg, hmean t])
    (fun s t ↦ by simp [Zneg, hr s t])
    hU hab_U hcov_reg hvar hr11_pos (fun ω ↦ (hcont ω).neg) u
  have hcdf := TauCeti.Probability.cdf_gaussianReal_zero_one_neg u
  calc P.real {ω | ∃ t ∈ Set.Icc a b, u < |Z t ω|}
      ≤ P.real ({ω | ∃ t ∈ Set.Icc a b, u < Z t ω} ∪ {ω | ∃ t ∈ Set.Icc a b, u < Zneg t ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | ∃ t ∈ Set.Icc a b, u < Z t ω} +
          P.real {ω | ∃ t ∈ Set.Icc a b, u < Zneg t ω} := measureReal_union_le _ _
    _ ≤ 2 * (Real.exp (-(u ^ 2) / 2) / (2 * Real.pi) * (∫ t in a..b, √(r11 r t t)) +
          (1 - cdf (gaussianReal 0 1) u)) := by linarith
    _ = Real.exp (-(u ^ 2) / 2) / Real.pi * (∫ t in a..b, √(r11 r t t)) +
          2 * cdf (gaussianReal 0 1) (-u) := by
        rw [hcdf, show Real.exp (-(u ^ 2) / 2) / (2 * Real.pi) =
          (Real.exp (-(u ^ 2) / 2) / Real.pi) / 2 by ring]
        ring

/-- **Two-sided Rice supremum bound in terms of `sSup`**: under the hypotheses of
`prob_exists_gt_Icc_le_rice`,
`P.real {ω | u < sSup ((fun t ↦ |Z t ω|) '' Set.Icc a b)} ≤
  Real.exp (-(u ^ 2) / 2) / Real.pi * (∫ t in a..b, √(r11 r t t)) +
    2 * cdf (gaussianReal 0 1) (-u)`. -/
theorem prob_sSup_abs_gt_Icc_le_rice {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} {r : ℝ → ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ : IsGaussianProcess Z P) (hmean : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Z s ω * Z t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hvar : ∀ t ∈ Set.Icc a b, r t t = 1) (hr11_pos : ∀ t ∈ Set.Icc a b, 0 < r11 r t t)
    (hcont : ∀ ω, ContinuousOn (Z · ω) (Set.Icc a b)) (u : ℝ) :
    P.real {ω | u < sSup ((fun t ↦ |Z t ω|) '' Set.Icc a b)} ≤
      Real.exp (-(u ^ 2) / 2) / Real.pi * (∫ t in a..b, √(r11 r t t)) +
        2 * cdf (gaussianReal 0 1) (-u) := by
  have hset : {ω | u < sSup ((fun t ↦ |Z t ω|) '' Set.Icc a b)} =
      {ω | ∃ t ∈ Set.Icc a b, u < |Z t ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [lt_csSup_iff (isCompact_Icc.image_of_continuousOn (hcont ω).abs).bddAbove
      ((Set.nonempty_Icc.2 hab).image (fun t ↦ |Z t ω|))]
    simp
  rw [hset]
  exact prob_exists_abs_gt_Icc_le_rice hab hZ hmean hr hU hab_U hcov_reg hvar hr11_pos hcont u

/-! ### Non-Vacuity Witness on the Stationary Cosine Process -/

/-- **Stationary cosine process witness**: for `Z t ω = ω 0 * cos t + ω 1 * sin t` under
`stdGaussian (EuclideanSpace ℝ (Fin 2))` on `[0, π]`, all hypotheses of `prob_exists_gt_Icc_le_rice`
hold with `r s t = cos (s - t)` and `r11 r t t = 1`, giving
`P.real {ω | ∃ t ∈ Set.Icc 0 Real.pi, u < Z t ω} ≤
  Real.exp (-(u ^ 2) / 2) / 2 + (1 - cdf (gaussianReal 0 1) u)`. -/
theorem prob_exists_gt_cos_witness (u : ℝ) :
    IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      IsGaussianProcess
        (fun t (ω : EuclideanSpace ℝ (Fin 2)) ↦ ω 0 * Real.cos t + ω 1 * Real.sin t)
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ t, ∫ ω : EuclideanSpace ℝ (Fin 2), (ω 0 * Real.cos t + ω 1 * Real.sin t)
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 0) ∧
      (∀ s t, Real.cos (s - t) = ∫ ω : EuclideanSpace ℝ (Fin 2),
        (ω 0 * Real.cos s + ω 1 * Real.sin s) * (ω 0 * Real.cos t + ω 1 * Real.sin t)
          ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, Real.cos (t - t) = 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, 0 < r11 (fun s t ↦ Real.cos (s - t)) t t) ∧
      (∀ ω : EuclideanSpace ℝ (Fin 2),
        ContinuousOn (fun t ↦ ω 0 * Real.cos t + ω 1 * Real.sin t) (Set.Icc 0 Real.pi)) ∧
      (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
        {ω | ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, u < ω 0 * Real.cos t + ω 1 * Real.sin t} ≤
        Real.exp (-(u ^ 2) / 2) / 2 + (1 - cdf (gaussianReal 0 1) u) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
  let Z : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t ω ↦ ω 0 * Real.cos t + ω 1 * Real.sin t
  let r : ℝ → ℝ → ℝ := fun s t ↦ Real.cos (s - t)
  obtain ⟨hgp0, hmean0, hinner⟩ := isGaussianProcess_inner_stdGaussian φ
  have hZ_eq : (fun t ω ↦ ⟪φ t, ω⟫) = Z := by
    ext t ω
    simp only [Z, φ, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  have hgp : IsGaussianProcess Z (stdGaussian (EuclideanSpace ℝ (Fin 2))) := hZ_eq ▸ hgp0
  have hmean : ∀ t, ∫ ω, Z t ω ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 0 := hZ_eq ▸ hmean0
  have hr : ∀ s t, r s t = ∫ ω, Z s ω * Z t ω ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) :=
    fun s t ↦ by
      rw [← hZ_eq, ← hinner s t]
      simp [φ, PiLp.inner_apply, Fin.sum_univ_two, r, Real.cos_sub, mul_comm]
  have hr11_s : ∀ s, r11 r s s = 1 := fun s ↦ by
    have hd01 : ∀ u, deriv (fun v ↦ Real.cos (u - v)) s = Real.sin (u - s) := fun u ↦ by
      have hd : HasDerivAt (fun v ↦ Real.cos (u - v)) (Real.sin (u - s)) s := by
        simpa using ((hasDerivAt_const s u).sub (hasDerivAt_id s)).cos
      exact hd.deriv
    have hd2 : HasDerivAt (fun u ↦ Real.sin (u - s)) (Real.cos (s - s)) s := by
      simpa using ((hasDerivAt_id s).sub_const s).sin
    rw [r11_def]; change deriv (fun u ↦ deriv (fun v ↦ Real.cos (u - v)) s) s = 1
    simp_rw [hd01]; rw [hd2.deriv, sub_self, Real.cos_zero]
  have hvar : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, r t t = 1 := fun t _ ↦ by simp [r]
  have hr11_pos : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, 0 < r11 r t t := fun t _ ↦ by
    rw [hr11_s t]; exact zero_lt_one
  have hcont : ∀ ω : EuclideanSpace ℝ (Fin 2), ContinuousOn (Z · ω) (Set.Icc 0 Real.pi) :=
    fun ω ↦ Continuous.continuousOn (by fun_prop)
  have hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (Set.univ ×ˢ Set.univ) := by
    have heq : Function.uncurry r = fun p : ℝ × ℝ ↦ Real.cos (p.1 - p.2) := by ext ⟨s, t⟩; rfl
    rw [heq]; exact ContDiff.contDiffOn (by fun_prop)
  have hbound := prob_exists_gt_Icc_le_rice Real.pi_pos.le hgp hmean hr isOpen_univ
    (Set.subset_univ _) hcov_reg hvar hr11_pos hcont u
  have hint_eq : (∫ t in (0 : ℝ)..Real.pi, √(r11 r t t)) = Real.pi := by
    simp_rw [hr11_s, Real.sqrt_one]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  refine ⟨inferInstance, hgp, hmean, hr, hvar, hr11_pos, hcont, ?_⟩
  refine hbound.trans_eq ?_
  rw [hint_eq]
  field_simp [Real.pi_ne_zero]

end ProbabilityTheory

end
