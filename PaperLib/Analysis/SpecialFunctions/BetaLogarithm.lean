module

public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Logarithmic Moments of the Euler Beta Integrand

This module establishes Lebesgue integrability and exact closed-form evaluations for the first and
second logarithmic moments of Euler's Beta kernel on `(0, 1)`, together with shifted
singularity-stepped variants valid for every positive parameter `p > 0` (including `0 < p < 1`).

## Main declarations

* `Real.integrableOn_rpow_sub_one_mul_log_one_sub`, `Real.integral_rpow_sub_one_mul_log_one_sub`:
  integrability and evaluation of `∫ t in Set.Ioo 0 1, t ^ (p - 1) * log (1 - t)` for `p > 0`.
* `Real.integrableOn_rpow_sub_one_mul_sq_log_one_sub`,
  `Real.integral_rpow_sub_one_mul_sq_log_one_sub`: integrability and evaluation of
  `∫ t in Set.Ioo 0 1, t ^ (p - 1) * (log (1 - t)) ^ 2` for `p > 0`.
* `Real.integrableOn_rpow_sub_two_mul_log_one_sub`, `Real.integral_rpow_sub_two_mul_log_one_sub`,
  `Real.integrableOn_rpow_sub_two_mul_one_sub_mul_log_one_sub`,
  `Real.integral_rpow_sub_two_mul_one_sub_mul_log_one_sub`: shifted first-moment integrability
  for all `p > 0` and exact evaluations for `p > 0`, `p ≠ 1`.
* `Real.integrableOn_rpow_sub_two_mul_sq_log_one_sub`,
  `Real.integral_rpow_sub_two_mul_sq_log_one_sub`,
  `Real.integrableOn_rpow_sub_three_mul_one_sub_mul_sq_log_one_sub`,
  `Real.integral_rpow_sub_three_mul_one_sub_mul_sq_log_one_sub`: shifted second-moment
  integrability for all `p > 0` and exact evaluations for `p > 0`, `p ≠ 1` (and `p ≠ 2`).
* `Real.integral_log_one_sub_Ioo_zero_one`, `Real.integral_sq_log_one_sub_Ioo_zero_one`:
  specializations at `p = 1`.

## References

* Aojun Li, Keying Ye, Min Wang, *Objective Bayesian analysis for the generalized exponential
  distribution*, arXiv:2309.13432 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Elementary logarithmic and power bounds on `(0, 1)` -/

private lemma neg_log_le_inv_mul_rpow_neg {w r : ℝ} (hw0 : 0 < w) (hr : 0 < r) :
    -log w ≤ r⁻¹ * w ^ (-r) := by
  have h1 : r * (-log w) ≤ exp (r * (-log w)) := by
    linarith [add_one_le_exp (r * (-log w))]
  have hexp : exp (r * (-log w)) = w ^ (-r) := by
    rw [rpow_def_of_pos hw0]
    congr 1
    ring
  rw [hexp] at h1
  calc
    -log w = r⁻¹ * (r * (-log w)) := by field_simp [hr.ne']
    _ ≤ r⁻¹ * w ^ (-r) := by gcongr

private lemma abs_log_one_sub_le_four_rpow {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |log (1 - t)| ≤ 4 * (1 - t) ^ (-(1 / 4 : ℝ)) := by
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t1 : 1 - t < 1 := by linarith [ht.1]
  rw [abs_of_neg (log_neg h1t0 h1t1)]
  simpa only [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] using
    neg_log_le_inv_mul_rpow_neg h1t0 (by norm_num : (0 : ℝ) < 1 / 4)

private lemma abs_log_one_sub_le_two_mul {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    |log (1 - t)| ≤ 2 * t := by
  have h1t0 : 0 < 1 - t := by linarith
  have h1t1 : 1 - t < 1 := by linarith
  rw [abs_of_neg (log_neg h1t0 h1t1)]
  have hlog : 1 - (1 - t)⁻¹ ≤ log (1 - t) := one_sub_inv_le_log_of_pos h1t0
  have hinv : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp [h1t0.ne']
    ring
  have hle : t / (1 - t) ≤ t / (1 / 2) :=
    div_le_div_of_nonneg_left ht0.le (by norm_num) (by linarith)
  linarith

private lemma rpow_le_max_on_Ico {t r : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t < 1) :
    t ^ r ≤ max ((1 / 2 : ℝ) ^ r) 1 := by
  rcases le_total 0 r with hr | hr
  · have hle : t ^ r ≤ (1 : ℝ) ^ r := rpow_le_rpow (by linarith) ht2.le hr
    simpa only [one_rpow] using le_trans hle (le_max_right _ _)
  · exact le_trans (rpow_le_rpow_of_nonpos (by norm_num) ht1 hr) (le_max_left _ _)

private lemma Ioo_zero_one_eq_union :
    Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 := by
  ext t
  constructor
  · rintro ⟨ht0, ht1⟩
    rcases lt_or_ge t (1 / 2) with ht | ht
    · exact Or.inl ⟨ht0, ht⟩
    · exact Or.inr ⟨ht, ht1⟩
  · rintro (⟨ht0, ht1⟩ | ⟨ht0, ht1⟩)
    · exact ⟨ht0, by linarith⟩
    · exact ⟨by linarith, ht1⟩

/-! ### Parametric differentiation of Euler's Beta integral at `q = 1` -/

private lemma hasDerivAt_Gamma_eq_mul_digamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt Gamma (Gamma x * digamma x) x := by
  have hlog := hasDerivAt_log_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hexp : HasDerivAt (fun u : ℝ ↦ exp ((log ∘ Gamma) u))
      (exp ((log ∘ Gamma) x) * digamma x) x := hlog.exp
  have hev : (fun u : ℝ ↦ exp ((log ∘ Gamma) u)) =ᶠ[𝓝 x] Gamma := by
    filter_upwards [Ioi_mem_nhds hx] with u (hu : 0 < u)
    exact exp_log (Gamma_pos_of_pos hu)
  rw [Function.comp_apply, exp_log (Gamma_pos_of_pos hx)] at hexp
  exact hexp.congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_beta_right {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    HasDerivAt (fun u : ℝ ↦ ProbabilityTheory.beta p u)
      (ProbabilityTheory.beta p q * (digamma q - digamma (p + q))) q := by
  have hpq : 0 < p + q := add_pos hp hq
  have hnum := (hasDerivAt_Gamma_eq_mul_digamma hq).const_mul (Gamma p)
  have hden : HasDerivAt (fun u : ℝ ↦ Gamma (p + u)) (Gamma (p + q) * digamma (p + q)) q := by
    have hc := (hasDerivAt_Gamma_eq_mul_digamma hpq).comp q ((hasDerivAt_id q).const_add p)
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdiv := hnum.div hden (Gamma_pos_of_pos hpq).ne'
  refine hdiv.congr_deriv ?_
  rw [ProbabilityTheory.beta]
  field_simp [(Gamma_pos_of_pos hpq).ne']

private lemma hasDerivAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt digamma (polygamma 1 x) x := by
  have hreg : ∀ k : ℕ, x + k ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd : DifferentiableAt ℝ digamma x := by
    simpa only [funext polygamma_zero] using differentiableAt_polygamma 0 hreg
  simpa only [polygamma_one] using hd.hasDerivAt

private lemma hasDerivAt_one_sub_rpow_const {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (q : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 - t) ^ (u - 1)) ((1 - t) ^ (q - 1) * log (1 - t)) q := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hc := (hasStrictDerivAt_const_rpow h1t (q - 1)).hasDerivAt.comp q
    ((hasDerivAt_id q).sub_const 1)
  exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma integral_rpow_mul_one_sub_rpow_Ioo {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ (q - 1) = ProbabilityTheory.beta p q := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hp hq]

private lemma integrableOn_and_integral_rpow_sub_one_mul_log_one_sub_near_one
    {p q₀ : ℝ} (hp : 0 < p) (hq₀ : q₀ ∈ Metric.ball (1 : ℝ) (1 / 4)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t) ^ (q₀ - 1) * log (1 - t)) (Ioo 0 1) ∧
      ∫ t in Ioo 0 1, t ^ (p - 1) * (1 - t) ^ (q₀ - 1) * log (1 - t) =
        ProbabilityTheory.beta p q₀ * (digamma q₀ - digamma (p + q₀)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let s : Set ℝ := Metric.ball (1 : ℝ) (1 / 4)
  let F : ℝ → ℝ → ℝ := fun q t ↦ t ^ (p - 1) * (1 - t) ^ (q - 1)
  let F' : ℝ → ℝ → ℝ := fun q t ↦ t ^ (p - 1) * (1 - t) ^ (q - 1) * log (1 - t)
  let bound : ℝ → ℝ := fun t ↦ 4 * (t ^ (p - 1) * (1 - t) ^ (1 / 2 - 1 : ℝ))
  have hq₀_pos : 0 < q₀ := by
    have hd : |q₀ - 1| < 1 / 4 := by simpa [s, Metric.mem_ball, Real.dist_eq] using hq₀
    linarith [(abs_lt.mp hd).1]
  have hs : s ∈ 𝓝 q₀ := Metric.isOpen_ball.mem_nhds hq₀
  have hF_meas : ∀ᶠ q in 𝓝 q₀, AEStronglyMeasurable (F q) μ :=
    Eventually.of_forall fun q ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have hF_int : Integrable (F q₀) μ :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hp, hq₀_pos⟩
  have hF'_meas : AEStronglyMeasurable (F' q₀) μ :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hbound_int : Integrable bound μ :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hp, by norm_num⟩).const_mul 4
  have h_bound : ∀ᵐ t ∂μ, ∀ q ∈ s, ‖F' q t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht q hq
    have hq_ge : -(1 / 4 : ℝ) ≤ q - 1 := by
      have hd : |q - 1| < 1 / 4 := by simpa [s, Metric.mem_ball, Real.dist_eq] using hq
      linarith [(abs_lt.mp hd).1]
    have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t1 : 1 - t ≤ 1 := by linarith [ht.1]
    have hpow : (1 - t) ^ (q - 1) ≤ (1 - t) ^ (-(1 / 4 : ℝ)) :=
      rpow_le_rpow_of_exponent_ge h1t0 h1t1 hq_ge
    have hlog := abs_log_one_sub_le_four_rpow ht
    have hadd : (1 - t) ^ (-(1 / 4 : ℝ)) * (1 - t) ^ (-(1 / 4 : ℝ)) =
        (1 - t) ^ (1 / 2 - 1 : ℝ) := by
      rw [← rpow_add h1t0]
      congr 1
      norm_num
    have ht_nn : 0 ≤ t ^ (p - 1) := rpow_nonneg ht.1.le _
    have h1t_nn : 0 ≤ (1 - t) ^ (-(1 / 4 : ℝ)) := rpow_nonneg h1t0.le _
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg ht_nn, abs_of_nonneg (rpow_nonneg h1t0.le _)]
    calc
      t ^ (p - 1) * (1 - t) ^ (q - 1) * |log (1 - t)|
        ≤ t ^ (p - 1) * (1 - t) ^ (-(1 / 4 : ℝ)) * (4 * (1 - t) ^ (-(1 / 4 : ℝ))) := by
          gcongr
      _ = 4 * (t ^ (p - 1) * ((1 - t) ^ (-(1 / 4 : ℝ)) * (1 - t) ^ (-(1 / 4 : ℝ)))) := by
          ring
      _ = 4 * (t ^ (p - 1) * (1 - t) ^ (1 / 2 - 1 : ℝ)) := by rw [hadd]
  have h_diff : ∀ᵐ t ∂μ, ∀ q ∈ s, HasDerivAt (F · t) (F' q t) q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht q _
    refine ((hasDerivAt_one_sub_rpow_const ht q).const_mul (t ^ (p - 1))).congr_deriv ?_
    dsimp only [F']
    ring
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hev : (fun q : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, F q t) =ᶠ[𝓝 q₀]
      fun q : ℝ ↦ ProbabilityTheory.beta p q := by
    filter_upwards [hs] with q hq
    have hq_pos : 0 < q := by
      have hd : |q - 1| < 1 / 4 := by simpa [s, Metric.mem_ball, Real.dist_eq] using hq
      linarith [(abs_lt.mp hd).1]
    exact integral_rpow_mul_one_sub_rpow_Ioo hp hq_pos
  have hval := (hderiv.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_beta_right hp hq₀_pos)
  exact ⟨hF'_int, hval⟩

/-- Integrability of `t ^ (p - 1) * log (1 - t)` on `(0, 1)` for `p > 0`. -/
theorem integrableOn_rpow_sub_one_mul_log_one_sub {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * log (1 - t)) (Set.Ioo 0 1) := by
  have h := (integrableOn_and_integral_rpow_sub_one_mul_log_one_sub_near_one hp
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).1
  exact h.congr_fun (fun t _ ↦ by simp) measurableSet_Ioo

/-- **First Beta-logarithm integral** (`p > 0`):
`∫ t in (0, 1), t ^ (p - 1) * log (1 - t) = -(ψ(p + 1) + γ) / p`. -/
theorem integral_rpow_sub_one_mul_log_one_sub {p : ℝ} (hp : 0 < p) :
    ∫ t in Set.Ioo 0 1, t ^ (p - 1) * log (1 - t) =
      -(digamma (p + 1) + eulerMascheroniConstant) / p := by
  have h := (integrableOn_and_integral_rpow_sub_one_mul_log_one_sub_near_one hp
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).2
  have hcongr : ∫ t in Set.Ioo 0 1, t ^ (p - 1) * log (1 - t) =
      ∫ t in Set.Ioo 0 1, t ^ (p - 1) * (1 - t) ^ ((1 : ℝ) - 1) * log (1 - t) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp
  rw [hcongr, h, ProbabilityTheory.beta_one_right hp.le, digamma_one]
  ring

private lemma integrableOn_and_integral_rpow_sub_one_mul_sq_log_one_sub {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (log (1 - t)) ^ 2) (Set.Ioo 0 1) ∧
      ∫ t in Set.Ioo 0 1, t ^ (p - 1) * (log (1 - t)) ^ 2 =
        ((digamma (p + 1) + eulerMascheroniConstant) ^ 2 + π ^ 2 / 6 -
          polygamma 1 (p + 1)) / p := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let s : Set ℝ := Metric.ball (1 : ℝ) (1 / 4)
  let F' : ℝ → ℝ → ℝ := fun q t ↦ t ^ (p - 1) * (1 - t) ^ (q - 1) * log (1 - t)
  let F'' : ℝ → ℝ → ℝ := fun q t ↦ t ^ (p - 1) * (1 - t) ^ (q - 1) * (log (1 - t)) ^ 2
  let bound : ℝ → ℝ := fun t ↦ 16 * (t ^ (p - 1) * (1 - t) ^ (1 / 4 - 1 : ℝ))
  have hs : s ∈ 𝓝 (1 : ℝ) := Metric.ball_mem_nhds 1 (by norm_num)
  have hF'_meas : ∀ᶠ q in 𝓝 (1 : ℝ), AEStronglyMeasurable (F' q) μ :=
    Eventually.of_forall fun q ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have hF'_int : Integrable (F' 1) μ :=
    (integrableOn_and_integral_rpow_sub_one_mul_log_one_sub_near_one hp
      (Metric.mem_ball_self (by norm_num))).1
  have hF''_meas : AEStronglyMeasurable (F'' 1) μ :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hbound_int : Integrable bound μ :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hp, by norm_num⟩).const_mul 16
  have h_bound : ∀ᵐ t ∂μ, ∀ q ∈ s, ‖F'' q t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht q hq
    have hq_ge : -(1 / 4 : ℝ) ≤ q - 1 := by
      have hd : |q - 1| < 1 / 4 := by simpa [s, Metric.mem_ball, Real.dist_eq] using hq
      linarith [(abs_lt.mp hd).1]
    have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t1 : 1 - t ≤ 1 := by linarith [ht.1]
    have hpow : (1 - t) ^ (q - 1) ≤ (1 - t) ^ (-(1 / 4 : ℝ)) :=
      rpow_le_rpow_of_exponent_ge h1t0 h1t1 hq_ge
    have hlog := abs_log_one_sub_le_four_rpow ht
    have hlog_sq : (log (1 - t)) ^ 2 ≤ 16 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
      have hsq : |log (1 - t)| ^ 2 ≤ (4 * (1 - t) ^ (-(1 / 4 : ℝ))) ^ 2 := by gcongr
      rw [sq_abs] at hsq
      have hpow2 : ((1 - t) ^ (-(1 / 4 : ℝ))) ^ 2 = (1 - t) ^ (-(1 / 2 : ℝ)) := by
        rw [← rpow_natCast ((1 - t) ^ (-(1 / 4 : ℝ))) 2, ← rpow_mul h1t0.le]
        congr 1
        norm_num
      calc
        (log (1 - t)) ^ 2 ≤ (4 * (1 - t) ^ (-(1 / 4 : ℝ))) ^ 2 := hsq
        _ = 16 * ((1 - t) ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
        _ = 16 * (1 - t) ^ (-(1 / 2 : ℝ)) := by rw [hpow2]
    have hadd : (1 - t) ^ (-(1 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) =
        (1 - t) ^ (1 / 4 - 1 : ℝ) := by
      rw [← rpow_add h1t0]
      congr 1
      norm_num
    have ht_nn : 0 ≤ t ^ (p - 1) := rpow_nonneg ht.1.le _
    have h1t_nn : 0 ≤ (1 - t) ^ (-(1 / 4 : ℝ)) := rpow_nonneg h1t0.le _
    dsimp only [F'', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg ht_nn, abs_of_nonneg (rpow_nonneg h1t0.le _),
      abs_of_nonneg (sq_nonneg _)]
    calc
      t ^ (p - 1) * (1 - t) ^ (q - 1) * (log (1 - t)) ^ 2
        ≤ t ^ (p - 1) * (1 - t) ^ (-(1 / 4 : ℝ)) * (16 * (1 - t) ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = 16 * (t ^ (p - 1) * ((1 - t) ^ (-(1 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)))) := by
          ring
      _ = 16 * (t ^ (p - 1) * (1 - t) ^ (1 / 4 - 1 : ℝ)) := by rw [hadd]
  have h_diff : ∀ᵐ t ∂μ, ∀ q ∈ s, HasDerivAt (F' · t) (F'' q t) q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht q _
    refine (((hasDerivAt_one_sub_rpow_const ht q).const_mul (t ^ (p - 1))).mul_const
      (log (1 - t))).congr_deriv ?_
    dsimp only [F'']
    ring
  obtain ⟨hF''_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF'_meas hF'_int hF''_meas h_bound hbound_int h_diff
  have hev : (fun q : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, F' q t) =ᶠ[𝓝 (1 : ℝ)]
      fun q : ℝ ↦ ProbabilityTheory.beta p q * (digamma q - digamma (p + q)) := by
    filter_upwards [hs] with q hq
    exact (integrableOn_and_integral_rpow_sub_one_mul_log_one_sub_near_one hp hq).2
  have hbeta := hasDerivAt_beta_right hp zero_lt_one
  have hdig1 := hasDerivAt_digamma_of_pos zero_lt_one
  have hdig2 : HasDerivAt (fun q : ℝ ↦ digamma (p + q)) (polygamma 1 (p + 1)) 1 := by
    have hc := (hasDerivAt_digamma_of_pos (by linarith : 0 < p + 1)).comp 1
      ((hasDerivAt_id 1).const_add p)
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hrhs := hbeta.mul (hdig1.sub hdig2)
  have hval := (hderiv.congr_of_eventuallyEq hev.symm).unique hrhs
  dsimp only [Pi.sub_apply] at hval
  have hF''1_eq : EqOn (fun t : ℝ ↦ t ^ (p - 1) * (log (1 - t)) ^ 2) (F'' 1) (Ioo 0 1) :=
    fun t _ ↦ by simp [F'']
  refine ⟨IntegrableOn.congr_fun hF''_int (fun t _ ↦ by simp [F'']) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hF''1_eq, hval,
    ProbabilityTheory.beta_one_right hp.le, digamma_one, polygamma_one_one]
  ring

/-- Integrability of `t ^ (p - 1) * (log (1 - t)) ^ 2` on `(0, 1)` for `p > 0`. -/
theorem integrableOn_rpow_sub_one_mul_sq_log_one_sub {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (log (1 - t)) ^ 2) (Set.Ioo 0 1) :=
  (integrableOn_and_integral_rpow_sub_one_mul_sq_log_one_sub hp).1

/-- **Second Beta-logarithm integral** (`p > 0`):
`∫ t in (0, 1), t ^ (p - 1) * (log (1 - t)) ^ 2 =`
`((ψ(p + 1) + γ)² + π² / 6 - ψ^{(1)}(p + 1)) / p`. -/
theorem integral_rpow_sub_one_mul_sq_log_one_sub {p : ℝ} (hp : 0 < p) :
    ∫ t in Set.Ioo 0 1, t ^ (p - 1) * (log (1 - t)) ^ 2 =
      ((digamma (p + 1) + eulerMascheroniConstant) ^ 2 + π ^ 2 / 6 -
        polygamma 1 (p + 1)) / p :=
  (integrableOn_and_integral_rpow_sub_one_mul_sq_log_one_sub hp).2

/-! ### Shifted singularity-stepped integrals for `p > 0` -/

private lemma integrableOn_Ioo_log_one_sub :
    IntegrableOn (fun t : ℝ ↦ log (1 - t)) (Ioo (0 : ℝ) 1) := by
  simpa using (integrableOn_rpow_sub_one_mul_log_one_sub zero_lt_one).congr_fun
    (fun t _ ↦ by simp) measurableSet_Ioo

private lemma integrableOn_Ioo_sq_log_one_sub :
    IntegrableOn (fun t : ℝ ↦ (log (1 - t)) ^ 2) (Ioo (0 : ℝ) 1) := by
  simpa using (integrableOn_rpow_sub_one_mul_sq_log_one_sub zero_lt_one).congr_fun
    (fun t _ ↦ by simp) measurableSet_Ioo

/-- Integrability of `t ^ (p - 2) * log (1 - t)` on `(0, 1)` for all `p > 0`. -/
theorem integrableOn_rpow_sub_two_mul_log_one_sub {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 2) * log (1 - t)) (Set.Ioo 0 1) := by
  rw [Ioo_zero_one_eq_union]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (p - 1)) (Ioo 0 (1 / 2)) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
        (by linarith : -1 < p - 1)).const_mul 2
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hlog := abs_log_one_sub_le_two_mul ht.1 ht.2
    have hrpow : t ^ (p - 2) * t = t ^ (p - 1) := by
      rw [← rpow_add_one ht.1.ne' (p - 2)]
      congr 1
      ring
    have ht_nn : 0 ≤ t ^ (p - 2) := rpow_nonneg ht.1.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nn]
    calc
      t ^ (p - 2) * |log (1 - t)| ≤ t ^ (p - 2) * (2 * t) := by gcongr
      _ = 2 * (t ^ (p - 2) * t) := by ring
      _ = 2 * t ^ (p - 1) := by rw [hrpow]
  · let M : ℝ := max ((1 / 2 : ℝ) ^ (p - 2)) 1
    have hdom : IntegrableOn (fun t : ℝ ↦ M * ‖log (1 - t)‖) (Ico (1 / 2) 1) :=
      (integrableOn_Ioo_log_one_sub.mono_set
        (Ico_subset_Ioo_left (by norm_num : (0 : ℝ) < 1 / 2))).norm.const_mul M
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg ht0 _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (rpow_le_max_on_Ico ht.1 ht.2) (abs_nonneg _)

/-- Integrability of `t ^ (p - 2) * (1 - t) * log (1 - t)` on `(0, 1)` for all `p > 0`. -/
theorem integrableOn_rpow_sub_two_mul_one_sub_mul_log_one_sub {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 2) * (1 - t) * log (1 - t)) (Set.Ioo 0 1) := by
  refine ((integrableOn_rpow_sub_two_mul_log_one_sub hp).sub
    (integrableOn_rpow_sub_one_mul_log_one_sub hp)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have hrpow : t ^ (p - 1) = t ^ (p - 2) * t := by
    rw [← rpow_add_one ht.1.ne' (p - 2)]
    congr 1
    ring
  dsimp only [Pi.sub_apply]
  rw [hrpow]
  ring

private lemma hasDerivAt_one_sub_mul_log_one_sub {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ (1 - u) * log (1 - u)) (-log (1 - t) - 1) t := by
  have h1t : (1 - t) ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
  have hlog : HasDerivAt (fun u : ℝ ↦ log (1 - u)) ((-1) / (1 - t)) t := hsub.log h1t
  refine (hsub.mul hlog).congr_deriv ?_
  field_simp [h1t]
  ring

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_mem_nhdsWithin.mono fun t (ht : t < 1) ↦ sub_pos.mpr ht⟩
  have hc : ContinuousAt (fun t : ℝ ↦ (1 : ℝ) - t) 1 := continuousAt_const.sub continuousAt_id
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_mul_log_one_sub_nhdsLT_one :
    Tendsto (fun t : ℝ ↦ (1 - t) * log (1 - t)) (𝓝[<] 1) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp tendsto_one_sub_nhdsLT_one
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t _
  simp only [Function.comp_apply, rpow_one]
  ring

private lemma tendsto_rpow_mul_one_sub_mul_log_one_sub_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ t ^ (q - 1) * ((1 - t) * log (1 - t))) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun t : ℝ ↦ 2 * t ^ q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (hid.rpow_const_nhds_zero hq).const_mul 2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have hlog := abs_log_one_sub_le_two_mul ht.1 ht.2
  have h1t0 : 0 ≤ 1 - t := by linarith [ht.2]
  have h1t1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hrpow : t ^ (q - 1) * t = t ^ q := by
    rw [← rpow_add_one ht.1.ne' (q - 1)]
    congr 1
    ring
  have ht_nn : 0 ≤ t ^ (q - 1) := rpow_nonneg ht.1.le _
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg ht_nn, abs_of_nonneg h1t0]
  calc
    t ^ (q - 1) * ((1 - t) * |log (1 - t)|)
      ≤ t ^ (q - 1) * (1 * (2 * t)) := by gcongr
    _ = 2 * (t ^ (q - 1) * t) := by ring
    _ = 2 * t ^ q := by rw [hrpow]

private lemma mul_integral_rpow_sub_two_mul_one_sub_mul_log_one_sub {p : ℝ} (hp : 0 < p) :
    (p - 1) * ∫ t in Set.Ioo 0 1, t ^ (p - 2) * (1 - t) * log (1 - t) =
      (∫ t in Set.Ioo 0 1, t ^ (p - 1) * log (1 - t)) + 1 / p := by
  let F : ℝ → ℝ := fun t ↦ t ^ (p - 1) * ((1 - t) * log (1 - t))
  let F' : ℝ → ℝ := fun t ↦
    (p - 1) * (t ^ (p - 2) * (1 - t) * log (1 - t)) - t ^ (p - 1) * log (1 - t) - t ^ (p - 1)
  have hint1 := (integrableOn_rpow_sub_two_mul_one_sub_mul_log_one_sub hp).const_mul (p - 1)
  have hint2 := integrableOn_rpow_sub_one_mul_log_one_sub hp
  have hint3 : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith : -1 < p - 1)
  have hF'_int : IntegrableOn F' (Ioo 0 1) := (hint1.sub hint2).sub hint3
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := by
      simpa only [show p - 1 - 1 = p - 2 by ring] using
        hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.1.ne')
    refine (hpow.mul (hasDerivAt_one_sub_mul_log_one_sub ht)).congr_deriv ?_
    dsimp only [F']
    ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_mul_one_sub_mul_log_one_sub_nhdsGT_zero hp
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (p - 1)) 1 :=
        continuousAt_rpow_const 1 (p - 1) (Or.inl one_ne_zero)
      simpa only [one_rpow] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hpow.mul tendsto_one_sub_mul_log_one_sub_nhdsLT_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hF'_int) hlim0 hlim1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_self] at hftc
  have hsplit : ∫ t in Ioo (0 : ℝ) 1, F' t =
      (p - 1) * (∫ t in Ioo (0 : ℝ) 1, t ^ (p - 2) * (1 - t) * log (1 - t)) -
        (∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * log (1 - t)) -
        ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) := by
    calc
      ∫ t in Ioo (0 : ℝ) 1, F' t
        = ∫ t in Ioo (0 : ℝ) 1,
            (((p - 1) * (t ^ (p - 2) * (1 - t) * log (1 - t)) -
              t ^ (p - 1) * log (1 - t)) - t ^ (p - 1)) := rfl
      _ = (∫ t in Ioo (0 : ℝ) 1,
            (p - 1) * (t ^ (p - 2) * (1 - t) * log (1 - t)) - t ^ (p - 1) * log (1 - t)) -
            ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) := integral_sub (hint1.sub hint2) hint3
      _ = ((∫ t in Ioo (0 : ℝ) 1, (p - 1) * (t ^ (p - 2) * (1 - t) * log (1 - t))) -
            ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * log (1 - t)) -
            ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) := by rw [integral_sub hint1 hint2]
      _ = _ := by rw [integral_const_mul]
  have hp_int : ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) = 1 / p := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < p - 1))]
    have hp0 : p - 1 + 1 = p := by ring
    rw [hp0, zero_rpow hp.ne', one_rpow, sub_zero]
  rw [hsplit, hp_int] at hftc
  linarith

/-- **Shifted Beta-logarithm integral with `(1 - t)` factor** (`p > 0`, `p ≠ 1`):
`∫ t in (0, 1), t ^ (p - 2) * (1 - t) * log (1 - t) = (ψ(2) - ψ(p + 1)) / (p * (p - 1))`. -/
theorem integral_rpow_sub_two_mul_one_sub_mul_log_one_sub {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) :
    ∫ t in Set.Ioo 0 1, t ^ (p - 2) * (1 - t) * log (1 - t) =
      (digamma 2 - digamma (p + 1)) / (p * (p - 1)) := by
  have hmul := mul_integral_rpow_sub_two_mul_one_sub_mul_log_one_sub hp
  rw [integral_rpow_sub_one_mul_log_one_sub hp] at hmul
  have hdig2 : digamma 2 = 1 - eulerMascheroniConstant := by
    have h := digamma_apply_add_one (x := 1) fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, digamma_one] at h
    norm_num at h
    linarith
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  rw [hdig2]
  field_simp [hp.ne', hp1'] at hmul ⊢
  linarith

/-- **Shifted first Beta-logarithm integral** (`p > 0`, `p ≠ 1`):
`∫ t in (0, 1), t ^ (p - 2) * log (1 - t) = -(ψ(p) + γ) / (p - 1)`. -/
theorem integral_rpow_sub_two_mul_log_one_sub {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) :
    ∫ t in Set.Ioo 0 1, t ^ (p - 2) * log (1 - t) =
      -(digamma p + eulerMascheroniConstant) / (p - 1) := by
  have hsplit : ∫ t in Set.Ioo 0 1, t ^ (p - 2) * log (1 - t) =
      (∫ t in Set.Ioo 0 1, t ^ (p - 2) * (1 - t) * log (1 - t)) +
        ∫ t in Set.Ioo 0 1, t ^ (p - 1) * log (1 - t) := by
    rw [← integral_add (integrableOn_rpow_sub_two_mul_one_sub_mul_log_one_sub hp)
      (integrableOn_rpow_sub_one_mul_log_one_sub hp)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hrpow : t ^ (p - 1) = t ^ (p - 2) * t := by
      rw [← rpow_add_one ht.1.ne' (p - 2)]
      congr 1
      ring
    rw [hrpow]
    ring
  rw [hsplit, integral_rpow_sub_two_mul_one_sub_mul_log_one_sub hp hp1,
    integral_rpow_sub_one_mul_log_one_sub hp]
  have hdig2 : digamma 2 = 1 - eulerMascheroniConstant := by
    have h := digamma_apply_add_one (x := 1) fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, digamma_one] at h
    norm_num at h
    linarith
  have hdigp : digamma (p + 1) = digamma p + 1 / p :=
    digamma_apply_add_one fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hdig2, hdigp]
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  field_simp [hp.ne', hp1']
  ring

/-- Integrability of `t ^ (p - 2) * (log (1 - t)) ^ 2` on `(0, 1)` for all `p > 0`. -/
theorem integrableOn_rpow_sub_two_mul_sq_log_one_sub {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 2) * (log (1 - t)) ^ 2) (Set.Ioo 0 1) := by
  rw [Ioo_zero_one_eq_union]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun t : ℝ ↦ 4 * t ^ p) (Ioo 0 (1 / 2)) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
        (by linarith : -1 < p)).const_mul 4
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hlog := abs_log_one_sub_le_two_mul ht.1 ht.2
    have hlog_sq : (log (1 - t)) ^ 2 ≤ 4 * t ^ 2 := by
      have hsq : |log (1 - t)| ^ 2 ≤ (2 * t) ^ 2 := by gcongr
      rw [sq_abs] at hsq
      linarith
    have hrpow : t ^ (p - 2) * t ^ 2 = t ^ p := by
      rw [← rpow_natCast t 2, ← rpow_add ht.1]
      congr 1
      ring
    have ht_nn : 0 ≤ t ^ (p - 2) := rpow_nonneg ht.1.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nn,
      abs_of_nonneg (sq_nonneg _)]
    calc
      t ^ (p - 2) * (log (1 - t)) ^ 2 ≤ t ^ (p - 2) * (4 * t ^ 2) := by gcongr
      _ = 4 * (t ^ (p - 2) * t ^ 2) := by ring
      _ = 4 * t ^ p := by rw [hrpow]
  · let M : ℝ := max ((1 / 2 : ℝ) ^ (p - 2)) 1
    have hdom : IntegrableOn (fun t : ℝ ↦ M * ‖(log (1 - t)) ^ 2‖) (Ico (1 / 2) 1) :=
      (integrableOn_Ioo_sq_log_one_sub.mono_set
        (Ico_subset_Ioo_left (by norm_num : (0 : ℝ) < 1 / 2))).norm.const_mul M
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg ht0 _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (rpow_le_max_on_Ico ht.1 ht.2) (abs_nonneg _)

/-- Integrability of `t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2` on `(0, 1)` for all `p > 0`. -/
theorem integrableOn_rpow_sub_three_mul_one_sub_mul_sq_log_one_sub {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2) (Set.Ioo 0 1) := by
  rw [Ioo_zero_one_eq_union]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun t : ℝ ↦ 4 * t ^ (p - 1)) (Ioo 0 (1 / 2)) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
        (by linarith : -1 < p - 1)).const_mul 4
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hlog := abs_log_one_sub_le_two_mul ht.1 ht.2
    have hlog_sq : (log (1 - t)) ^ 2 ≤ 4 * t ^ 2 := by
      have hsq : |log (1 - t)| ^ 2 ≤ (2 * t) ^ 2 := by gcongr
      rw [sq_abs] at hsq
      linarith
    have hrpow : t ^ (p - 3) * t ^ 2 = t ^ (p - 1) := by
      rw [← rpow_natCast t 2, ← rpow_add ht.1]
      congr 1
      ring
    have h1t0 : 0 ≤ 1 - t := by linarith [ht.2]
    have h1t1 : 1 - t ≤ 1 := by linarith [ht.1]
    have ht_nn : 0 ≤ t ^ (p - 3) := rpow_nonneg ht.1.le _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht_nn,
      abs_of_nonneg h1t0, abs_of_nonneg (sq_nonneg _)]
    calc
      t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2
        ≤ t ^ (p - 3) * 1 * (4 * t ^ 2) := by gcongr
      _ = 4 * (t ^ (p - 3) * t ^ 2) := by ring
      _ = 4 * t ^ (p - 1) := by rw [hrpow]
  · let M : ℝ := max ((1 / 2 : ℝ) ^ (p - 3)) 1
    have hdom : IntegrableOn (fun t : ℝ ↦ M * ‖(log (1 - t)) ^ 2‖) (Ico (1 / 2) 1) :=
      (integrableOn_Ioo_sq_log_one_sub.mono_set
        (Ico_subset_Ioo_left (by norm_num : (0 : ℝ) < 1 / 2))).norm.const_mul M
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have h1t0 : 0 ≤ 1 - t := by linarith [ht.2]
    have h1t1 : 1 - t ≤ 1 := by linarith [ht.1]
    have ht_nn : 0 ≤ t ^ (p - 3) := rpow_nonneg ht0 _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht_nn,
      abs_of_nonneg h1t0, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    calc
      t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2
        ≤ M * 1 * (log (1 - t)) ^ 2 := by gcongr; exact rpow_le_max_on_Ico ht.1 ht.2
      _ = M * (log (1 - t)) ^ 2 := by ring

private lemma hasDerivAt_one_sub_mul_sq_log_one_sub {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ (1 - u) * (log (1 - u)) ^ 2)
      (-(log (1 - t)) ^ 2 - 2 * log (1 - t)) t := by
  have h1t : (1 - t) ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
  have hlog : HasDerivAt (fun u : ℝ ↦ log (1 - u)) ((-1) / (1 - t)) t := hsub.log h1t
  refine (hsub.mul (hlog.pow 2)).congr_deriv ?_
  dsimp only [Pi.pow_apply]
  field_simp [h1t]
  ring

private lemma tendsto_one_sub_mul_sq_log_one_sub_nhdsLT_one :
    Tendsto (fun t : ℝ ↦ (1 - t) * (log (1 - t)) ^ 2) (𝓝[<] 1) (𝓝 0) := by
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero
    (by norm_num : (0 : ℝ) < 1 / 2)).pow 2).comp tendsto_one_sub_nhdsLT_one
  rw [zero_pow two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : t < 1)
  have h1t : 0 ≤ 1 - t := (sub_pos.mpr ht).le
  simp only [Function.comp_apply, mul_pow]
  rw [← rpow_natCast ((1 - t) ^ (1 / 2 : ℝ)) 2, ← rpow_mul h1t]
  norm_num
  ring

private lemma tendsto_rpow_mul_one_sub_mul_sq_log_one_sub_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ t ^ (q - 1) * ((1 - t) * (log (1 - t)) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun t : ℝ ↦ 4 * t ^ (q + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (hid.rpow_const_nhds_zero (by linarith : 0 < q + 1)).const_mul 4
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have hlog := abs_log_one_sub_le_two_mul ht.1 ht.2
  have hlog_sq : (log (1 - t)) ^ 2 ≤ 4 * t ^ 2 := by
    have hsq : |log (1 - t)| ^ 2 ≤ (2 * t) ^ 2 := by gcongr
    rw [sq_abs] at hsq
    linarith
  have h1t0 : 0 ≤ 1 - t := by linarith [ht.2]
  have h1t1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hrpow : t ^ (q - 1) * t ^ 2 = t ^ (q + 1) := by
    rw [← rpow_natCast t 2, ← rpow_add ht.1]
    congr 1
    ring
  have ht_nn : 0 ≤ t ^ (q - 1) := rpow_nonneg ht.1.le _
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg ht_nn, abs_of_nonneg h1t0, abs_of_nonneg (sq_nonneg _)]
  calc
    t ^ (q - 1) * ((1 - t) * (log (1 - t)) ^ 2)
      ≤ t ^ (q - 1) * (1 * (4 * t ^ 2)) := by gcongr
    _ = 4 * (t ^ (q - 1) * t ^ 2) := by ring
    _ = 4 * t ^ (q + 1) := by rw [hrpow]

/-- **Shifted second Beta-logarithm integral** (`p > 0`, `p ≠ 1`):
`∫ t in (0, 1), t ^ (p - 2) * (log (1 - t)) ^ 2 = ((ψ(p) + γ)² + π² / 6 - ψ^{(1)}(p)) / (p - 1)`.
-/
theorem integral_rpow_sub_two_mul_sq_log_one_sub {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) :
    ∫ t in Set.Ioo 0 1, t ^ (p - 2) * (log (1 - t)) ^ 2 =
      ((digamma p + eulerMascheroniConstant) ^ 2 + π ^ 2 / 6 - polygamma 1 p) / (p - 1) := by
  let F : ℝ → ℝ := fun t ↦ t ^ (p - 1) * ((1 - t) * (log (1 - t)) ^ 2)
  let F' : ℝ → ℝ := fun t ↦
    (p - 1) * (t ^ (p - 2) * (log (1 - t)) ^ 2) - p * (t ^ (p - 1) * (log (1 - t)) ^ 2) -
      2 * (t ^ (p - 1) * log (1 - t))
  have hint1 := (integrableOn_rpow_sub_two_mul_sq_log_one_sub hp).const_mul (p - 1)
  have hint2 := (integrableOn_rpow_sub_one_mul_sq_log_one_sub hp).const_mul p
  have hint3 := (integrableOn_rpow_sub_one_mul_log_one_sub hp).const_mul 2
  have hF'_int : IntegrableOn F' (Ioo 0 1) := (hint1.sub hint2).sub hint3
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := by
      simpa only [show p - 1 - 1 = p - 2 by ring] using
        hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.1.ne')
    refine (hpow.mul (hasDerivAt_one_sub_mul_sq_log_one_sub ht)).congr_deriv ?_
    have hrpow : t ^ (p - 1) = t ^ (p - 2) * t := by
      rw [← rpow_add_one ht.1.ne' (p - 2)]
      congr 1
      ring
    dsimp only [F']
    rw [hrpow]
    ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_mul_one_sub_mul_sq_log_one_sub_nhdsGT_zero hp
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (p - 1)) 1 :=
        continuousAt_rpow_const 1 (p - 1) (Or.inl one_ne_zero)
      simpa only [one_rpow] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hpow.mul tendsto_one_sub_mul_sq_log_one_sub_nhdsLT_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hF'_int) hlim0 hlim1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_self] at hftc
  have hsplit : ∫ t in Ioo (0 : ℝ) 1, F' t =
      (p - 1) * (∫ t in Ioo (0 : ℝ) 1, t ^ (p - 2) * (log (1 - t)) ^ 2) -
        p * (∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (log (1 - t)) ^ 2) -
        2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * log (1 - t) := by
    calc
      ∫ t in Ioo (0 : ℝ) 1, F' t
        = ∫ t in Ioo (0 : ℝ) 1,
            (((p - 1) * (t ^ (p - 2) * (log (1 - t)) ^ 2) -
              p * (t ^ (p - 1) * (log (1 - t)) ^ 2)) - 2 * (t ^ (p - 1) * log (1 - t))) := rfl
      _ = (∫ t in Ioo (0 : ℝ) 1,
            (p - 1) * (t ^ (p - 2) * (log (1 - t)) ^ 2) -
              p * (t ^ (p - 1) * (log (1 - t)) ^ 2)) -
            ∫ t in Ioo (0 : ℝ) 1, 2 * (t ^ (p - 1) * log (1 - t)) :=
          integral_sub (hint1.sub hint2) hint3
      _ = ((∫ t in Ioo (0 : ℝ) 1, (p - 1) * (t ^ (p - 2) * (log (1 - t)) ^ 2)) -
            ∫ t in Ioo (0 : ℝ) 1, p * (t ^ (p - 1) * (log (1 - t)) ^ 2)) -
            ∫ t in Ioo (0 : ℝ) 1, 2 * (t ^ (p - 1) * log (1 - t)) := by
          rw [integral_sub hint1 hint2]
      _ = _ := by rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hsplit, integral_rpow_sub_one_mul_sq_log_one_sub hp,
    integral_rpow_sub_one_mul_log_one_sub hp] at hftc
  have hdigp : digamma (p + 1) = digamma p + 1 / p :=
    digamma_apply_add_one fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpolyp : polygamma 1 (p + 1) = polygamma 1 p - 1 / p ^ 2 := by
    have h := polygamma_add_one_of_pos (le_refl 1) hp
    rw [h]
    ring
  rw [hdigp, hpolyp] at hftc
  field_simp [hp.ne'] at hftc
  have hcancel : 6 * p ^ 2 * ((p - 1) * (∫ t in Ioo (0 : ℝ) 1, t ^ (p - 2) * (log (1 - t)) ^ 2) -
      ((digamma p + eulerMascheroniConstant) ^ 2 + π ^ 2 / 6 - polygamma 1 p)) = 0 := by
    linear_combination hftc
  have hlin : (p - 1) * (∫ t in Ioo (0 : ℝ) 1, t ^ (p - 2) * (log (1 - t)) ^ 2) -
      ((digamma p + eulerMascheroniConstant) ^ 2 + π ^ 2 / 6 - polygamma 1 p) = 0 :=
    (mul_eq_zero.mp hcancel).resolve_left (by positivity)
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  field_simp [hp1']
  linarith

/-- **Shifted second Beta-logarithm integral with `(1 - t)` factor** (`p > 0`, `p ≠ 1`, `p ≠ 2`):
evaluates `∫ t in (0, 1), t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2` in terms of `ψ(p)` and
`ψ^{(1)}(p)`. -/
theorem integral_rpow_sub_three_mul_one_sub_mul_sq_log_one_sub
    {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) (hp2 : p ≠ 2) :
    ∫ t in Set.Ioo 0 1, t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2 =
      (π ^ 2 - 6 * polygamma 1 p - 12 * eulerMascheroniConstant - 12 * digamma p +
        6 * eulerMascheroniConstant ^ 2 + 12 * eulerMascheroniConstant * digamma p +
        6 * digamma p ^ 2) / (6 * (p - 1) * (p - 2)) := by
  let F : ℝ → ℝ := fun t ↦ t ^ (p - 2) * ((1 - t) * (log (1 - t)) ^ 2)
  let F' : ℝ → ℝ := fun t ↦
    (p - 2) * (t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2) -
      t ^ (p - 2) * (log (1 - t)) ^ 2 - 2 * (t ^ (p - 2) * log (1 - t))
  have hint1 := (integrableOn_rpow_sub_three_mul_one_sub_mul_sq_log_one_sub hp).const_mul (p - 2)
  have hint2 := integrableOn_rpow_sub_two_mul_sq_log_one_sub hp
  have hint3 := (integrableOn_rpow_sub_two_mul_log_one_sub hp).const_mul 2
  have hF'_int : IntegrableOn F' (Ioo 0 1) := (hint1.sub hint2).sub hint3
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (p - 2)) ((p - 2) * t ^ (p - 3)) t := by
      simpa only [show p - 2 - 1 = p - 3 by ring] using
        hasDerivAt_rpow_const (p := p - 2) (Or.inl ht.1.ne')
    refine (hpow.mul (hasDerivAt_one_sub_mul_sq_log_one_sub ht)).congr_deriv ?_
    dsimp only [F']
    ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlim : Tendsto (fun t : ℝ ↦ 4 * t ^ p) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (hid.rpow_const_nhds_zero hp).const_mul 4
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hlog := abs_log_one_sub_le_two_mul ht.1 ht.2
    have hlog_sq : (log (1 - t)) ^ 2 ≤ 4 * t ^ 2 := by
      have hsq : |log (1 - t)| ^ 2 ≤ (2 * t) ^ 2 := by gcongr
      rw [sq_abs] at hsq
      linarith
    have h1t0 : 0 ≤ 1 - t := by linarith [ht.2]
    have h1t1 : 1 - t ≤ 1 := by linarith [ht.1]
    have hrpow : t ^ (p - 2) * t ^ 2 = t ^ p := by
      rw [← rpow_natCast t 2, ← rpow_add ht.1]
      congr 1
      ring
    have ht_nn : 0 ≤ t ^ (p - 2) := rpow_nonneg ht.1.le _
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg ht_nn, abs_of_nonneg h1t0, abs_of_nonneg (sq_nonneg _)]
    calc
      t ^ (p - 2) * ((1 - t) * (log (1 - t)) ^ 2)
        ≤ t ^ (p - 2) * (1 * (4 * t ^ 2)) := by gcongr
      _ = 4 * (t ^ (p - 2) * t ^ 2) := by ring
      _ = 4 * t ^ p := by rw [hrpow]
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ (p - 2)) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (p - 2)) 1 :=
        continuousAt_rpow_const 1 (p - 2) (Or.inl one_ne_zero)
      simpa only [one_rpow] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hpow.mul tendsto_one_sub_mul_sq_log_one_sub_nhdsLT_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hF'_int) hlim0 hlim1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_self] at hftc
  have hsplit : ∫ t in Ioo (0 : ℝ) 1, F' t =
      (p - 2) * (∫ t in Ioo (0 : ℝ) 1, t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2) -
        (∫ t in Ioo (0 : ℝ) 1, t ^ (p - 2) * (log (1 - t)) ^ 2) -
        2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 2) * log (1 - t) := by
    calc
      ∫ t in Ioo (0 : ℝ) 1, F' t
        = ∫ t in Ioo (0 : ℝ) 1,
            (((p - 2) * (t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2) -
              t ^ (p - 2) * (log (1 - t)) ^ 2) - 2 * (t ^ (p - 2) * log (1 - t))) := rfl
      _ = (∫ t in Ioo (0 : ℝ) 1,
            (p - 2) * (t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2) -
              t ^ (p - 2) * (log (1 - t)) ^ 2) -
            ∫ t in Ioo (0 : ℝ) 1, 2 * (t ^ (p - 2) * log (1 - t)) :=
          integral_sub (hint1.sub hint2) hint3
      _ = ((∫ t in Ioo (0 : ℝ) 1, (p - 2) * (t ^ (p - 3) * (1 - t) * (log (1 - t)) ^ 2)) -
            ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 2) * (log (1 - t)) ^ 2) -
            ∫ t in Ioo (0 : ℝ) 1, 2 * (t ^ (p - 2) * log (1 - t)) := by
          rw [integral_sub hint1 hint2]
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  rw [hsplit, integral_rpow_sub_two_mul_sq_log_one_sub hp hp1,
    integral_rpow_sub_two_mul_log_one_sub hp hp1] at hftc
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hp2' : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
  field_simp [hp1', hp2'] at hftc ⊢
  linarith

/-! ### Concrete specializations at `p = 1` -/

/-- Exact value `∫ t in (0, 1), log (1 - t) = -1`. -/
theorem integral_log_one_sub_Ioo_zero_one :
    ∫ t in Set.Ioo (0 : ℝ) 1, log (1 - t) = -1 := by
  have h := integral_rpow_sub_one_mul_log_one_sub zero_lt_one
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1, log (1 - t) =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((1 : ℝ) - 1) * log (1 - t) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp
  have hdig2 : digamma (1 + 1) = 1 - eulerMascheroniConstant := by
    have h1 := digamma_apply_add_one (x := 1) fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [digamma_one] at h1
    rw [h1]
    ring
  rw [hcongr, h, hdig2]
  ring

/-- Exact value `∫ t in (0, 1), (log (1 - t)) ^ 2 = 2`. -/
theorem integral_sq_log_one_sub_Ioo_zero_one :
    ∫ t in Set.Ioo (0 : ℝ) 1, (log (1 - t)) ^ 2 = 2 := by
  have h := integral_rpow_sub_one_mul_sq_log_one_sub zero_lt_one
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1, (log (1 - t)) ^ 2 =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((1 : ℝ) - 1) * (log (1 - t)) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp
  have hdig2 : digamma (1 + 1) = 1 - eulerMascheroniConstant := by
    have h1 := digamma_apply_add_one (x := 1) fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [digamma_one] at h1
    rw [h1]
    ring
  have hpoly2 : polygamma 1 (1 + 1) = π ^ 2 / 6 - 1 := by
    have h1 := polygamma_add_one_of_pos (le_refl 1) zero_lt_one
    rw [polygamma_one_one] at h1
    rw [h1]
    ring
  rw [hcongr, h, hdig2, hpoly2]
  ring

end Real
