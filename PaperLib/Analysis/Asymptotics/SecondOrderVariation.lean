module

public import PaperLib.Analysis.Asymptotics.RegularVariation

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Second-Order Regular Variation

This module develops de Haan–Stadtmüller second-order regular variation at $+\infty$ for real-valued
functions, including the reduction to first-order regular variation when the second-order index is
negative, eventual constant sign and regular variation of the auxiliary function, the asymptotic
power-law equivalence $f(t) \sim c t^\gamma$ (Hua–Joe Lemma 3) with exact normalized remainder
$(f(t)/(c t^\gamma) - 1)/A(t) \to 1/\tau$, de Haan–Ferreira uniform bounds, and a
continuous-quantile sandwich transfer for generalized inverses.

## Main declarations

- `Asymptotics.HasSecondOrderRegularVariation`: second-order regular variation of
  $f : \mathbb{R} \to \mathbb{R}$ with first-order index $\gamma \in \mathbb{R}$, second-order
  index $\tau \ne 0$, and auxiliary function $A : \mathbb{R} \to \mathbb{R}$.
- `Asymptotics.hasSecondOrderRegularVariation_iff`,
  `Asymptotics.hasSecondOrderRegularVariation_def`: definitional and equivalence characterizations.
- `Asymptotics.HasSecondOrderRegularVariation.eventually_pos`,
  `Asymptotics.HasSecondOrderRegularVariation.eventually_ne_zero`,
  `Asymptotics.HasSecondOrderRegularVariation.tendsto_sub_div`,
  `Asymptotics.HasSecondOrderRegularVariation.of_isEquivalent_aux`: projections and closure.
- `Asymptotics.HasSecondOrderRegularVariation.tendsto_aux_nhds_zero`,
  `Asymptotics.HasSecondOrderRegularVariation.isRegularlyVarying`,
  `Asymptotics.HasSecondOrderRegularVariation.tendsto_aux_div`,
  `Asymptotics.HasSecondOrderRegularVariation.eventually_const_sign_aux`: first-order reduction
  and auxiliary-function regularity for $\tau < 0$.
- `Asymptotics.HasSecondOrderRegularVariation.exists_tendsto_div_rpow`: existence of a positive
  scale $c > 0$ such that $f(t) / t^\gamma \to c$ as $t \to +\infty$ for measurable $f$ and $A$
  with $\tau < 0$.
- `Asymptotics.HasSecondOrderRegularVariation.tendsto_div_rpow_sub_one_div_aux`,
  `Asymptotics.HasSecondOrderRegularVariation.exists_tendsto_div_rpow_sub_one_div_aux`,
  `Asymptotics.hasSecondOrderRegularVariation_of_tendsto_div_rpow_sub_one_div_aux`: exact power-law
  rate equivalence for negative second-order index and regular auxiliary functions.
- `Asymptotics.IsRegularlyVarying.eventually_abs_div_sub_rpow_le`,
  `Asymptotics.HasSecondOrderRegularVariation.eventually_uniform_bound`,
  `Asymptotics.HasSecondOrderRegularVariation.inv_of_sandwich`: de Haan–Ferreira uniform bound
  and generalized-inverse sandwich transfer.

## References

* Souad Benchaira, Djamel Meraghni, Abdelhakim Necir, *Tail product-limit process for truncated
  data with application to extreme value index estimation*, arXiv:1507.01548 (2015) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-- A function $f : \mathbb{R} \to \mathbb{R}$ has second-order regular variation at $+\infty$ with
first-order index $\gamma \in \mathbb{R}$, second-order index $\tau \ne 0$, and auxiliary function
$A : \mathbb{R} \to \mathbb{R}$ if $f(t) > 0$ and $A(t) \ne 0$ eventually as $t \to +\infty$,
$|A|$ is regularly varying of index $\tau$, and
$\lim_{t \to +\infty} (f(x t) / f(t) - x^\gamma) / A(t) = x^\gamma (x^\tau - 1) / \tau$ for all
$x > 0$. -/
def HasSecondOrderRegularVariation (f : ℝ → ℝ) (γ τ : ℝ) (A : ℝ → ℝ) : Prop :=
  τ ≠ 0 ∧ (∀ᶠ t in atTop, 0 < f t) ∧ (∀ᶠ t in atTop, A t ≠ 0) ∧
    IsRegularlyVarying (fun t ↦ |A t|) τ ∧
    ∀ x > 0, Tendsto (fun t ↦ (f (x * t) / f t - x ^ γ) / A t) atTop
      (𝓝 (x ^ γ * ((x ^ τ - 1) / τ)))

/-- Characterization of `HasSecondOrderRegularVariation`. -/
@[simp, grind =]
lemma hasSecondOrderRegularVariation_iff {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ} :
    HasSecondOrderRegularVariation f γ τ A ↔
      τ ≠ 0 ∧ (∀ᶠ t in atTop, 0 < f t) ∧ (∀ᶠ t in atTop, A t ≠ 0) ∧
      IsRegularlyVarying (fun t ↦ |A t|) τ ∧
      ∀ x > 0, Tendsto (fun t ↦ (f (x * t) / f t - x ^ γ) / A t) atTop
        (𝓝 (x ^ γ * ((x ^ τ - 1) / τ))) := by
  exact Iff.rfl

/-- Definitional unfolding of `HasSecondOrderRegularVariation`. -/
lemma hasSecondOrderRegularVariation_def (f : ℝ → ℝ) (γ τ : ℝ) (A : ℝ → ℝ) :
    HasSecondOrderRegularVariation f γ τ A =
      (τ ≠ 0 ∧ (∀ᶠ t in atTop, 0 < f t) ∧ (∀ᶠ t in atTop, A t ≠ 0) ∧
      IsRegularlyVarying (fun t ↦ |A t|) τ ∧
      ∀ x > 0, Tendsto (fun t ↦ (f (x * t) / f t - x ^ γ) / A t) atTop
        (𝓝 (x ^ γ * ((x ^ τ - 1) / τ)))) := by
  rfl

/-- Eventual strict positivity of $f$ from second-order regular variation. -/
lemma HasSecondOrderRegularVariation.eventually_pos {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) : ∀ᶠ t in atTop, 0 < f t := by
  exact h.2.1

/-- Eventual non-vanishing of the auxiliary function $A$. -/
lemma HasSecondOrderRegularVariation.eventually_ne_zero {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) : ∀ᶠ t in atTop, A t ≠ 0 := by
  exact h.2.2.1

/-- Second-order normalized ratio limit for a positive scale factor $x > 0$. -/
lemma HasSecondOrderRegularVariation.tendsto_sub_div {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ (f (x * t) / f t - x ^ γ) / A t) atTop
      (𝓝 (x ^ γ * ((x ^ τ - 1) / τ))) := by
  exact h.2.2.2.2 x hx

/-- Second-order regular variation is preserved under asymptotic equivalence of the auxiliary
function at $+\infty$. -/
theorem HasSecondOrderRegularVariation.of_isEquivalent_aux {f : ℝ → ℝ} {γ τ : ℝ} {A A' : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) (heq : A' ~[atTop] A) :
    HasSecondOrderRegularVariation f γ τ A' := by
  have hdiv : Tendsto (fun t ↦ A' t / A t) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one h.eventually_ne_zero).mp heq
  have hA'_ne : ∀ᶠ t in atTop, A' t ≠ 0 := by
    filter_upwards [h.eventually_ne_zero, hdiv.eventually (lt_mem_nhds zero_lt_one)] with t hAt hd
    intro h0
    rw [h0, zero_div] at hd
    exact (lt_irrefl (0 : ℝ)) hd
  have habs_eq : (fun t ↦ |A' t|) ~[atTop] (fun t ↦ |A t|) := by
    rw [isEquivalent_iff_tendsto_one (h.eventually_ne_zero.mono fun _ ht ↦ abs_ne_zero.mpr ht)]
    change Tendsto (fun t ↦ |A' t| / |A t|) atTop (𝓝 1)
    simpa only [abs_div, abs_one] using hdiv.abs
  have hA'_rv : IsRegularlyVarying (fun t ↦ |A' t|) τ := h.2.2.2.1.of_isEquivalent habs_eq
  refine ⟨h.1, h.eventually_pos, hA'_ne, hA'_rv, fun x hx ↦ ?_⟩
  have hinv : Tendsto (fun t ↦ A t / A' t) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hdiv.inv₀ one_ne_zero
  have hmul : Tendsto (fun t ↦ ((f (x * t) / f t - x ^ γ) / A t) * (A t / A' t)) atTop
      (𝓝 (x ^ γ * ((x ^ τ - 1) / τ) * 1)) :=
    (h.tendsto_sub_div hx).mul hinv
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [h.eventually_ne_zero] with t ht
  field_simp [ht]

/-- For Borel measurable $A$, negative-index second-order regular variation implies that the
auxiliary function $A(t) \to 0$ as $t \to +\infty$. -/
theorem HasSecondOrderRegularVariation.tendsto_aux_nhds_zero {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) (hτ : τ < 0) (hA_meas : Measurable A) :
    Tendsto A atTop (𝓝 0) := by
  have hL : IsSlowlyVarying (fun t ↦ t ^ (-τ) * |A t|) :=
    isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h.2.2.2.1
  have hL_meas : Measurable (fun t : ℝ ↦ t ^ (-τ) * |A t|) :=
    ((measurable_id : Measurable (fun t : ℝ ↦ t)).pow_const (-τ)).mul
      (continuous_abs.measurable.comp hA_meas)
  have h_abs : Tendsto (fun t : ℝ ↦ |A t|) atTop (𝓝 0) := by
    refine (hL.tendsto_rpow_neg_mul_nhds_zero hL_meas (neg_pos.mpr hτ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change t ^ (-(-τ)) * (t ^ (-τ) * |A t|) = |A t|
    rw [neg_neg, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h_abs

/-- If $f$ has second-order regular variation with first-order index $\gamma$, negative second-order
index $\tau < 0$, and Borel measurable auxiliary function $A$, then $f$ is first-order regularly
varying of index $\gamma$. -/
theorem HasSecondOrderRegularVariation.isRegularlyVarying {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) (hτ : τ < 0) (hA_meas : Measurable A) :
    IsRegularlyVarying f γ := by
  refine ⟨h.eventually_pos, fun x hx ↦ ?_⟩
  have hA0 : Tendsto A atTop (𝓝 0) := h.tendsto_aux_nhds_zero hτ hA_meas
  have hmul : Tendsto (fun t ↦ ((f (x * t) / f t - x ^ γ) / A t) * A t) atTop
      (𝓝 ((x ^ γ * ((x ^ τ - 1) / τ)) * 0)) :=
    (h.tendsto_sub_div hx).mul hA0
  rw [mul_zero] at hmul
  have hsub : Tendsto (fun t ↦ f (x * t) / f t - x ^ γ) atTop (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [h.eventually_ne_zero] with t ht
    exact div_mul_cancel₀ _ ht
  simpa only [sub_add_cancel, zero_add] using hsub.add_const (x ^ γ)

/-- For Borel measurable $A$ and $\tau < 0$, the signed auxiliary function itself satisfies
$A(x t) / A(t) \to x^\tau$ as $t \to +\infty$ for every $x > 0$. -/
theorem HasSecondOrderRegularVariation.tendsto_aux_div {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) (hτ : τ < 0) (hA_meas : Measurable A)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ A (x * t) / A t) atTop (𝓝 (x ^ τ)) := by
  have hf_rv := h.isRegularlyVarying hτ hA_meas
  have h2x_pos : 0 < 2 * x := mul_pos two_pos hx
  have h_xt : Tendsto (fun t ↦ x * t) atTop atTop := tendsto_id.const_mul_atTop hx
  have h_lhs := h.tendsto_sub_div h2x_pos
  have h_2_xt := (h.tendsto_sub_div two_pos).comp h_xt
  have h_f_xt := hf_rv.tendsto_div hx
  have h_rhs_x := (h.tendsto_sub_div hx).const_mul ((2 : ℝ) ^ γ)
  have h_num : Tendsto (fun t ↦
      (f ((2 * x) * t) / f t - (2 * x) ^ γ) / A t -
        (2 : ℝ) ^ γ * ((f (x * t) / f t - x ^ γ) / A t))
      atTop (𝓝 ((2 * x) ^ γ * (((2 * x) ^ τ - 1) / τ) -
        (2 : ℝ) ^ γ * (x ^ γ * ((x ^ τ - 1) / τ)))) := h_lhs.sub h_rhs_x
  have h_den : Tendsto (fun t ↦
      ((f (2 * (x * t)) / f (x * t) - (2 : ℝ) ^ γ) / A (x * t)) * (f (x * t) / f t))
      atTop (𝓝 (((2 : ℝ) ^ γ * (((2 : ℝ) ^ τ - 1) / τ)) * x ^ γ)) :=
    h_2_xt.mul h_f_xt
  have h2τ_lt : (2 : ℝ) ^ τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hτ
  have h_den_ne : ((2 : ℝ) ^ γ * (((2 : ℝ) ^ τ - 1) / τ)) * x ^ γ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos two_pos γ).ne' ?_)
      (Real.rpow_pos_of_pos hx γ).ne'
    exact div_ne_zero (sub_ne_zero.mpr h2τ_lt.ne) hτ.ne
  have h_lim_eq : ((2 * x) ^ γ * (((2 * x) ^ τ - 1) / τ) -
      (2 : ℝ) ^ γ * (x ^ γ * ((x ^ τ - 1) / τ))) /
      (((2 : ℝ) ^ γ * (((2 : ℝ) ^ τ - 1) / τ)) * x ^ γ) = x ^ τ := by
    rw [Real.mul_rpow two_pos.le hx.le, Real.mul_rpow two_pos.le hx.le]
    have h2γ_ne : (2 : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos two_pos γ).ne'
    have hxγ_ne : x ^ γ ≠ 0 := (Real.rpow_pos_of_pos hx γ).ne'
    have h2τ_ne : (2 : ℝ) ^ τ - 1 ≠ 0 := sub_ne_zero.mpr h2τ_lt.ne
    field_simp [h2γ_ne, hxγ_ne, h2τ_ne, hτ.ne]
    ring
  have h_div := h_num.div h_den h_den_ne
  rw [h_lim_eq] at h_div
  refine h_div.congr' ?_
  filter_upwards [h.eventually_pos, h_xt.eventually h.eventually_pos,
    h.eventually_ne_zero, h_xt.eventually h.eventually_ne_zero,
    h_den.eventually_ne h_den_ne] with t hft hfxt hAt hAxt hden_ne
  have h2xγ : (2 * x) ^ γ = (2 : ℝ) ^ γ * x ^ γ := Real.mul_rpow two_pos.le hx.le
  have hsub_ne : f (2 * (x * t)) - (2 : ℝ) ^ γ * f (x * t) ≠ 0 := by
    intro h0
    apply hden_ne
    have hdiv0 : f (2 * (x * t)) / f (x * t) - (2 : ℝ) ^ γ = 0 := by
      rw [sub_eq_zero, div_eq_iff hfxt.ne']
      exact sub_eq_zero.mp h0
    rw [hdiv0, zero_div, zero_mul]
  dsimp only [Pi.div_def]
  rw [h2xγ]
  field_simp [hft.ne', hfxt.ne', hAt, hAxt]
  rw [← mul_assoc] at hsub_ne
  rw [div_eq_one_iff_eq hsub_ne]
  ring

/-- For Borel measurable $A$ and $\tau < 0$, second-order regular variation forces $A$ to have
eventually constant strict sign as $t \to +\infty$. -/
theorem HasSecondOrderRegularVariation.eventually_const_sign_aux
    {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) (hτ : τ < 0) (hA_meas : Measurable A) :
    (∀ᶠ t in atTop, 0 < A t) ∨ (∀ᶠ t in atTop, A t < 0) := by
  let g : ℝ → ℝ := fun u ↦ if 0 < A (Real.exp u) then 1 else -1
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const (hA_meas.comp Real.continuous_exp.measurable))
      measurable_const measurable_const
  have hg_val : ∀ u, g u = 1 ∨ g u = -1 := fun u ↦ by
    dsimp only [g]; split_ifs <;> simp
  have hg_shift : ∀ s : ℝ, ∀ᶠ u in atTop, g (u + s) = g u := fun s ↦ by
    have hdiv := h.tendsto_aux_div hτ hA_meas (Real.exp_pos s)
    have hpos_div : ∀ᶠ t in atTop, 0 < A (Real.exp s * t) / A t :=
      hdiv.eventually (lt_mem_nhds (Real.rpow_pos_of_pos (Real.exp_pos s) τ))
    filter_upwards [Real.tendsto_exp_atTop.eventually hpos_div] with u hu
    rw [← Real.exp_add, add_comm s u] at hu
    have hiff : 0 < A (Real.exp (u + s)) ↔ 0 < A (Real.exp u) := by
      rcases div_pos_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · exact ⟨fun hpos ↦ absurd hpos h1.not_gt, fun hpos ↦ absurd hpos h2.not_gt⟩
    dsimp only [g]
    simp only [hiff]
  have hI_lim : Tendsto (fun u : ℝ ↦ ∫ s in (0 : ℝ)..1, |g (u + s) - g u|) atTop (𝓝 0) := by
    rw [tendsto_iff_seq_tendsto]
    intro u hu
    dsimp only [Function.comp_def]
    have h_eq : (fun n : ℕ ↦ ∫ s in (0 : ℝ)..1, |g (u n + s) - g (u n)|) =
        fun n : ℕ ↦ ∫ s in Ioc (0 : ℝ) 1, |g (u n + s) - g (u n)| := by
      funext n; exact intervalIntegral.integral_of_le zero_le_one
    have h_res : Tendsto (fun n : ℕ ↦ ∫ s in Ioc (0 : ℝ) 1, |g (u n + s) - g (u n)|) atTop
        (𝓝 (∫ _ in Ioc (0 : ℝ) 1, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
        (fun n ↦ (continuous_abs.measurable.comp
          ((hg_meas.comp (measurable_const.add measurable_id)).sub measurable_const)
          ).aestronglyMeasurable)
        (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne))
        (fun n ↦ Eventually.of_forall fun s ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_abs]
        rcases hg_val (u n + s) with h1 | h1 <;> rcases hg_val (u n) with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      · refine Eventually.of_forall fun s ↦ ?_
        have hev : ∀ᶠ n : ℕ in atTop, |g (u n + s) - g (u n)| = 0 :=
          (hu.eventually (hg_shift s)).mono fun n hn ↦ by rw [hn, sub_self, abs_zero]
        exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)
    rw [h_eq]
    simpa only [integral_zero] using h_res
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp
    (hI_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have h_step : ∀ u₁ u₂ : ℝ, U₀ ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ u₁ + 1 / 2 → g u₁ = g u₂ := by
    intro u₁ u₂ hu₁ h12 h21
    have h_int1 : ∫ x in u₁..(u₁ + 1), |g x - g u₁| < 1 / 2 := by
      have h1 := hU₀ u₁ hu₁
      rwa [intervalIntegral.integral_comp_add_left (fun x ↦ |g x - g u₁|) u₁,
        add_zero] at h1
    have h_int2 : ∫ x in u₂..(u₂ + 1), |g x - g u₂| < 1 / 2 := by
      have h2 := hU₀ u₂ (hu₁.trans h12)
      rwa [intervalIntegral.integral_comp_add_left (fun x ↦ |g x - g u₂|) u₂,
        add_zero] at h2
    have hint_g : ∀ u a b : ℝ, IntervalIntegrable (fun x ↦ |g x - g u|) volume a b := by
      intro u a b
      refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (2 : ℝ)))
        ((continuous_abs.measurable.comp (hg_meas.sub measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg zero_le_two]
      rcases hg_val x with hx | hx <;> rcases hg_val u with hu | hu <;> rw [hx, hu] <;> norm_num
    have h_mono1 : ∫ x in u₂..(u₁ + 1), |g x - g u₁| ≤ ∫ x in u₁..(u₁ + 1), |g x - g u₁| :=
      intervalIntegral.integral_mono_interval h12 (by linarith) le_rfl
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (hint_g u₁ u₁ (u₁ + 1))
    have h_mono2 : ∫ x in u₂..(u₁ + 1), |g x - g u₂| ≤ ∫ x in u₂..(u₂ + 1), |g x - g u₂| :=
      intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (hint_g u₂ u₂ (u₂ + 1))
    have h_sub : ∫ x in u₂..(u₁ + 1), |g u₁ - g u₂| ≤
        (∫ x in u₂..(u₁ + 1), |g x - g u₁|) + (∫ x in u₂..(u₁ + 1), |g x - g u₂|) := by
      rw [← intervalIntegral.integral_add (hint_g u₁ u₂ (u₁ + 1)) (hint_g u₂ u₂ (u₁ + 1))]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((hint_g u₁ u₂ (u₁ + 1)).add (hint_g u₂ u₂ (u₁ + 1))) fun x _ ↦ ?_
      rw [abs_sub_comm (g x) (g u₁)]
      exact abs_sub_le (g u₁) (g x) (g u₂)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_sub
    have h_lt1 : (u₁ + 1 - u₂) * |g u₁ - g u₂| < 1 := by linarith
    have h_len : (1 / 2 : ℝ) ≤ u₁ + 1 - u₂ := by linarith
    have h_abs_lt : |g u₁ - g u₂| < 2 := by
      have h_half_le : (1 / 2 : ℝ) * |g u₁ - g u₂| ≤ (u₁ + 1 - u₂) * |g u₁ - g u₂| :=
        mul_le_mul_of_nonneg_right h_len (abs_nonneg _)
      linarith
    rcases hg_val u₁ with h1 | h1 <;> rcases hg_val u₂ with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2] at h_abs_lt; exfalso; norm_num at h_abs_lt
    · rw [h1, h2] at h_abs_lt; exfalso; norm_num at h_abs_lt
    · rw [h1, h2]
  have h_const : ∀ u : ℝ, U₀ ≤ u → g u = g U₀ := fun u hu ↦ by
    let k : ℕ := ⌊2 * (u - U₀)⌋₊
    have h_nat : ∀ n : ℕ, g (U₀ + (n : ℝ) * (1 / 2)) = g U₀ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have h_prev_ge : U₀ ≤ U₀ + (n : ℝ) * (1 / 2) :=
          le_add_of_nonneg_right (by positivity)
        have h_step_eq := h_step (U₀ + (n : ℝ) * (1 / 2)) (U₀ + ((n + 1 : ℕ) : ℝ) * (1 / 2))
          h_prev_ge (by push_cast; linarith) (by push_cast; linarith)
        rw [← ih, h_step_eq]
    have hk_le : (k : ℝ) * (1 / 2) ≤ u - U₀ := by
      have hk : (k : ℝ) ≤ 2 * (u - U₀) := Nat.floor_le (by linarith)
      linarith
    have hk_lt : u - (U₀ + (k : ℝ) * (1 / 2)) ≤ 1 / 2 := by
      have hk1 : 2 * (u - U₀) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have h_last := h_step (U₀ + (k : ℝ) * (1 / 2)) u (by linarith) (by linarith) (by linarith)
    rw [← h_nat k, h_last]
  rcases hg_val U₀ with hpos | hneg
  · left
    filter_upwards [eventually_ge_atTop (Real.exp U₀)] with t ht
    have hlog : U₀ ≤ Real.log t := by
      rw [← Real.log_exp U₀]
      exact Real.log_le_log (Real.exp_pos U₀) ht
    have hgu := (h_const (Real.log t) hlog).trans hpos
    dsimp only [g] at hgu
    rw [Real.exp_log ((Real.exp_pos U₀).trans_le ht)] at hgu
    by_contra hnot
    simp [hnot] at hgu
    norm_num at hgu
  · right
    filter_upwards [eventually_ge_atTop (Real.exp U₀), h.eventually_ne_zero] with t ht hne
    have hlog : U₀ ≤ Real.log t := by
      rw [← Real.log_exp U₀]
      exact Real.log_le_log (Real.exp_pos U₀) ht
    have hgu := (h_const (Real.log t) hlog).trans hneg
    dsimp only [g] at hgu
    rw [Real.exp_log ((Real.exp_pos U₀).trans_le ht)] at hgu
    by_cases hpos : 0 < A t
    · simp [hpos] at hgu
      norm_num at hgu
    · exact lt_of_le_of_ne (not_lt.mp hpos) hne

private lemma abs_log_one_add_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu_ge : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu_le : u ≤ 1 / 2 := (abs_le.mp hu).2
  have hpos : 0 < 1 + u := by linarith
  rw [abs_le]
  constructor
  · have h1 : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : -2 * |u| ≤ 1 - (1 + u)⁻¹ := by
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]
        have : (1 + u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
      · rw [abs_of_nonpos hu0]
        have hinv : (1 + u)⁻¹ ≤ 1 + 2 * (-u) := by
          rw [inv_le_iff_one_le_mul₀ hpos]
          nlinarith
        linarith
    linarith
  · have h1 : Real.log (1 + u) ≤ u := Real.log_le_sub_one_of_pos hpos |>.trans_eq (by ring)
    have h2 : u ≤ |u| := le_abs_self u
    have h3 : 0 ≤ |u| := abs_nonneg u
    linarith

private lemma dyadic_exponent_mem_Icc {T₀ t : ℝ} (hT₀ : 0 < T₀) (ht : T₀ ≤ t) :
    let k : ℕ := ⌊Real.log (t / T₀) / Real.log 2⌋₊
    t / ((2 : ℝ) ^ k * T₀) ∈ Icc (1 : ℝ) 2 := by
  intro k
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hratio_ge : 1 ≤ t / T₀ := (one_le_div hT₀).mpr ht
  have hlog_nn : 0 ≤ Real.log (t / T₀) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio_ge) hlog2.le
  have hk_le : (k : ℝ) ≤ Real.log (t / T₀) / Real.log 2 := Nat.floor_le hlog_nn
  have hlt_succ : Real.log (t / T₀) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2k_pos : 0 < (2 : ℝ) ^ k * T₀ := mul_pos (pow_pos two_pos k) hT₀
  constructor
  · rw [one_le_div h2k_pos]
    have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (t / T₀) := (le_div_iff₀ hlog2).mp hk_le
    have h2 : (2 : ℝ) ^ k ≤ t / T₀ := by
      rw [← Real.exp_log (pow_pos two_pos k), ← Real.exp_log (zero_lt_one.trans_le hratio_ge)]
      exact Real.exp_le_exp.mpr (by simpa [Real.log_pow] using h1)
    exact (le_div_iff₀ hT₀).mp h2
  · rw [div_le_iff₀ h2k_pos]
    have h1 : Real.log (t / T₀) < ((k : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt_succ
    have h2 : t / T₀ ≤ 2 * (2 : ℝ) ^ k := by
      rw [← Real.exp_log (zero_lt_one.trans_le hratio_ge),
        ← Real.exp_log (mul_pos two_pos (pow_pos two_pos k))]
      refine Real.exp_le_exp.mpr (le_of_lt ?_)
      have hlog_eq : Real.log (2 * (2 : ℝ) ^ k) = ((k : ℝ) + 1) * Real.log 2 := by
        rw [Real.log_mul two_ne_zero (pow_ne_zero k two_ne_zero), Real.log_pow]
        ring
      rwa [hlog_eq]
    calc t ≤ 2 * (2 : ℝ) ^ k * T₀ := (div_le_iff₀ hT₀).mp h2
      _ = 2 * ((2 : ℝ) ^ k * T₀) := by ring

/-- Hua–Joe Lemma 3: if $f : \mathbb{R} \to \mathbb{R}$ is Borel measurable and satisfies
second-order regular variation at $+\infty$ with first-order index $\gamma \in \mathbb{R}$,
negative second-order index $\tau < 0$, and Borel measurable auxiliary function $A$, then there
exists $c > 0$ such that $f(t) / t^\gamma \to c$ as $t \to +\infty$. -/
theorem HasSecondOrderRegularVariation.exists_tendsto_div_rpow {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) (hτ : τ < 0)
    (hf_meas : Measurable f) (hA_meas : Measurable A) :
    ∃ c > 0, Tendsto (fun t : ℝ ↦ f t / t ^ γ) atTop (𝓝 c) := by
  have hf_rv : IsRegularlyVarying f γ := h.isRegularlyVarying hτ hA_meas
  let L : ℝ → ℝ := fun t ↦ t ^ (-γ) * f t
  have hL_sv : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf_rv
  have hL_meas : Measurable L :=
    ((measurable_id : Measurable (fun t : ℝ ↦ t)).pow_const (-γ)).mul hf_meas
  have h2_lim : Tendsto (fun t ↦ (L (2 * t) / L t - 1) / A t) atTop
      (𝓝 ((2 ^ τ - 1) / τ)) := by
    have hmul := (h.tendsto_sub_div two_pos).const_mul ((2 : ℝ) ^ (-γ))
    have hlim_eq : (2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ γ * (((2 : ℝ) ^ τ - 1) / τ)) =
        ((2 : ℝ) ^ τ - 1) / τ := by
      rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually_pos, h.eventually_ne_zero]
      with t ht _ _
    dsimp only [L]
    have hpow : (2 * t) ^ (-γ) / t ^ (-γ) = (2 : ℝ) ^ (-γ) := by
      rw [Real.mul_rpow two_pos.le ht.le]
      field_simp [(Real.rpow_pos_of_pos ht (-γ)).ne']
    have h2γ : (2 : ℝ) ^ (-γ) * (2 : ℝ) ^ γ = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    have hident : (2 * t) ^ (-γ) * f (2 * t) / (t ^ (-γ) * f t) - 1 =
        (2 : ℝ) ^ (-γ) * (f (2 * t) / f t - (2 : ℝ) ^ γ) := by
      calc (2 * t) ^ (-γ) * f (2 * t) / (t ^ (-γ) * f t) - 1
          = ((2 * t) ^ (-γ) / t ^ (-γ)) * (f (2 * t) / f t) - 1 := by ring
        _ = (2 : ℝ) ^ (-γ) * (f (2 * t) / f t) - (2 : ℝ) ^ (-γ) * (2 : ℝ) ^ γ := by
            rw [hpow, h2γ]
        _ = (2 : ℝ) ^ (-γ) * (f (2 * t) / f t - (2 : ℝ) ^ γ) := by ring
    rw [hident, mul_div_assoc]
  set C₀ : ℝ := |(2 ^ τ - 1) / τ| + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hL_ratio_bound : ∀ᶠ t in atTop, |L (2 * t) / L t - 1| ≤ C₀ * |A t| := by
    have hev : ∀ᶠ t in atTop, |(L (2 * t) / L t - 1) / A t| ≤ C₀ := by
      have hnorm : Tendsto (fun t ↦ |(L (2 * t) / L t - 1) / A t|) atTop
          (𝓝 |(2 ^ τ - 1) / τ|) := h2_lim.norm
      exact ((tendsto_order.mp hnorm).2 C₀ (lt_add_of_pos_right _ zero_lt_one)).mono
        fun _ ↦ le_of_lt
    filter_upwards [hev, h.eventually_ne_zero] with t ht hAt
    rw [abs_div] at ht
    exact (div_le_iff₀ (abs_pos.mpr hAt)).mp ht
  have hA0 : Tendsto A atTop (𝓝 0) := h.tendsto_aux_nhds_zero hτ hA_meas
  obtain ⟨K, hK_pos, T_A, hT_A_pos, hA_pos, hA_pot⟩ :=
    h.2.2.2.1.hasPotterBound (continuous_abs.measurable.comp hA_meas) (-τ / 2)
      (half_pos (neg_pos.mpr hτ))
  have h_half_ev : ∀ᶠ t in atTop, C₀ * |A t| ≤ 1 / 2 := by
    have hmul0 : Tendsto (fun t ↦ C₀ * |A t|) atTop (𝓝 (C₀ * 0)) := by
      simpa only [Real.norm_eq_abs, norm_zero] using hA0.norm.const_mul C₀
    rw [mul_zero] at hmul0
    exact ((tendsto_order.mp hmul0).2 (1 / 2) (by norm_num)).mono fun _ ↦ le_of_lt
  have hev_all : ∀ᶠ t in atTop,
      0 < L t ∧ |L (2 * t) / L t - 1| ≤ C₀ * |A t| ∧ C₀ * |A t| ≤ 1 / 2 ∧ T_A ≤ t :=
    hL_sv.eventually_pos.and (hL_ratio_bound.and (h_half_ev.and (eventually_ge_atTop T_A)))
  rw [eventually_atTop] at hev_all
  obtain ⟨T₁, hT₁⟩ := hev_all
  set T₀ : ℝ := max T₁ (max T_A 1)
  have hT₀_ge_T₁ : T₁ ≤ T₀ := le_max_left _ _
  have hT₀_ge_TA : T_A ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₀_ge_one : 1 ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge_one
  let r : ℝ := (2 : ℝ) ^ (τ / 2)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg two_pos.le _
  have hr_lt_one : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos hτ two_pos)
  let M : ℝ := 2 * C₀ * K * |A T₀|
  have hM_nonneg : 0 ≤ M := by positivity
  have h_step_bound : ∀ k : ℕ,
      |Real.log (L ((2 : ℝ) ^ (k + 1) * T₀)) - Real.log (L ((2 : ℝ) ^ k * T₀))| ≤ M * r ^ k := by
    intro k
    have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have htk_ge_T₀ : T₀ ≤ (2 : ℝ) ^ k * T₀ := le_mul_of_one_le_left hT₀_pos.le h1_le_2k
    have htk_ge_T₁ : T₁ ≤ (2 : ℝ) ^ k * T₀ := hT₀_ge_T₁.trans htk_ge_T₀
    have htk_ge_TA : T_A ≤ (2 : ℝ) ^ k * T₀ := hT₀_ge_TA.trans htk_ge_T₀
    obtain ⟨hL_pos, h_rat, h_half, _⟩ := hT₁ _ htk_ge_T₁
    have h_next_eq : (2 : ℝ) ^ (k + 1) * T₀ = 2 * ((2 : ℝ) ^ k * T₀) := by ring
    have hL_next_pos : 0 < L (2 * ((2 : ℝ) ^ k * T₀)) :=
      (hT₁ _ (by linarith)).1
    have h_log_eq :
        Real.log (L ((2 : ℝ) ^ (k + 1) * T₀)) - Real.log (L ((2 : ℝ) ^ k * T₀)) =
          Real.log (1 + (L (2 * ((2 : ℝ) ^ k * T₀)) / L ((2 : ℝ) ^ k * T₀) - 1)) := by
      rw [h_next_eq, add_sub_cancel, Real.log_div hL_next_pos.ne' hL_pos.ne']
    rw [h_log_eq]
    have h_u_le : |L (2 * ((2 : ℝ) ^ k * T₀)) / L ((2 : ℝ) ^ k * T₀) - 1| ≤ 1 / 2 :=
      h_rat.trans h_half
    have h_pot := hA_pot T₀ hT₀_ge_TA ((2 : ℝ) ^ k * T₀) htk_ge_TA
    have h_ratio_ge : 1 ≤ (2 : ℝ) ^ k * T₀ / T₀ := by
      rw [mul_div_cancel_right₀ _ hT₀_pos.ne']
      exact h1_le_2k
    rw [max_rpow_eq_of_one_le h_ratio_ge (half_pos (neg_pos.mpr hτ)),
      mul_div_cancel_right₀ _ hT₀_pos.ne'] at h_pot
    have h_pow_eq : ((2 : ℝ) ^ k) ^ τ * ((2 : ℝ) ^ k) ^ (-τ / 2) = r ^ k := by
      rw [← Real.rpow_add (pow_pos two_pos k), show τ + -τ / 2 = τ / 2 by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm,
        Real.rpow_mul two_pos.le, Real.rpow_natCast]
    have hA_le : |A ((2 : ℝ) ^ k * T₀)| ≤ K * |A T₀| * r ^ k := by
      calc |A ((2 : ℝ) ^ k * T₀)|
          = (|A ((2 : ℝ) ^ k * T₀)| / |A T₀|) * |A T₀| :=
            (div_mul_cancel₀ _ (hA_pos T₀ hT₀_ge_TA).ne').symm
        _ ≤ (K * ((2 : ℝ) ^ k) ^ τ * ((2 : ℝ) ^ k) ^ (-τ / 2)) * |A T₀| :=
            mul_le_mul_of_nonneg_right h_pot (abs_nonneg _)
        _ = K * |A T₀| * (((2 : ℝ) ^ k) ^ τ * ((2 : ℝ) ^ k) ^ (-τ / 2)) := by ring
        _ = K * |A T₀| * r ^ k := by rw [h_pow_eq]
    calc |Real.log (1 + (L (2 * ((2 : ℝ) ^ k * T₀)) / L ((2 : ℝ) ^ k * T₀) - 1))|
        ≤ 2 * |L (2 * ((2 : ℝ) ^ k * T₀)) / L ((2 : ℝ) ^ k * T₀) - 1| :=
          abs_log_one_add_le_two_mul h_u_le
      _ ≤ 2 * (C₀ * |A ((2 : ℝ) ^ k * T₀)|) :=
          mul_le_mul_of_nonneg_left h_rat zero_le_two
      _ ≤ 2 * (C₀ * (K * |A T₀| * r ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_le hC₀_pos.le) zero_le_two
      _ = M * r ^ k := by dsimp only [M]; ring
  have h_summable : Summable (fun k : ℕ ↦ M * r ^ k) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left M
  have h_dist_summable :
      Summable (fun k : ℕ ↦
        dist (Real.log (L ((2 : ℝ) ^ k * T₀))) (Real.log (L ((2 : ℝ) ^ (k + 1) * T₀)))) :=
    h_summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) fun k ↦ by
      simpa only [Real.dist_eq, abs_sub_comm] using h_step_bound k
  have h_cauchy : CauchySeq (fun k : ℕ ↦ Real.log (L ((2 : ℝ) ^ k * T₀))) :=
    cauchySeq_of_summable_dist h_dist_summable
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hL_dyadic : Tendsto (fun k : ℕ ↦ L ((2 : ℝ) ^ k * T₀)) atTop (𝓝 (Real.exp y)) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hy).congr' ?_
    filter_upwards with k
    dsimp only [Function.comp_apply]
    have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have htk_ge_T₁ : T₁ ≤ (2 : ℝ) ^ k * T₀ :=
      hT₀_ge_T₁.trans (le_mul_of_one_le_left hT₀_pos.le h1_le_2k)
    exact Real.exp_log (hT₁ _ htk_ge_T₁).1
  have h_unif := hL_sv.tendstoUniformlyOn_div hL_meas zero_lt_one (b := 2)
  have h_floor_top : Tendsto (fun t : ℝ ↦ ⌊Real.log (t / T₀) / Real.log 2⌋₊) atTop atTop := by
    refine tendsto_nat_floor_atTop.comp ?_
    refine Tendsto.atTop_div_const (Real.log_pos one_lt_two) ?_
    exact Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const hT₀_pos tendsto_id)
  have hL_dyadic_t :
      Tendsto (fun t : ℝ ↦ L ((2 : ℝ) ^ ⌊Real.log (t / T₀) / Real.log 2⌋₊ * T₀))
        atTop (𝓝 (Real.exp y)) := hL_dyadic.comp h_floor_top
  have hL_ratio_t :
      Tendsto (fun t : ℝ ↦ L t / L ((2 : ℝ) ^ ⌊Real.log (t / T₀) / Real.log 2⌋₊ * T₀))
        atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop] at hL_dyadic_t ⊢
    rw [Metric.tendstoUniformlyOn_iff] at h_unif
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h_unif ε hε)
    have h_half_top : Tendsto (fun t : ℝ ↦ (2 : ℝ)⁻¹ * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have h_ev_pow : ∀ᶠ t : ℝ in atTop,
        N ≤ (2 : ℝ) ^ ⌊Real.log (t / T₀) / Real.log 2⌋₊ * T₀ := by
      filter_upwards [eventually_ge_atTop T₀, h_half_top.eventually_ge_atTop N] with t ht htN
      have hs := (dyadic_exponent_mem_Icc hT₀_pos ht).2
      have h2k_pos : 0 < (2 : ℝ) ^ ⌊Real.log (t / T₀) / Real.log 2⌋₊ * T₀ :=
        mul_pos (pow_pos two_pos _) hT₀_pos
      have hle : t ≤ 2 * ((2 : ℝ) ^ ⌊Real.log (t / T₀) / Real.log 2⌋₊ * T₀) :=
        (div_le_iff₀ h2k_pos).mp hs
      linarith
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((eventually_ge_atTop T₀).and h_ev_pow)
    refine ⟨T₂, fun t ht ↦ ?_⟩
    obtain ⟨ht_T₀, ht_N⟩ := hT₂ t ht
    set k : ℕ := ⌊Real.log (t / T₀) / Real.log 2⌋₊
    set s : ℝ := t / ((2 : ℝ) ^ k * T₀)
    have hs_mem : s ∈ Icc (1 : ℝ) 2 := dyadic_exponent_mem_Icc hT₀_pos ht_T₀
    have h2k_pos : 0 < (2 : ℝ) ^ k * T₀ := mul_pos (pow_pos two_pos k) hT₀_pos
    have hst : s * ((2 : ℝ) ^ k * T₀) = t := div_mul_cancel₀ t h2k_pos.ne'
    have h_dist := hN ((2 : ℝ) ^ k * T₀) ht_N s hs_mem
    rwa [hst, dist_comm] at h_dist
  refine ⟨Real.exp y, Real.exp_pos y, ?_⟩
  have h_prod : Tendsto (fun t : ℝ ↦
      (L t / L ((2 : ℝ) ^ ⌊Real.log (t / T₀) / Real.log 2⌋₊ * T₀)) *
        L ((2 : ℝ) ^ ⌊Real.log (t / T₀) / Real.log 2⌋₊ * T₀))
      atTop (𝓝 (1 * Real.exp y)) := hL_ratio_t.mul hL_dyadic_t
  rw [one_mul] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_ge_atTop T₀] with t ht
  have hk_ge : T₁ ≤ (2 : ℝ) ^ ⌊Real.log (t / T₀) / Real.log 2⌋₊ * T₀ :=
    hT₀_ge_T₁.trans (le_mul_of_one_le_left hT₀_pos.le (one_le_pow₀ one_le_two))
  have hL_pos : 0 < L ((2 : ℝ) ^ ⌊Real.log (t / T₀) / Real.log 2⌋₊ * T₀) :=
    (hT₁ _ hk_ge).1
  rw [div_mul_cancel₀ _ hL_pos.ne']
  dsimp only [L]
  have ht_pos : 0 < t := hT₀_pos.trans_le ht
  rw [mul_comm (t ^ (-γ)), Real.rpow_neg ht_pos.le, ← div_eq_mul_inv]

private lemma tendsto_rpow_neg_mul_two_div_sub_one {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) :
    Tendsto (fun t : ℝ ↦ ((2 * t) ^ (-γ) * f (2 * t) / (t ^ (-γ) * f t) - 1) / A t)
      atTop (𝓝 (((2 : ℝ) ^ τ - 1) / τ)) := by
  have hmul := (h.tendsto_sub_div two_pos).const_mul ((2 : ℝ) ^ (-γ))
  have hlim_eq : (2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ γ * (((2 : ℝ) ^ τ - 1) / τ)) =
      ((2 : ℝ) ^ τ - 1) / τ := by
    rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hlim_eq] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually_pos, h.eventually_ne_zero]
    with t ht _ _
  have hpow : (2 * t) ^ (-γ) / t ^ (-γ) = (2 : ℝ) ^ (-γ) := by
    rw [Real.mul_rpow two_pos.le ht.le]
    field_simp [(Real.rpow_pos_of_pos ht (-γ)).ne']
  have h2γ : (2 : ℝ) ^ (-γ) * (2 : ℝ) ^ γ = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  have hident : (2 * t) ^ (-γ) * f (2 * t) / (t ^ (-γ) * f t) - 1 =
      (2 : ℝ) ^ (-γ) * (f (2 * t) / f t - (2 : ℝ) ^ γ) := by
    calc (2 * t) ^ (-γ) * f (2 * t) / (t ^ (-γ) * f t) - 1
        = ((2 * t) ^ (-γ) / t ^ (-γ)) * (f (2 * t) / f t) - 1 := by ring
      _ = (2 : ℝ) ^ (-γ) * (f (2 * t) / f t) - (2 : ℝ) ^ (-γ) * (2 : ℝ) ^ γ := by
          rw [hpow, h2γ]
      _ = (2 : ℝ) ^ (-γ) * (f (2 * t) / f t - (2 : ℝ) ^ γ) := by ring
  rw [hident, mul_div_assoc]

/-- Exact normalized remainder limit $(f(t)/(c t^\gamma) - 1) / A(t) \to 1/\tau$ when
$f(t)/t^\gamma \to c > 0$ under second-order regular variation with $\tau < 0$. -/
theorem HasSecondOrderRegularVariation.tendsto_div_rpow_sub_one_div_aux
    {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ} {c : ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) (hτ : τ < 0)
    (hA_meas : Measurable A) (hc : 0 < c)
    (hlim : Tendsto (fun t : ℝ ↦ f t / t ^ γ) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ (f t / (c * t ^ γ) - 1) / A t) atTop (𝓝 (1 / τ)) := by
  let L : ℝ → ℝ := fun t ↦ t ^ (-γ) * f t
  have hL_lim : Tendsto L atTop (𝓝 c) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [L]
    rw [mul_comm (t ^ (-γ)), Real.rpow_neg ht.le, ← div_eq_mul_inv]
  have h2_lim := tendsto_rpow_neg_mul_two_div_sub_one h
  set C₀ : ℝ := |(2 ^ τ - 1) / τ| + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have h2_bound : ∀ᶠ t in atTop, |(L (2 * t) / L t - 1) / A t| ≤ C₀ :=
    ((tendsto_order.mp h2_lim.norm).2 C₀ (lt_add_of_pos_right _ zero_lt_one)).mono
      fun _ ↦ le_of_lt
  have hc_half : ∀ᶠ t in atTop, c / 2 ≤ L t :=
    ((tendsto_order.mp hL_lim).1 (c / 2) (by linarith)).mono fun _ ↦ le_of_lt
  have h2c : ∀ᶠ t in atTop, L t ≤ 2 * c :=
    ((tendsto_order.mp hL_lim).2 (2 * c) (by linarith)).mono fun _ ↦ le_of_lt
  obtain ⟨K, hK_pos, T_A, _, hA_pos, hA_pot⟩ :=
    h.2.2.2.1.hasPotterBound (continuous_abs.measurable.comp hA_meas) (-τ / 2)
      (half_pos (neg_pos.mpr hτ))
  have hev : ∀ᶠ t in atTop, 0 < t ∧ c / 2 ≤ L t ∧ L t ≤ 2 * c ∧ A t ≠ 0 ∧
      |(L (2 * t) / L t - 1) / A t| ≤ C₀ ∧ T_A ≤ t :=
    (eventually_gt_atTop (0 : ℝ)).and (hc_half.and (h2c.and
      (h.eventually_ne_zero.and (h2_bound.and (eventually_ge_atTop T_A)))))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  let F : ℝ → ℕ → ℝ := fun t k ↦
    (L ((2 : ℝ) ^ k * t) / L t) *
      ((L (2 * ((2 : ℝ) ^ k * t)) / L ((2 : ℝ) ^ k * t) - 1) / A ((2 : ℝ) ^ k * t)) *
      (A ((2 : ℝ) ^ k * t) / A t)
  let r : ℝ := (2 : ℝ) ^ (τ / 2)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg two_pos.le _
  have hr_lt : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos hτ two_pos)
  have h_sum_bound : Summable (fun k : ℕ ↦ (4 * C₀ * K) * r ^ k) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (4 * C₀ * K)
  have h_bound : ∀ t ≥ T₀, ∀ k : ℕ, ‖F t k‖ ≤ (4 * C₀ * K) * r ^ k := by
    intro t ht k
    obtain ⟨ht_pos, hLt_lo, hLt_hi, hAt, _, ht_TA⟩ := hT₀ t ht
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have htk_ge : t ≤ (2 : ℝ) ^ k * t := le_mul_of_one_le_left ht_pos.le h1_le
    obtain ⟨_, hLtk_lo, hLtk_hi, _, h2k_bd, htk_TA⟩ := hT₀ _ (ht.trans htk_ge)
    have hL_rat : |L ((2 : ℝ) ^ k * t) / L t| ≤ 4 := by
      rw [abs_div, abs_of_pos (by linarith), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
      linarith
    have h_pot := hA_pot t ht_TA ((2 : ℝ) ^ k * t) htk_TA
    have h_ratio_ge : 1 ≤ (2 : ℝ) ^ k * t / t := by
      rw [mul_div_cancel_right₀ _ ht_pos.ne']
      exact h1_le
    rw [max_rpow_eq_of_one_le h_ratio_ge (half_pos (neg_pos.mpr hτ)),
      mul_div_cancel_right₀ _ ht_pos.ne'] at h_pot
    have h_pow_eq : ((2 : ℝ) ^ k) ^ τ * ((2 : ℝ) ^ k) ^ (-τ / 2) = r ^ k := by
      rw [← Real.rpow_add (pow_pos two_pos k), show τ + -τ / 2 = τ / 2 by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm,
        Real.rpow_mul two_pos.le, Real.rpow_natCast]
    have hA_rat : |A ((2 : ℝ) ^ k * t) / A t| ≤ K * r ^ k := by
      rw [abs_div]
      calc |A ((2 : ℝ) ^ k * t)| / |A t|
          ≤ K * ((2 : ℝ) ^ k) ^ τ * ((2 : ℝ) ^ k) ^ (-τ / 2) := h_pot
        _ = K * (((2 : ℝ) ^ k) ^ τ * ((2 : ℝ) ^ k) ^ (-τ / 2)) := by ring
        _ = K * r ^ k := by rw [h_pow_eq]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |L ((2 : ℝ) ^ k * t) / L t| *
          |(L (2 * ((2 : ℝ) ^ k * t)) / L ((2 : ℝ) ^ k * t) - 1) / A ((2 : ℝ) ^ k * t)| *
          |A ((2 : ℝ) ^ k * t) / A t|
        ≤ 4 * C₀ * (K * r ^ k) :=
          mul_le_mul (mul_le_mul hL_rat h2k_bd (abs_nonneg _) (by positivity)) hA_rat
            (abs_nonneg _) (by positivity)
      _ = (4 * C₀ * K) * r ^ k := by ring
  have h_tele : ∀ t ≥ T₀, ∑' k : ℕ, F t k = (c / L t - 1) / A t := by
    intro t ht
    obtain ⟨ht_pos, hLt_lo, _, hAt, _, _⟩ := hT₀ t ht
    have h_partial : ∀ N : ℕ, ∑ k ∈ Finset.range N, F t k = (L ((2 : ℝ) ^ N * t) / L t - 1) / A t :=
      fun N ↦ by
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
        rw [div_self (by linarith), sub_self, zero_div]
      | succ N ih =>
        have hN_ge : T₀ ≤ (2 : ℝ) ^ N * t :=
          ht.trans (le_mul_of_one_le_left ht_pos.le (one_le_pow₀ one_le_two))
        obtain ⟨_, hLN_lo, _, hAN, _, _⟩ := hT₀ _ hN_ge
        rw [Finset.sum_range_succ, ih]
        dsimp only [F]
        have h_next : (2 : ℝ) ^ (N + 1) * t = 2 * ((2 : ℝ) ^ N * t) := by ring
        rw [h_next]
        have hLt_ne : L t ≠ 0 := by linarith
        have hLN_ne : L ((2 : ℝ) ^ N * t) ≠ 0 := by linarith
        field_simp [hLt_ne, hLN_ne, hAt, hAN]
        ring
    have h_norm_sum : Summable (fun k : ℕ ↦ ‖F t k‖) :=
      h_sum_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (h_bound t ht)
    have h_tendsto_tsum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, F t k) atTop
        (𝓝 (∑' k : ℕ, F t k)) :=
      (hasSum_iff_tendsto_nat_of_summable_norm h_norm_sum).mp (Summable.of_norm h_norm_sum).hasSum
    have h_pow_top : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N * t) atTop atTop := by
      rw [tendsto_atTop]
      intro M
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (M / t))
      exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ (div_le_iff₀ ht_pos).mp (hN₀ N hN)⟩
    have h_tendsto_rhs : Tendsto (fun N : ℕ ↦ (L ((2 : ℝ) ^ N * t) / L t - 1) / A t) atTop
        (𝓝 ((c / L t - 1) / A t)) :=
      (((hL_lim.comp h_pow_top).div_const (L t)).sub_const 1).div_const (A t)
    exact tendsto_nhds_unique (h_tendsto_tsum.congr h_partial) h_tendsto_rhs
  have h_ptwise : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ F t k) atTop
      (𝓝 (((2 : ℝ) ^ τ - 1) / τ * ((2 : ℝ) ^ τ) ^ k)) := fun k ↦ by
    have h2k_pos : 0 < (2 : ℝ) ^ k := pow_pos two_pos k
    have h_t2k : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ k * t) atTop atTop :=
      tendsto_id.const_mul_atTop h2k_pos
    have h1 : Tendsto (fun t : ℝ ↦ L ((2 : ℝ) ^ k * t) / L t) atTop (𝓝 (c / c)) :=
      (hL_lim.comp h_t2k).div hL_lim hc.ne'
    rw [div_self hc.ne'] at h1
    have h2 : Tendsto (fun t : ℝ ↦
        (L (2 * ((2 : ℝ) ^ k * t)) / L ((2 : ℝ) ^ k * t) - 1) / A ((2 : ℝ) ^ k * t)) atTop
        (𝓝 (((2 : ℝ) ^ τ - 1) / τ)) :=
      h2_lim.comp h_t2k
    have h3 : Tendsto (fun t : ℝ ↦ A ((2 : ℝ) ^ k * t) / A t) atTop (𝓝 (((2 : ℝ) ^ τ) ^ k)) := by
      have hdiv := h.tendsto_aux_div hτ hA_meas h2k_pos
      have h_pow_eq : ((2 : ℝ) ^ k) ^ τ = ((2 : ℝ) ^ τ) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm,
          Real.rpow_mul two_pos.le, Real.rpow_natCast]
      rwa [h_pow_eq] at hdiv
    have h_prod := (h1.mul h2).mul h3
    rwa [one_mul] at h_prod
  have h_tsum_lim : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, F t k) atTop
      (𝓝 (∑' k : ℕ, ((2 : ℝ) ^ τ - 1) / τ * ((2 : ℝ) ^ τ) ^ k)) :=
    tendsto_tsum_of_dominated_convergence h_sum_bound h_ptwise
      (eventually_atTop.mpr ⟨T₀, fun t ht k ↦ h_bound t ht k⟩)
  have h_geom_eq : ∑' k : ℕ, ((2 : ℝ) ^ τ - 1) / τ * ((2 : ℝ) ^ τ) ^ k = -(1 / τ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg two_pos.le τ)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hτ)]
    have h2τ_ne : 1 - (2 : ℝ) ^ τ ≠ 0 :=
      sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hτ).ne'
    field_simp [h2τ_ne, hτ.ne]
    ring
  rw [h_geom_eq] at h_tsum_lim
  have h_c_lim : Tendsto (fun t : ℝ ↦ (c / L t - 1) / A t) atTop (𝓝 (-(1 / τ))) :=
    h_tsum_lim.congr' (eventually_atTop.mpr ⟨T₀, fun t ht ↦ h_tele t ht⟩)
  have h_final : Tendsto (fun t : ℝ ↦ -(L t / c) * ((c / L t - 1) / A t)) atTop
      (𝓝 (-(c / c) * (-(1 / τ)))) :=
    (hL_lim.div_const c).neg.mul h_c_lim
  have h_lim_simpl : -(c / c) * (-(1 / τ)) = 1 / τ := by
    rw [div_self hc.ne']; ring
  rw [h_lim_simpl] at h_final
  refine h_final.congr' ?_
  filter_upwards [eventually_ge_atTop T₀] with t ht
  obtain ⟨ht_pos, hLt_lo, _, _, _, _⟩ := hT₀ t ht
  have hL_eq : L t = f t / t ^ γ := by
    dsimp only [L]
    rw [mul_comm (t ^ (-γ)), Real.rpow_neg ht_pos.le, ← div_eq_mul_inv]
  have hLt_ne : L t ≠ 0 := by linarith
  rw [show f t / (c * t ^ γ) = L t / c by rw [hL_eq]; ring]
  field_simp [hLt_ne, hc.ne']
  ring

/-- Combined existence of the positive power-law scale $c > 0$ and exact normalized remainder
rate $(f(t)/(c t^\gamma) - 1) / A(t) \to 1/\tau$ for Borel measurable $f, A$ with $\tau < 0$. -/
theorem HasSecondOrderRegularVariation.exists_tendsto_div_rpow_sub_one_div_aux
    {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) (hτ : τ < 0)
    (hf_meas : Measurable f) (hA_meas : Measurable A) :
    ∃ c > 0, Tendsto (fun t : ℝ ↦ f t / t ^ γ) atTop (𝓝 c) ∧
      Tendsto (fun t : ℝ ↦ (f t / (c * t ^ γ) - 1) / A t) atTop (𝓝 (1 / τ)) := by
  obtain ⟨c, hc, hlim⟩ := h.exists_tendsto_div_rpow hτ hf_meas hA_meas
  exact ⟨c, hc, hlim, h.tendsto_div_rpow_sub_one_div_aux hτ hA_meas hc hlim⟩

/-- Converse criterion for second-order regular variation from a power-law remainder expansion
$(f(t)/(c t^\gamma) - 1) / A(t) \to 1/\tau$ and regular auxiliary function $A$. -/
theorem hasSecondOrderRegularVariation_of_tendsto_div_rpow_sub_one_div_aux
    {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ} {c : ℝ}
    (hτ : τ ≠ 0) (hA_ne : ∀ᶠ t in atTop, A t ≠ 0)
    (hA_rv : IsRegularlyVarying (fun t ↦ |A t|) τ)
    (hA_div : ∀ x > 0, Tendsto (fun t ↦ A (x * t) / A t) atTop (𝓝 (x ^ τ)))
    (hA0 : Tendsto A atTop (𝓝 0)) (hc : 0 < c)
    (hrem : Tendsto (fun t : ℝ ↦ (f t / (c * t ^ γ) - 1) / A t) atTop (𝓝 (1 / τ))) :
    HasSecondOrderRegularVariation f γ τ A := by
  let u : ℝ → ℝ := fun t ↦ f t / (c * t ^ γ)
  have hu_lim : Tendsto u atTop (𝓝 1) := by
    have hmul : Tendsto (fun t ↦ ((f t / (c * t ^ γ) - 1) / A t) * A t) atTop (𝓝 ((1 / τ) * 0)) :=
      hrem.mul hA0
    rw [mul_zero] at hmul
    have hsub : Tendsto (fun t ↦ u t - 1) atTop (𝓝 0) := by
      refine hmul.congr' ?_
      filter_upwards [hA_ne] with t ht
      exact div_mul_cancel₀ _ ht
    simpa only [sub_add_cancel, zero_add] using hsub.add_const (1 : ℝ)
  have hf_pos : ∀ᶠ t in atTop, 0 < f t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hu_lim.eventually (lt_mem_nhds zero_lt_one)]
      with t ht hut
    have hct : 0 < c * t ^ γ := mul_pos hc (Real.rpow_pos_of_pos ht γ)
    exact (div_pos_iff_of_pos_right hct).mp hut
  refine ⟨hτ, hf_pos, hA_ne, hA_rv, fun x hx ↦ ?_⟩
  have h_xt : Tendsto (fun t ↦ x * t) atTop atTop := tendsto_id.const_mul_atTop hx
  have h_num : Tendsto (fun t ↦
      ((u (x * t) - 1) / A (x * t)) * (A (x * t) / A t) - (u t - 1) / A t)
      atTop (𝓝 ((1 / τ) * x ^ τ - 1 / τ)) :=
    ((hrem.comp h_xt).mul (hA_div x hx)).sub hrem
  have h_lim : Tendsto (fun t ↦
      (x ^ γ / u t) * (((u (x * t) - 1) / A (x * t)) * (A (x * t) / A t) - (u t - 1) / A t))
      atTop (𝓝 ((x ^ γ / 1) * ((1 / τ) * x ^ τ - 1 / τ))) :=
    (tendsto_const_nhds.div hu_lim one_ne_zero).mul h_num
  have h_lim_eq : (x ^ γ / 1) * ((1 / τ) * x ^ τ - 1 / τ) = x ^ γ * ((x ^ τ - 1) / τ) := by
    ring
  rw [h_lim_eq] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hf_pos, hA_ne, h_xt.eventually hA_ne]
    with t ht hft hAt hAxt
  dsimp only [u, Function.comp_apply]
  have hxγ_pow : (x * t) ^ γ = x ^ γ * t ^ γ := Real.mul_rpow hx.le ht.le
  have htγ_ne : t ^ γ ≠ 0 := (Real.rpow_pos_of_pos ht γ).ne'
  have hxγ_ne : x ^ γ ≠ 0 := (Real.rpow_pos_of_pos hx γ).ne'
  rw [hxγ_pow]
  field_simp [htγ_ne, hxγ_ne, hc.ne', hft.ne', hAt, hAxt]
  ring

/-- Uniform Potter-type remainder bound for a Borel measurable regularly varying function:
$|g(x t) / g(t) - x^\rho| \le \varepsilon x^\rho \max(x^\delta, x^{-\delta})$ for all
$t \ge T$ and $x$ with $x t \ge T$. -/
theorem IsRegularlyVarying.eventually_abs_div_sub_rpow_le
    {g : ℝ → ℝ} {ρ : ℝ} (hg : IsRegularlyVarying g ρ) (hg_meas : Measurable g)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T > 0, (∀ t ≥ T, 0 < g t) ∧
      ∀ t ≥ T, ∀ x : ℝ, T ≤ x * t →
        |g (x * t) / g t - x ^ ρ| ≤ ε * x ^ ρ * max (x ^ δ) (x ^ (-δ)) := by
  obtain ⟨K, hK_pos, T₁, hT₁_pos, hg_pos, hpot⟩ := hg.hasPotterBound hg_meas (δ / 2) (half_pos hδ)
  have hM_lim : Tendsto (fun M : ℝ ↦ K * M ^ (-δ / 2) + M ^ (-δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ ↦ M ^ (-δ / 2)) atTop (𝓝 0) := by
      simpa only [neg_div] using tendsto_rpow_neg_atTop (half_pos hδ)
    have h2 : Tendsto (fun M : ℝ ↦ M ^ (-δ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hδ
    simpa only [mul_zero, add_zero] using (h1.const_mul K).add h2
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℝ)).and ((hM_lim.eventually (gt_mem_nhds hε)).mono fun _ ↦ le_of_lt))
  obtain ⟨hM_ge2, hM_bd⟩ := hM M le_rfl
  have hM_gt1 : 1 < M := by linarith
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  let η : ℝ := ε * min (M ^ ρ) (M ^ (-ρ))
  have hη_pos : 0 < η := mul_pos hε (lt_min (Real.rpow_pos_of_pos hM_pos ρ)
    (Real.rpow_pos_of_pos hM_pos (-ρ)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp
      (hg.tendstoUniformlyOn_div hg_meas (inv_pos.mpr hM_pos) (b := M)) η hη_pos)
  refine ⟨max T₁ T₂, lt_of_lt_of_le hT₁_pos (le_max_left _ _),
    fun t ht ↦ hg_pos t ((le_max_left _ _).trans ht), fun t ht x hxt ↦ ?_⟩
  have ht₁ : T₁ ≤ t := (le_max_left _ _).trans ht
  have ht₂ : T₂ ≤ t := (le_max_right _ _).trans ht
  have hxt₁ : T₁ ≤ x * t := (le_max_left _ _).trans hxt
  have ht_pos : 0 < t := hT₁_pos.trans_le ht₁
  have hxt_pos : 0 < x * t := hT₁_pos.trans_le hxt₁
  have hx_pos : 0 < x := (div_pos hxt_pos ht_pos).trans_eq (mul_div_cancel_right₀ x ht_pos.ne')
  have hmax_pos : 0 < max (x ^ δ) (x ^ (-δ)) := lt_max_of_lt_left (Real.rpow_pos_of_pos hx_pos δ)
  rcases le_or_gt M x with hxM | hxM
  · have h_pot := hpot t ht₁ (x * t) hxt₁
    rw [mul_div_cancel_right₀ _ ht_pos.ne'] at h_pot
    have hx_gt1 : 1 ≤ x := hM_gt1.le.trans hxM
    have hmax1 : max (x ^ δ) (x ^ (-δ)) = x ^ δ :=
      max_eq_left (Real.rpow_le_rpow_of_exponent_le hx_gt1 (by linarith))
    have hmax_half : max (x ^ (δ / 2)) (x ^ (-(δ / 2))) = x ^ (δ / 2) :=
      max_eq_left (Real.rpow_le_rpow_of_exponent_le hx_gt1 (by linarith))
    rw [hmax_half] at h_pot
    have hx_neg_half : x ^ (-δ / 2) ≤ M ^ (-δ / 2) :=
      Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)
    have hx_neg_d : x ^ (-δ) ≤ M ^ (-δ) := Real.rpow_le_rpow_of_nonpos hM_pos hxM (by linarith)
    have h_pot' : g (x * t) / g t ≤ K * M ^ (-δ / 2) * x ^ ρ * x ^ δ := by
      have h_fac : x ^ (δ / 2) = x ^ (-δ / 2) * x ^ δ := by
        rw [← Real.rpow_add hx_pos]; ring_nf
      calc g (x * t) / g t ≤ K * x ^ ρ * (x ^ (-δ / 2) * x ^ δ) := by rwa [← h_fac]
        _ ≤ K * x ^ ρ * (M ^ (-δ / 2) * x ^ δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx_neg_half
            (Real.rpow_nonneg hx_pos.le δ)) (mul_nonneg hK_pos.le (Real.rpow_nonneg hx_pos.le ρ))
        _ = K * M ^ (-δ / 2) * x ^ ρ * x ^ δ := by ring
    have hx_pow_bd : x ^ ρ ≤ M ^ (-δ) * x ^ ρ * x ^ δ := by
      have h1 : (1 : ℝ) = x ^ (-δ) * x ^ δ := by rw [← Real.rpow_add hx_pos, neg_add_cancel,
        Real.rpow_zero]
      calc x ^ ρ = x ^ ρ * (x ^ (-δ) * x ^ δ) := by rw [← h1, mul_one]
        _ ≤ x ^ ρ * (M ^ (-δ) * x ^ δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx_neg_d
            (Real.rpow_nonneg hx_pos.le δ)) (Real.rpow_nonneg hx_pos.le ρ)
        _ = M ^ (-δ) * x ^ ρ * x ^ δ := by ring
    have hg_nonneg : 0 ≤ g (x * t) / g t :=
      div_nonneg (hg_pos _ hxt₁).le (hg_pos t ht₁).le
    rw [hmax1]
    calc |g (x * t) / g t - x ^ ρ| ≤ |g (x * t) / g t| + |x ^ ρ| := abs_sub _ _
      _ = g (x * t) / g t + x ^ ρ := by rw [abs_of_nonneg hg_nonneg, abs_of_pos
          (Real.rpow_pos_of_pos hx_pos ρ)]
      _ ≤ (K * M ^ (-δ / 2) + M ^ (-δ)) * x ^ ρ * x ^ δ := by linarith
      _ ≤ ε * x ^ ρ * x ^ δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_bd
            (Real.rpow_nonneg hx_pos.le ρ)) (Real.rpow_nonneg hx_pos.le δ)
  · rcases le_or_gt x M⁻¹ with hxMinv | hxMinv
    · have h_pot := hpot t ht₁ (x * t) hxt₁
      rw [mul_div_cancel_right₀ _ ht_pos.ne'] at h_pot
      have hx_le1 : x ≤ 1 := hxMinv.trans (inv_le_one_of_one_le₀ hM_gt1.le)
      have hmax1 : max (x ^ δ) (x ^ (-δ)) = x ^ (-δ) :=
        max_eq_right (Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by linarith))
      have hmax_half : max (x ^ (δ / 2)) (x ^ (-(δ / 2))) = x ^ (-(δ / 2)) :=
        max_eq_right (Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by linarith))
      rw [hmax_half] at h_pot
      have h_inv_x : M ≤ x⁻¹ := le_inv_of_le_inv₀ hx_pos hxMinv
      have hx_half : x ^ (δ / 2) ≤ M ^ (-δ / 2) := by
        calc x ^ (δ / 2) = (x⁻¹) ^ (-δ / 2) := by
              rw [Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le, neg_div, neg_neg]
          _ ≤ M ^ (-δ / 2) := Real.rpow_le_rpow_of_nonpos hM_pos h_inv_x (by linarith)
      have hx_d : x ^ δ ≤ M ^ (-δ) := by
        calc x ^ δ = (x⁻¹) ^ (-δ) := by rw [Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le,
              neg_neg]
          _ ≤ M ^ (-δ) := Real.rpow_le_rpow_of_nonpos hM_pos h_inv_x (by linarith)
      have h_pot' : g (x * t) / g t ≤ K * M ^ (-δ / 2) * x ^ ρ * x ^ (-δ) := by
        have h_fac : x ^ (-(δ / 2)) = x ^ (δ / 2) * x ^ (-δ) := by
          rw [← Real.rpow_add hx_pos]; ring_nf
        calc g (x * t) / g t ≤ K * x ^ ρ * (x ^ (δ / 2) * x ^ (-δ)) := by rwa [← h_fac]
          _ ≤ K * x ^ ρ * (M ^ (-δ / 2) * x ^ (-δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx_half
              (Real.rpow_nonneg hx_pos.le (-δ))) (mul_nonneg hK_pos.le
                (Real.rpow_nonneg hx_pos.le ρ))
          _ = K * M ^ (-δ / 2) * x ^ ρ * x ^ (-δ) := by ring
      have hx_pow_bd : x ^ ρ ≤ M ^ (-δ) * x ^ ρ * x ^ (-δ) := by
        have h1 : (1 : ℝ) = x ^ δ * x ^ (-δ) := by
          rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
        calc x ^ ρ = x ^ ρ * (x ^ δ * x ^ (-δ)) := by rw [← h1, mul_one]
          _ ≤ x ^ ρ * (M ^ (-δ) * x ^ (-δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx_d
              (Real.rpow_nonneg hx_pos.le (-δ))) (Real.rpow_nonneg hx_pos.le ρ)
          _ = M ^ (-δ) * x ^ ρ * x ^ (-δ) := by ring
      have hg_nonneg : 0 ≤ g (x * t) / g t :=
        div_nonneg (hg_pos _ hxt₁).le (hg_pos t ht₁).le
      rw [hmax1]
      calc |g (x * t) / g t - x ^ ρ| ≤ |g (x * t) / g t| + |x ^ ρ| := abs_sub _ _
        _ = g (x * t) / g t + x ^ ρ := by rw [abs_of_nonneg hg_nonneg, abs_of_pos
            (Real.rpow_pos_of_pos hx_pos ρ)]
        _ ≤ (K * M ^ (-δ / 2) + M ^ (-δ)) * x ^ ρ * x ^ (-δ) := by linarith
        _ ≤ ε * x ^ ρ * x ^ (-δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_bd
              (Real.rpow_nonneg hx_pos.le ρ)) (Real.rpow_nonneg hx_pos.le (-δ))
    · have h_mem : x ∈ Icc M⁻¹ M := ⟨hxMinv.le, hxM.le⟩
      have h_dist := hT₂ t ht₂ x h_mem
      rw [Real.dist_eq, abs_sub_comm] at h_dist
      have h_min_le : min (M ^ ρ) (M ^ (-ρ)) ≤ x ^ ρ := by
        rcases le_total 0 ρ with hρ | hρ
        · calc min (M ^ ρ) (M ^ (-ρ)) ≤ M ^ (-ρ) := min_le_right _ _
            _ = (M⁻¹) ^ ρ := by rw [Real.inv_rpow hM_pos.le, Real.rpow_neg hM_pos.le]
            _ ≤ x ^ ρ := Real.rpow_le_rpow (inv_pos.mpr hM_pos).le h_mem.1 hρ
        · calc min (M ^ ρ) (M ^ (-ρ)) ≤ M ^ ρ := min_le_left _ _
            _ ≤ x ^ ρ := Real.rpow_le_rpow_of_nonpos hx_pos h_mem.2 hρ
      have h_one_le_max : 1 ≤ max (x ^ δ) (x ^ (-δ)) := by
        rcases le_total 1 x with hx1 | hx1
        · exact le_max_of_le_left (Real.one_le_rpow hx1 hδ.le)
        · refine le_max_of_le_right ?_
          rw [Real.rpow_neg hx_pos.le]
          exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hx_pos δ,
            Real.rpow_le_one hx_pos.le hx1 hδ.le⟩
      calc |g (x * t) / g t - x ^ ρ| ≤ η := h_dist.le
        _ = ε * min (M ^ ρ) (M ^ (-ρ)) * 1 := by dsimp only [η]; ring
        _ ≤ ε * x ^ ρ * max (x ^ δ) (x ^ (-δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_min_le hε.le) h_one_le_max zero_le_one
            (mul_nonneg hε.le (Real.rpow_nonneg hx_pos.le ρ))

/-- De Haan–Ferreira uniform bound (Theorem B.2.18): given second-order regular variation with
$\tau < 0$ and measurable $f, A$, there exists an equivalent auxiliary function $A_0 \sim A$
satisfying the sharp polynomial uniform bound on $(f(x t)/f(t) - x^\gamma)/A_0(t) - x^\gamma
(x^\tau - 1)/\tau$ for all $t \ge T$ and $x t \ge T$. -/
theorem HasSecondOrderRegularVariation.eventually_uniform_bound
    {f : ℝ → ℝ} {γ τ : ℝ} {A : ℝ → ℝ}
    (h : HasSecondOrderRegularVariation f γ τ A) (hτ : τ < 0)
    (hf_meas : Measurable f) (hA_meas : Measurable A) :
    ∃ A₀ : ℝ → ℝ, A₀ ~[atTop] A ∧ (∀ᶠ t in atTop, A₀ t ≠ 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ T > 0, (∀ t ≥ T, 0 < f t ∧ A₀ t ≠ 0) ∧
        ∀ t ≥ T, ∀ x : ℝ, T ≤ x * t →
          |(f (x * t) / f t - x ^ γ) / A₀ t - x ^ γ * ((x ^ τ - 1) / τ)| ≤
            ε * x ^ (γ + τ) * max (x ^ δ) (x ^ (-δ)) := by
  obtain ⟨c, hc, hlim, hrem⟩ := h.exists_tendsto_div_rpow_sub_one_div_aux hτ hf_meas hA_meas
  let u : ℝ → ℝ := fun t ↦ f t / (c * t ^ γ)
  let A₀ : ℝ → ℝ := fun t ↦ τ * (1 - (u t)⁻¹)
  let g : ℝ → ℝ := fun t ↦ |u t - 1|
  have hu_lim : Tendsto u atTop (𝓝 1) := by
    have hmul : Tendsto (fun t ↦ (u t - 1) / A t * A t) atTop (𝓝 ((1 / τ) * 0)) :=
      hrem.mul (h.tendsto_aux_nhds_zero hτ hA_meas)
    rw [mul_zero] at hmul
    have hsub : Tendsto (fun t ↦ u t - 1) atTop (𝓝 0) := by
      refine hmul.congr' ?_
      filter_upwards [h.eventually_ne_zero] with t ht
      exact div_mul_cancel₀ _ ht
    simpa only [sub_add_cancel, zero_add] using hsub.add_const (1 : ℝ)
  have hA₀_eq : A₀ ~[atTop] A := by
    rw [isEquivalent_iff_tendsto_one h.eventually_ne_zero]
    have h_lim : Tendsto (fun t ↦ τ * ((u t - 1) / A t) * (u t)⁻¹) atTop
        (𝓝 (τ * (1 / τ) * 1⁻¹)) :=
      ((hrem.const_mul τ).mul (hu_lim.inv₀ one_ne_zero))
    have h_one : τ * (1 / τ) * (1 : ℝ)⁻¹ = 1 := by field_simp [hτ.ne]
    rw [h_one] at h_lim
    refine h_lim.congr' ?_
    filter_upwards [hu_lim.eventually_ne one_ne_zero,
      hu_lim.eventually (lt_mem_nhds zero_lt_one)] with t _ hut_pos
    dsimp only [Pi.div_def, A₀]
    field_simp [hut_pos.ne']
  have hA₀_ne : ∀ᶠ t in atTop, A₀ t ≠ 0 := by
    have h_div := (isEquivalent_iff_tendsto_one h.eventually_ne_zero).mp hA₀_eq
    filter_upwards [h.eventually_ne_zero, h_div.eventually (lt_mem_nhds zero_lt_one)]
      with t _ hpos h0
    dsimp only [Pi.div_def] at hpos
    rw [h0, zero_div] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  have hg_meas : Measurable g :=
    continuous_abs.measurable.comp
      ((hf_meas.div (measurable_const.mul ((measurable_id : Measurable fun t : ℝ ↦ t).pow_const γ))
        ).sub measurable_const)
  have hg_rv : IsRegularlyVarying g τ := by
    have hg_eq : g ~[atTop] (fun t ↦ |1 / τ| * |A t|) := by
      rw [isEquivalent_iff_tendsto_one (h.eventually_ne_zero.mono fun _ ht ↦
        mul_ne_zero (abs_ne_zero.mpr (div_ne_zero one_ne_zero hτ.ne)) (abs_ne_zero.mpr ht))]
      have h_norm : Tendsto (fun t ↦ |(u t - 1) / A t| / |1 / τ|) atTop (𝓝 (|1 / τ| / |1 / τ|)) :=
        hrem.norm.div_const |1 / τ|
      rw [div_self (abs_ne_zero.mpr (div_ne_zero one_ne_zero hτ.ne))] at h_norm
      refine h_norm.congr' ?_
      filter_upwards [h.eventually_ne_zero] with t ht
      dsimp only [Pi.div_def, g]
      rw [abs_div, div_div, mul_comm |A t| |1 / τ|]
    have h_scaled : IsRegularlyVarying (fun t ↦ |1 / τ| * |A t|) τ := by
      simpa only [isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul, mul_left_comm] using
        (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h.2.2.2.1).const_mul
          (abs_pos.mpr (div_ne_zero one_ne_zero hτ.ne))
    exact h_scaled.of_isEquivalent hg_eq
  have hu_const_sign : (∀ᶠ t in atTop, 0 < u t - 1) ∨ (∀ᶠ t in atTop, u t - 1 < 0) := by
    have hneg_rem : ∀ᶠ t in atTop, (u t - 1) / A t < 0 :=
      hrem.eventually (gt_mem_nhds (div_neg_of_pos_of_neg zero_lt_one hτ))
    rcases h.eventually_const_sign_aux hτ hA_meas with hpos | hneg
    · right
      filter_upwards [hneg_rem, hpos] with t hq ha
      exact ((div_lt_iff₀ ha).mp hq).trans_eq (zero_mul (A t))
    · left
      filter_upwards [hneg_rem, hneg] with t hq ha
      exact (zero_mul (A t)).symm.trans_lt ((div_lt_iff_of_neg ha).mp hq)
  have h_core : ∀ᶠ t in atTop, 0 < t ∧ 0 < f t ∧ 0 < u t ∧ A₀ t ≠ 0 ∧ u t - 1 ≠ 0 := by
    have hu_ne1 : ∀ᶠ t in atTop, u t - 1 ≠ 0 := by
      rcases hu_const_sign with hp | hn
      · exact hp.mono fun _ hx ↦ hx.ne'
      · exact hn.mono fun _ hx ↦ hx.ne
    exact (eventually_gt_atTop (0 : ℝ)).and (h.eventually_pos.and
      ((hu_lim.eventually (lt_mem_nhds zero_lt_one)).and (hA₀_ne.and hu_ne1)))
  have h_sign_pair : ∃ T₁ > 0, (∀ t ≥ T₁, 0 < t ∧ 0 < f t ∧ 0 < u t ∧ A₀ t ≠ 0 ∧ u t - 1 ≠ 0) ∧
      ∀ t ≥ T₁, ∀ s ≥ T₁, (u s - 1) / (u t - 1) = g s / g t := by
    rcases hu_const_sign with hp | hn
    · obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (h_core.and hp)
      refine ⟨max T₁ 1, by positivity, fun t ht ↦ (hT₁ t ((le_max_left _ _).trans ht)).1,
        fun t ht s hs ↦ ?_⟩
      have hts := (hT₁ t ((le_max_left _ _).trans ht)).2
      have hss := (hT₁ s ((le_max_left _ _).trans hs)).2
      change (u s - 1) / (u t - 1) = |u s - 1| / |u t - 1|
      rw [abs_of_pos hss, abs_of_pos hts]
    · obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (h_core.and hn)
      refine ⟨max T₁ 1, by positivity, fun t ht ↦ (hT₁ t ((le_max_left _ _).trans ht)).1,
        fun t ht s hs ↦ ?_⟩
      have hts := (hT₁ t ((le_max_left _ _).trans ht)).2
      have hss := (hT₁ s ((le_max_left _ _).trans hs)).2
      change (u s - 1) / (u t - 1) = |u s - 1| / |u t - 1|
      rw [abs_of_neg hss, abs_of_neg hts, neg_div_neg_eq]
  obtain ⟨T₁, hT₁_pos, hT₁_core, hT₁_sign⟩ := h_sign_pair
  refine ⟨A₀, hA₀_eq, hA₀_ne, fun ε hε δ hδ ↦ ?_⟩
  have hτ_abs : 0 < |τ| := abs_pos.mpr hτ.ne
  obtain ⟨T₂, hT₂_pos, _, h_g_bd⟩ :=
    hg_rv.eventually_abs_div_sub_rpow_le hg_meas (mul_pos hε hτ_abs) hδ
  refine ⟨max T₁ T₂, lt_of_lt_of_le hT₁_pos (le_max_left _ _),
    fun t ht ↦ let c := hT₁_core t ((le_max_left _ _).trans ht); ⟨c.2.1, c.2.2.2.1⟩,
    fun t ht x hxt ↦ ?_⟩
  have ht₁ : T₁ ≤ t := (le_max_left _ _).trans ht
  have ht₂ : T₂ ≤ t := (le_max_right _ _).trans ht
  have hxt₁ : T₁ ≤ x * t := (le_max_left _ _).trans hxt
  have hxt₂ : T₂ ≤ x * t := (le_max_right _ _).trans hxt
  obtain ⟨ht_pos, hft_pos, hut_pos, hA₀t, hu_ne⟩ := hT₁_core t ht₁
  obtain ⟨hxt_pos, _, _, _, _⟩ := hT₁_core (x * t) hxt₁
  have hx_pos : 0 < x := (div_pos hxt_pos ht_pos).trans_eq (mul_div_cancel_right₀ x ht_pos.ne')
  have h_ident : (f (x * t) / f t - x ^ γ) / A₀ t - x ^ γ * ((x ^ τ - 1) / τ) =
      (x ^ γ / τ) * (g (x * t) / g t - x ^ τ) := by
    rw [← hT₁_sign t ht₁ (x * t) hxt₁]
    dsimp only [A₀, u]
    have hxtγ : (x * t) ^ γ = x ^ γ * t ^ γ := Real.mul_rpow hx_pos.le ht_pos.le
    have hft_eq : f t = u t * (c * t ^ γ) := (div_mul_cancel₀ (f t)
      (mul_ne_zero hc.ne' (Real.rpow_pos_of_pos ht_pos γ).ne')).symm
    have hfxt_eq : f (x * t) = u (x * t) * (c * (x * t) ^ γ) := (div_mul_cancel₀ (f (x * t))
      (mul_ne_zero hc.ne' (Real.rpow_pos_of_pos hxt_pos γ).ne')).symm
    change (f (x * t) / f t - x ^ γ) / (τ * (1 - (u t)⁻¹)) - x ^ γ * ((x ^ τ - 1) / τ) =
      (x ^ γ / τ) * ((u (x * t) - 1) / (u t - 1) - x ^ τ)
    rw [hfxt_eq, hft_eq, hxtγ]
    field_simp [hc.ne', (Real.rpow_pos_of_pos ht_pos γ).ne', hut_pos.ne', hu_ne, hτ.ne]
    ring
  rw [h_ident, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hx_pos γ)]
  have hbd := h_g_bd t ht₂ x hxt₂
  calc (x ^ γ / |τ|) * |g (x * t) / g t - x ^ τ|
      ≤ (x ^ γ / |τ|) * (ε * |τ| * x ^ τ * max (x ^ δ) (x ^ (-δ))) :=
        mul_le_mul_of_nonneg_left hbd (div_nonneg (Real.rpow_nonneg hx_pos.le γ) hτ_abs.le)
    _ = ε * (x ^ γ * x ^ τ) * max (x ^ δ) (x ^ (-δ)) := by field_simp [hτ_abs.ne']
    _ = ε * x ^ (γ + τ) * max (x ^ δ) (x ^ (-δ)) := by rw [← Real.rpow_add hx_pos]

private lemma tendsto_comp_div_of_isRegularlyVarying
    {A t₁ t₂ : ℝ → ℝ} {τ c : ℝ} (hA_rv : IsRegularlyVarying (fun z ↦ |A z|) τ)
    (hA_meas : Measurable A) (hc : 0 < c) (ht₂ : Tendsto t₂ atTop atTop)
    (hrat : Tendsto (fun x : ℝ ↦ t₁ x / t₂ x) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ |A (t₁ x)| / |A (t₂ x)|) atTop (𝓝 (c ^ τ)) := by
  have h_unif := hA_rv.tendstoUniformlyOn_div (continuous_abs.measurable.comp hA_meas)
    (half_pos hc) (b := 2 * c)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h_unif (ε / 2)
    (half_pos hε))
  have hcont : ContinuousAt (fun u : ℝ ↦ u ^ τ) c :=
    Real.continuousAt_rpow_const c τ (Or.inl hc.ne')
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  have hmem : ∀ᶠ x in atTop, t₁ x / t₂ x ∈ Icc (c / 2) (2 * c) := by
    filter_upwards [(tendsto_order.mp hrat).1 (c / 2) (by linarith),
      (tendsto_order.mp hrat).2 (2 * c) (by linarith)] with x h1 h2
    exact ⟨h1.le, h2.le⟩
  rw [← eventually_atTop]
  filter_upwards [ht₂.eventually_ge_atTop (max N 1), hmem,
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hrat δ hδ_pos)] with x hx₂ hx_mem hxr
  have ht₂_pos : 0 < t₂ x := zero_lt_one.trans_le ((le_max_right N 1).trans hx₂)
  have h_dist1 : dist ((t₁ x / t₂ x) ^ τ) (|A ((t₁ x / t₂ x) * t₂ x)| / |A (t₂ x)|) < ε / 2 :=
    hN (t₂ x) ((le_max_left N 1).trans hx₂) (t₁ x / t₂ x) hx_mem
  rw [div_mul_cancel₀ _ ht₂_pos.ne', dist_comm] at h_dist1
  have h_dist2 : dist ((t₁ x / t₂ x) ^ τ) (c ^ τ) < ε / 2 := hδ hxr
  calc dist (|A (t₁ x)| / |A (t₂ x)|) (c ^ τ)
      ≤ dist (|A (t₁ x)| / |A (t₂ x)|) ((t₁ x / t₂ x) ^ τ) + dist ((t₁ x / t₂ x) ^ τ) (c ^ τ) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h_dist1 h_dist2
    _ = ε := add_halves ε

/-- Sandwich transfer of second-order regular variation to the reciprocal survival/quantile
function $S$: if $U(1/S(x)) \le x \le U((1/S(x))(1 + A(1/S(x))^2))$ with $S(x) \downarrow 0$ and
$U$ satisfies second-order regular variation with $\gamma > 0, \tau < 0$, then $S$ satisfies
second-order regular variation with indices $(-1/\gamma, \tau/\gamma)$ and auxiliary function
$A(1/S(x)) / \gamma^2$. -/
theorem HasSecondOrderRegularVariation.inv_of_sandwich
    {U S A : ℝ → ℝ} {γ τ : ℝ}
    (hU : HasSecondOrderRegularVariation U γ τ A) (hγ : 0 < γ) (hτ : τ < 0)
    (hU_meas : Measurable U) (hA_meas : Measurable A)
    (hS_pos : ∀ᶠ x in atTop, 0 < S x) (hS_zero : Tendsto S atTop (𝓝 0))
    (hsand : ∀ᶠ x in atTop, U (1 / S x) ≤ x ∧ x ≤ U ((1 / S x) * (1 + (A (1 / S x)) ^ 2))) :
    HasSecondOrderRegularVariation S (-1 / γ) (τ / γ) (fun x ↦ A (1 / S x) / γ ^ 2) := by
  let t : ℝ → ℝ := fun x ↦ 1 / S x
  have ht_top : Tendsto t atTop atTop := by
    have hS_gt : Tendsto S atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hS_zero, hS_pos⟩
    refine (tendsto_inv_nhdsGT_zero.comp hS_gt).congr (fun x ↦ by simp [t])
  obtain ⟨c, hc, hU_lim, hU_rem⟩ :=
    hU.exists_tendsto_div_rpow_sub_one_div_aux hτ hU_meas hA_meas
  have hA0 : Tendsto A atTop (𝓝 0) := hU.tendsto_aux_nhds_zero hτ hA_meas
  let u : ℝ → ℝ := fun z ↦ U z / (c * z ^ γ)
  have hu_lim : Tendsto u atTop (𝓝 1) := by
    have hmul : Tendsto (fun z ↦ (u z - 1) / A z * A z) atTop (𝓝 ((1 / τ) * 0)) :=
      hU_rem.mul hA0
    rw [mul_zero] at hmul
    have hsub : Tendsto (fun z ↦ u z - 1) atTop (𝓝 0) := by
      refine hmul.congr' ?_
      filter_upwards [hU.eventually_ne_zero] with z hz
      exact div_mul_cancel₀ _ hz
    simpa only [sub_add_cancel, zero_add] using hsub.add_const (1 : ℝ)
  have hA_sign : (∀ᶠ z in atTop, 0 < A z) ∨ (∀ᶠ z in atTop, A z < 0) :=
    hU.eventually_const_sign_aux hτ hA_meas
  have h_comp_sign : ∀ {t₁ t₂ : ℝ → ℝ} {b : ℝ},
      Tendsto t₂ atTop atTop → Tendsto (fun x ↦ t₁ x / t₂ x) atTop (𝓝 b) → 0 < b →
      Tendsto (fun x ↦ |A (t₁ x)| / |A (t₂ x)|) atTop (𝓝 (b ^ τ)) →
      Tendsto (fun x ↦ A (t₁ x) / A (t₂ x)) atTop (𝓝 (b ^ τ)) := by
    intro t₁ t₂ b ht₂ hrat hb_pos habs_lim
    have ht₁ : Tendsto t₁ atTop atTop := by
      refine (Tendsto.pos_mul_atTop hb_pos hrat ht₂).congr' ?_
      filter_upwards [ht₂.eventually_gt_atTop 0] with x hx
      exact div_mul_cancel₀ _ hx.ne'
    rcases hA_sign with hp | hn
    · refine habs_lim.congr' ?_
      filter_upwards [ht₁.eventually hp, ht₂.eventually hp] with x hx1 hx2
      rw [abs_of_pos hx1, abs_of_pos hx2]
    · refine habs_lim.congr' ?_
      filter_upwards [ht₁.eventually hn, ht₂.eventually hn] with x hx1 hx2
      rw [abs_of_neg hx1, abs_of_neg hx2, neg_div_neg_eq]
  let w : ℝ → ℝ := fun z ↦ z * (1 + (A z) ^ 2)
  have hw_rat : Tendsto (fun z ↦ w z / z) atTop (𝓝 1) := by
    have h1 : Tendsto (fun z ↦ 1 + (A z) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
      tendsto_const_nhds.add (hA0.pow 2)
    rw [zero_pow two_ne_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    dsimp only [w]
    exact (mul_div_cancel_left₀ (1 + (A z) ^ 2) hz.ne').symm
  have hw_top : Tendsto w atTop atTop := by
    refine (Tendsto.pos_mul_atTop zero_lt_one hw_rat tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact div_mul_cancel₀ _ hz.ne'
  have hAw_div : Tendsto (fun z ↦ A (w z) / A z) atTop (𝓝 1) := by
    have h_res := h_comp_sign tendsto_id hw_rat zero_lt_one
      (tendsto_comp_div_of_isRegularlyVarying hU.2.2.2.1 hA_meas zero_lt_one tendsto_id hw_rat)
    rwa [Real.one_rpow] at h_res
  have h_step : Tendsto (fun z ↦ (U (w z) / U z - 1) / A z) atTop (𝓝 0) := by
    let ds : ℝ → ℝ := dslope (fun v : ℝ ↦ v ^ γ) 1
    have h_diff : DifferentiableAt ℝ (fun v : ℝ ↦ v ^ γ) 1 :=
      ((hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)).differentiableAt
    have h_ds_lim : Tendsto (fun z ↦ ds (1 + (A z) ^ 2)) atTop (𝓝 (ds 1)) := by
      have h_arg : Tendsto (fun z ↦ 1 + (A z) ^ 2) atTop (𝓝 1) := by
        simpa only [zero_pow two_ne_zero, add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (hA0.pow 2)
      exact (continuousAt_dslope_same.mpr h_diff).tendsto.comp h_arg
    have h_term1 : Tendsto (fun z ↦ A z * ds (1 + (A z) ^ 2) * (u (w z) / u z)) atTop
        (𝓝 (0 * ds 1 * (1 / 1))) :=
      (hA0.mul h_ds_lim).mul ((hu_lim.comp hw_top).div hu_lim one_ne_zero)
    rw [zero_mul, zero_mul] at h_term1
    have h_term2 : Tendsto (fun z ↦ (((u (w z) - 1) / A (w z)) * (A (w z) / A z) -
        (u z - 1) / A z) / u z) atTop (𝓝 (((1 / τ) * 1 - 1 / τ) / 1)) :=
      ((((hU_rem.comp hw_top).mul hAw_div).sub hU_rem).div hu_lim one_ne_zero)
    rw [mul_one, sub_self, zero_div] at h_term2
    have h_sum := h_term1.add h_term2
    rw [add_zero] at h_sum
    refine h_sum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hU.eventually_pos,
      hw_top.eventually hU.eventually_pos, hU.eventually_ne_zero,
      hw_top.eventually hU.eventually_ne_zero] with z hz hUz hUwz hAz hAwz
    have h_pow_id : (1 + (A z) ^ 2) ^ γ - 1 = (A z) ^ 2 * ds (1 + (A z) ^ 2) := by
      have h_sub := sub_smul_dslope (fun v : ℝ ↦ v ^ γ) 1 (1 + (A z) ^ 2)
      simpa only [add_sub_cancel_left, smul_eq_mul, Real.one_rpow] using h_sub.symm
    have hUz_eq : U z = u z * (c * z ^ γ) := (div_mul_cancel₀ (U z)
      (mul_ne_zero hc.ne' (Real.rpow_pos_of_pos hz γ).ne')).symm
    have hw_pos : 0 < w z := mul_pos hz (by positivity)
    have hUw_eq : U (w z) = u (w z) * (c * (w z) ^ γ) := (div_mul_cancel₀ (U (w z))
      (mul_ne_zero hc.ne' (Real.rpow_pos_of_pos hw_pos γ).ne')).symm
    have h_wγ : (w z) ^ γ = z ^ γ * (1 + (A z) ^ 2) ^ γ := by
      dsimp only [w]
      exact Real.mul_rpow hz.le (by positivity)
    have h_ident : U (w z) / U z - 1 =
        ((1 + (A z) ^ 2) ^ γ - 1) * (u (w z) / u z) + (u (w z) - u z) / u z := by
      rw [hUw_eq, hUz_eq, h_wγ]
      have h_uz_ne : u z ≠ 0 := div_ne_zero hUz.ne' (mul_ne_zero hc.ne'
        (Real.rpow_pos_of_pos hz γ).ne')
      field_simp [hc.ne', (Real.rpow_pos_of_pos hz γ).ne', h_uz_ne]
      ring
    rw [h_ident, h_pow_id]
    have h_uz_ne : u z ≠ 0 := div_ne_zero hUz.ne' (mul_ne_zero hc.ne'
      (Real.rpow_pos_of_pos hz γ).ne')
    field_simp [hAz, hAwz, h_uz_ne]
    ring
  have hxU_rem : Tendsto (fun x : ℝ ↦ (x / U (t x) - 1) / A (t x)) atTop (𝓝 0) := by
    have h_abs_le : ∀ᶠ x in atTop, |(x / U (t x) - 1) / A (t x)| ≤ |(U (w (t x)) / U (t x) - 1) /
        A (t x)| := by
      filter_upwards [hsand, ht_top.eventually hU.eventually_pos,
        ht_top.eventually hU.eventually_ne_zero] with x ⟨hlo, hhi⟩ hUt hAt
      have h1 : 0 ≤ x / U (t x) - 1 := sub_nonneg.mpr ((one_le_div hUt).mpr hlo)
      have h2 : x / U (t x) - 1 ≤ U (w (t x)) / U (t x) - 1 :=
        sub_le_sub_right (div_le_div_of_nonneg_right hhi hUt.le) 1
      rw [abs_div, abs_div, abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
      exact div_le_div_of_nonneg_right h2 (abs_nonneg _)
    have h_norm0 : Tendsto (fun x ↦ |(U (w (t x)) / U (t x) - 1) / A (t x)|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.norm_eq_abs, norm_zero] using (h_step.comp ht_top).norm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h_abs_le h_norm0)
  let r : ℝ → ℝ := fun x ↦ (x / U (t x)) * u (t x)
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hxU_lim : Tendsto (fun x ↦ x / U (t x)) atTop (𝓝 1) := by
      have hmul := hxU_rem.mul (hA0.comp ht_top)
      rw [mul_zero] at hmul
      have hsub : Tendsto (fun x ↦ x / U (t x) - 1) atTop (𝓝 0) := by
        refine hmul.congr' ?_
        filter_upwards [ht_top.eventually hU.eventually_ne_zero] with x hAx
        exact div_mul_cancel₀ _ hAx
      simpa only [sub_add_cancel, zero_add] using hsub.add_const (1 : ℝ)
    simpa only [Function.comp_def, mul_one] using hxU_lim.mul (hu_lim.comp ht_top)
  have hr_rem : Tendsto (fun x ↦ (r x - 1) / A (t x)) atTop (𝓝 (1 / τ)) := by
    have h_lim := (hxU_rem.mul (hu_lim.comp ht_top)).add (hU_rem.comp ht_top)
    rw [zero_mul, zero_add] at h_lim
    refine h_lim.congr' ?_
    filter_upwards with x
    dsimp only [r, Function.comp_apply]
    ring
  let A_S : ℝ → ℝ := fun x ↦ A (1 / S x) / γ ^ 2
  let c_S : ℝ := c ^ (1 / γ)
  have hc_S : 0 < c_S := Real.rpow_pos_of_pos hc _
  have hS_rem : Tendsto (fun x ↦ (S x / (c_S * x ^ (-1 / γ)) - 1) / A_S x) atTop
      (𝓝 (1 / (τ / γ))) := by
    let ds₁ : ℝ → ℝ := dslope (fun v : ℝ ↦ v ^ (1 / γ)) 1
    have h_d1 : HasDerivAt (fun v : ℝ ↦ v ^ (1 / γ)) (1 * (1 / γ) * (1 : ℝ) ^ (1 / γ - 1)) 1 :=
      (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
    have h_ds₁_val : ds₁ 1 = 1 / γ := by
      dsimp only [ds₁]
      rw [dslope_same, h_d1.deriv]
      simp
    have h_ds₁_lim : Tendsto (fun x ↦ ds₁ (r x)) atTop (𝓝 (1 / γ)) := by
      rw [← h_ds₁_val]
      exact (continuousAt_dslope_same.mpr h_d1.differentiableAt).tendsto.comp hr_lim
    have h_lim : Tendsto (fun x ↦ γ ^ 2 * ds₁ (r x) * ((r x - 1) / A (t x))) atTop
        (𝓝 (γ ^ 2 * (1 / γ) * (1 / τ))) :=
      (h_ds₁_lim.const_mul (γ ^ 2)).mul hr_rem
    have h_lim_eq : γ ^ 2 * (1 / γ) * (1 / τ) = 1 / (τ / γ) := by
      field_simp [hγ.ne', hτ.ne]
    rw [h_lim_eq] at h_lim
    refine h_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hS_pos, ht_top.eventually_gt_atTop 0,
      ht_top.eventually hU.eventually_pos, ht_top.eventually hU.eventually_ne_zero]
      with x hx_pos hSx ht_pos hUt hAt
    have hr_pow : S x / (c_S * x ^ (-1 / γ)) = (r x) ^ (1 / γ) := by
      have hr_eq : r x = (x / c) * (S x) ^ γ := by
        dsimp only [r, u, t]
        have h1 : (1 / S x) ^ γ = ((S x) ^ γ)⁻¹ := by
          rw [one_div, Real.inv_rpow hSx.le]
        have hUt_ne : U (1 / S x) ≠ 0 := hUt.ne'
        rw [h1]
        field_simp [hc.ne', hUt_ne, (Real.rpow_pos_of_pos hSx γ).ne']
      rw [hr_eq, Real.mul_rpow (div_nonneg hx_pos.le hc.le) (Real.rpow_nonneg hSx.le γ),
        ← Real.rpow_mul hSx.le, mul_one_div_cancel hγ.ne', Real.rpow_one,
        Real.div_rpow hx_pos.le hc.le]
      dsimp only [c_S]
      rw [show (-1 : ℝ) / γ = -(1 / γ) by ring, Real.rpow_neg hx_pos.le]
      field_simp [hc_S.ne', (Real.rpow_pos_of_pos hx_pos (1 / γ)).ne']
    have h_sub : (r x) ^ (1 / γ) - 1 = (r x - 1) * ds₁ (r x) := by
      simpa only [smul_eq_mul, Real.one_rpow] using
        (sub_smul_dslope (fun v : ℝ ↦ v ^ (1 / γ)) 1 (r x)).symm
    rw [hr_pow, h_sub]
    dsimp only [A_S, t]
    field_simp [hAt, hγ.ne']
  have hS_asympt : Tendsto (fun x ↦ S x / (c_S * x ^ (-1 / γ))) atTop (𝓝 1) := by
    have hmul := hS_rem.mul ((hA0.comp ht_top).div_const (γ ^ 2))
    rw [zero_div, mul_zero] at hmul
    have hsub : Tendsto (fun x ↦ S x / (c_S * x ^ (-1 / γ)) - 1) atTop (𝓝 0) := by
      refine hmul.congr' ?_
      filter_upwards [ht_top.eventually hU.eventually_ne_zero] with x hAx
      exact div_mul_cancel₀ _ (div_ne_zero hAx (pow_ne_zero 2 hγ.ne'))
    simpa only [sub_add_cancel, zero_add] using hsub.add_const (1 : ℝ)
  have ht_rat : ∀ y > 0, Tendsto (fun x : ℝ ↦ t (y * x) / t x) atTop (𝓝 (y ^ (1 / γ))) := by
    intro y hy
    have h_yx : Tendsto (fun x : ℝ ↦ y * x) atTop atTop := tendsto_id.const_mul_atTop hy
    have h_lim := (hS_asympt.div (hS_asympt.comp h_yx) one_ne_zero).const_mul (y ^ (1 / γ))
    rw [div_one, mul_one] at h_lim
    refine h_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hS_pos, h_yx.eventually hS_pos]
      with x hx_pos hSx hSyx
    dsimp only [Pi.div_def, t, Function.comp_apply]
    have h_neg_rpow : (y * x) ^ (-1 / γ) = y ^ (-1 / γ) * x ^ (-1 / γ) :=
      Real.mul_rpow hy.le hx_pos.le
    rw [h_neg_rpow, show (-1 : ℝ) / γ = -(1 / γ) by ring, Real.rpow_neg hy.le]
    field_simp [hc_S.ne', hSx.ne', hSyx.ne', (Real.rpow_pos_of_pos hx_pos (1 / γ)).ne',
      (Real.rpow_pos_of_pos hy (1 / γ)).ne']
  have hA_S_ne : ∀ᶠ x in atTop, A_S x ≠ 0 := by
    filter_upwards [ht_top.eventually hU.eventually_ne_zero] with x hAx
    exact div_ne_zero hAx (pow_ne_zero 2 hγ.ne')
  have hA_S_abs : IsRegularlyVarying (fun x ↦ |A_S x|) (τ / γ) := by
    refine ⟨hA_S_ne.mono fun _ h ↦ abs_pos.mpr h, fun y hy ↦ ?_⟩
    have h_abs := tendsto_comp_div_of_isRegularlyVarying hU.2.2.2.1 hA_meas
      (Real.rpow_pos_of_pos hy (1 / γ)) ht_top (ht_rat y hy)
    have h_rpow : (y ^ (1 / γ)) ^ τ = y ^ (τ / γ) := by
      rw [← Real.rpow_mul hy.le, one_div_mul_eq_div]
    rw [h_rpow] at h_abs
    refine h_abs.congr' ?_
    filter_upwards with x
    dsimp only [A_S, t]
    rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hγ)]
    field_simp [hγ.ne']
  have hA_S_div : ∀ y > 0, Tendsto (fun x ↦ A_S (y * x) / A_S x) atTop (𝓝 (y ^ (τ / γ))) := by
    intro y hy
    have h_abs := tendsto_comp_div_of_isRegularlyVarying hU.2.2.2.1 hA_meas
      (Real.rpow_pos_of_pos hy (1 / γ)) ht_top (ht_rat y hy)
    have h_div := h_comp_sign ht_top (ht_rat y hy) (Real.rpow_pos_of_pos hy (1 / γ)) h_abs
    have h_rpow : (y ^ (1 / γ)) ^ τ = y ^ (τ / γ) := by
      rw [← Real.rpow_mul hy.le, one_div_mul_eq_div]
    rw [h_rpow] at h_div
    refine h_div.congr' ?_
    filter_upwards with x
    dsimp only [A_S, t]
    field_simp [hγ.ne']
  exact hasSecondOrderRegularVariation_of_tendsto_div_rpow_sub_one_div_aux
    (div_ne_zero hτ.ne hγ.ne') hA_S_ne hA_S_abs hA_S_div
    (by simpa only [Function.comp_def, zero_div] using (hA0.comp ht_top).div_const (γ ^ 2))
    hc_S hS_rem

end Asymptotics

