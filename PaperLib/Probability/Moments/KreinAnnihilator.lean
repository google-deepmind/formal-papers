module

public import PaperLib.Probability.Moments.KreinOuter
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeakCompactness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Weak Boundary Limits and Krein Moment-Indeterminacy Annihilators

This module extracts weak `L²` boundary values along horizontal lines `y → 0⁺` for the
upper-half-plane outer function `ProbabilityTheory.halfPlaneOuter w` constructed in
`PaperLib.Probability.Moments.KreinOuter`, and constructs non-trivial real and even
measurable moment-annihilating functions `g : ℝ → ℝ` satisfying `|g t| ≤ w t`,
`∫ t, t ^ n * g t = 0` for all `n : ℕ`, and `0 < ∫ t, g t / (1 + t ^ 2)`.

## Main declarations

* `ProbabilityTheory.exists_boundary_halfPlaneOuter`:
  weak `L²` boundary limit `f : ℝ → ℂ` of `t ↦ halfPlaneOuter w (t + y * I)` as `y → 0⁺`,
  satisfying `‖f t‖ ≤ w t` a.e., vanishing moments of all orders `n : ℕ`, and Cauchy integral
  identities at `I`.
* `ProbabilityTheory.exists_real_annihilator_of_log_integrable`:
  non-trivial real-valued measurable moment annihilator `g : ℝ → ℝ` satisfying `|g t| ≤ w t`
  everywhere and `0 < ∫ t, g t / (1 + t ^ 2)`.
* `ProbabilityTheory.exists_even_real_annihilator_of_even_weight`:
  even real-valued measurable moment annihilator when `w` is an even weight.

## References

* Martin Minchev, *On a moment determinacy conjecture of Bertoin and Yor*, arXiv:2607.00132
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section BoundaryValueAndAnnihilators

private lemma norm_halfPlaneOuter_le_poissonKernelRight {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖halfPlaneOuter w (x + y * Complex.I)‖ ≤
      ∫ t : ℝ, Real.poissonKernelRight y (t - x) * w t := by
  rw [norm_halfPlaneOuter, halfPlaneOuterExponent_re_eq_integral_poissonKernelRight hw_log hy]
  let ρ : ℝ → ℝ := fun t ↦ Real.poissonKernelRight y (t - x)
  have hρ_nn : ∀ t, 0 ≤ ρ t := fun t ↦ Real.poissonKernelRight_nonneg hy.le _
  have hρ_meas : Measurable ρ :=
    (Real.continuous_poissonKernelRight hy.ne').measurable.comp (measurable_id.sub_const x)
  have hρ_int : Integrable ρ volume := (Real.integrable_poissonKernelRight hy).comp_sub_right x
  let μ : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (ρ t))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (Filter.Eventually.of_forall hρ_nn)]
    simp [ρ, integral_sub_right_eq_self (Real.poissonKernelRight y) x,
      Real.integral_poissonKernelRight hy]⟩
  have hlog_int : Integrable (fun t : ℝ ↦ Real.log (w t)) μ := by
    rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hρ_meas.aemeasurable
      (Filter.Eventually.of_forall hρ_nn)]
    simpa only [smul_eq_mul] using integrable_poissonKernelRight_mul_log hw_log hy
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (Real.log (w t))) μ :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp
        (Real.measurable_log.comp hw_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.exp_log (hw_pos t), Real.norm_of_nonneg (hw_pos t).le]
        exact (hw_le t).trans (min_le_left _ _))
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hlog_int hexp_int
  dsimp only [μ] at hjensen
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hρ_meas.aemeasurable
      (Filter.Eventually.of_forall hρ_nn),
    TauCeti.MeasureTheory.integral_withDensity_ofReal hρ_meas.aemeasurable
      (Filter.Eventually.of_forall hρ_nn)] at hjensen
  refine hjensen.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_))
  simp only [Real.exp_log (hw_pos t), smul_eq_mul, ρ]

private lemma integrable_weight_of_le_exp_neg_sqrt {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|))) : Integrable w volume :=
  (integrable_abs_pow_mul_exp_neg_sqrt one_pos 0).mono' hw_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (hw_pos t).le, pow_zero, one_mul, neg_one_mul]
      exact (hw_le t).trans (min_le_right _ _))

private lemma continuous_integral_norm_translate_add {w : ℝ → ℝ} (hw_int : Integrable w volume) :
    Continuous (fun u : ℝ ↦ ∫ x : ℝ, ‖w (x + u) - w x‖) := by
  have heq : (fun u : ℝ ↦ ∫ x : ℝ, ‖w (x + u) - w x‖) =
      fun u ↦ ∫ x : ℝ, ‖w (x - (-u)) - w (x - 0)‖ := by
    funext u; simp only [sub_neg_eq_add, sub_zero]
  rw [heq]; exact (hw_int.continuous_integral_norm_translate_sub 0).comp continuous_neg

private lemma integral_norm_translate_add_le {w : ℝ → ℝ} (hw_int : Integrable w volume) (u : ℝ) :
    ∫ x : ℝ, ‖w (x + u) - w x‖ ≤ 2 * ∫ x : ℝ, ‖w x‖ := by
  have h1 : Integrable (fun x : ℝ ↦ ‖w (x + u)‖) volume := (hw_int.comp_add_right u).norm
  calc ∫ x : ℝ, ‖w (x + u) - w x‖
      ≤ ∫ x : ℝ, (‖w (x + u)‖ + ‖w x‖) := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (h1.add hw_int.norm)
          (Filter.Eventually.of_forall fun x ↦ norm_sub_le (w (x + u)) (w x))
    _ = (∫ x : ℝ, ‖w (x + u)‖) + ∫ x : ℝ, ‖w x‖ := integral_add h1 hw_int.norm
    _ = 2 * ∫ x : ℝ, ‖w x‖ := by rw [integral_add_right_eq_self (fun x ↦ ‖w x‖) u]; ring

private lemma integrable_poissonKernelRight_mul_translate_diff {w : ℝ → ℝ}
    (hw_int : Integrable w volume) {y : ℝ} (hy : 0 < y) :
    Integrable (fun u : ℝ ↦ Real.poissonKernelRight y u * ∫ x : ℝ, ‖w (x + u) - w x‖)
      volume := by
  refine ((Real.integrable_poissonKernelRight hy).const_mul (2 * ∫ x : ℝ, ‖w x‖)).mono'
    ((Real.continuous_poissonKernelRight hy.ne').mul
      (continuous_integral_norm_translate_add hw_int)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  have hnn1 := Real.poissonKernelRight_nonneg hy.le u
  have hnn2 : 0 ≤ ∫ x : ℝ, ‖w (x + u) - w x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2), mul_comm (2 * ∫ x : ℝ, ‖w x‖)]
  exact mul_le_mul_of_nonneg_left (integral_norm_translate_add_le hw_int u) hnn1

private lemma tendsto_poissonKernelRight_mul_translate_diff {w : ℝ → ℝ}
    (hw_int : Integrable w volume) :
    Tendsto (fun y : ℝ ↦
        ∫ u : ℝ, Real.poissonKernelRight y u * (∫ x : ℝ, ‖w (x + u) - w x‖))
      (𝓝[>] 0) (𝓝 0) := by
  let Φ : ℝ → ℝ := fun u ↦ ∫ x : ℝ, ‖w (x + u) - w x‖
  have hΦ_tend : Tendsto Φ (𝓝 0) (𝓝 0) := by
    have heq : Φ = fun u ↦ ∫ x : ℝ, ‖w (x - (-u)) - w (x - 0)‖ := by
      funext u; dsimp [Φ]; simp only [sub_neg_eq_add, sub_zero]
    rw [heq]
    exact hw_int.tendsto_integral_norm_translate_sub
      ((continuous_neg.tendsto (0 : ℝ)).trans (by rw [neg_zero]))
  have hΦ_nn : ∀ u, 0 ≤ Φ u := fun u ↦ integral_nonneg fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_Φ⟩ := Metric.mem_nhds_iff.mp
    (Metric.tendsto_nhds.mp hΦ_tend (ε / 2) (half_pos hε))
  let M : ℝ := (2 * ∫ x : ℝ, ‖w x‖) * ((1 + δ ^ 2) / δ ^ 2) / Real.pi
  let Iinv : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ ∫ x : ℝ, ‖w x‖ := integral_nonneg fun _ ↦ norm_nonneg _; positivity
  have hIinv_nn : 0 ≤ Iinv := integral_nonneg fun _ ↦ by positivity
  let y₀ : ℝ := ε / (2 * (M * Iinv + 1))
  refine ⟨y₀, by positivity, fun {y} hy_mem hy_dist ↦ ?_⟩
  have hy : 0 < y := hy_mem
  have hy_lt : y < y₀ := by simpa only [Real.dist_eq, sub_zero, abs_of_pos hy] using hy_dist
  have hint_main := integrable_poissonKernelRight_mul_translate_diff hw_int hy
  let s : Set ℝ := Set.Ioo (-δ) δ
  have hsplit := (integral_add_compl (measurableSet_Ioo (a := -δ) (b := δ)) hint_main).symm
  have h1 : ∫ u in s, Real.poissonKernelRight y u * Φ u ≤ ε / 2 := by
    have hpt : ∀ u ∈ s,
        Real.poissonKernelRight y u * Φ u ≤ Real.poissonKernelRight y u * (ε / 2) :=
      fun u hu ↦ by
        have hu' : -δ < u ∧ u < δ := hu
        have hlt : dist (Φ u) 0 < ε / 2 :=
          hδ_Φ (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hu')
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΦ_nn u)] at hlt
        exact mul_le_mul_of_nonneg_left hlt.le (Real.poissonKernelRight_nonneg hy.le _)
    have hle := setIntegral_mono_on hint_main.integrableOn
      ((Real.integrable_poissonKernelRight hy).mul_const (ε / 2)).integrableOn
      measurableSet_Ioo hpt
    have htot := setIntegral_le_integral (Real.integrable_poissonKernelRight hy)
      (Filter.Eventually.of_forall fun _ ↦ Real.poissonKernelRight_nonneg hy.le _) (s := s)
    rw [integral_mul_const] at hle; rw [Real.integral_poissonKernelRight hy] at htot; nlinarith
  have h2 : ∫ u in sᶜ, Real.poissonKernelRight y u * Φ u < ε / 2 := by
    have hpt : ∀ u ∈ sᶜ,
        Real.poissonKernelRight y u * Φ u ≤ (y * M) * (1 + u ^ 2)⁻¹ := fun u hu ↦ by
      have hδ_le : δ ≤ |u| := by
        rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu
        rcases hu with h | h
        · have hneg : δ ≤ -u := by linarith
          exact hneg.trans (neg_le_abs u)
        · exact h.trans (le_abs_self u)
      have hdu : δ ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith [hδ, hδ_le]
      have hker : Real.poissonKernelRight y u ≤
          (y * ((1 + δ ^ 2) / δ ^ 2) / Real.pi) * (1 + u ^ 2)⁻¹ := by
        rw [Real.poissonKernelRight_apply, ← div_eq_mul_inv, div_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h1u : 1 + u ^ 2 ≤ (1 + δ ^ 2) / δ ^ 2 * (y ^ 2 + u ^ 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg y, hdu]
        calc y * (Real.pi * (1 + u ^ 2))
            ≤ y * (Real.pi * ((1 + δ ^ 2) / δ ^ 2 * (y ^ 2 + u ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1u Real.pi_pos.le) hy.le
          _ = y * ((1 + δ ^ 2) / δ ^ 2) * (Real.pi * (y ^ 2 + u ^ 2)) := by ring
      calc Real.poissonKernelRight y u * Φ u
          ≤ ((y * ((1 + δ ^ 2) / δ ^ 2) / Real.pi) * (1 + u ^ 2)⁻¹) *
              (2 * ∫ x : ℝ, ‖w x‖) := mul_le_mul hker
              (integral_norm_translate_add_le hw_int u) (hΦ_nn u) (by positivity)
        _ = (y * M) * (1 + u ^ 2)⁻¹ := by dsimp [M]; ring
    have hle := (setIntegral_mono_on hint_main.integrableOn
      (integrable_inv_one_add_sq.const_mul (y * M)).integrableOn
        measurableSet_Ioo.compl hpt).trans
      (setIntegral_le_integral (integrable_inv_one_add_sq.const_mul (y * M))
        (Filter.Eventually.of_forall fun _ ↦ by positivity) (s := sᶜ))
    have hdiv : y₀ * (M * Iinv + 1) = ε / 2 := by
      dsimp [y₀]; field_simp [(by positivity : 0 < M * Iinv + 1).ne']
    have hfin : (y * M) * Iinv < ε / 2 := by
      have := mul_lt_mul_of_pos_right hy_lt (by positivity : 0 < M * Iinv + 1)
      nlinarith [hy, hM_nn, hIinv_nn]
    rw [integral_const_mul] at hle; exact hle.trans_lt hfin
  have hnn : 0 ≤ ∫ u : ℝ, Real.poissonKernelRight y u * Φ u :=
    integral_nonneg fun u ↦ mul_nonneg (Real.poissonKernelRight_nonneg hy.le _) (hΦ_nn u)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hsplit]; linarith

private lemma setIntegral_norm_halfPlaneOuter_le_add_poisson_diff {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    (hw_int : Integrable w volume) {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_fin : volume E < ∞) {y : ℝ} (hy : 0 < y) :
    ∫ x in E, ‖halfPlaneOuter w (x + y * Complex.I)‖ ≤
      (∫ x in E, w x) +
        ∫ u : ℝ, Real.poissonKernelRight y u * (∫ x : ℝ, ‖w (x + u) - w x‖) := by
  let ψ : ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hψ_meas : Measurable ψ := measurable_one.indicator hE_meas
  let F : ℝ → ℝ → ℝ := fun x u ↦ ψ x * (Real.poissonKernelRight y u * w (x + u))
  have hF_strong : StronglyMeasurable (Function.uncurry F) :=
    ((hψ_meas.comp measurable_fst).mul
      (((Real.continuous_poissonKernelRight hy.ne').measurable.comp
        measurable_snd).mul (hw_meas.comp measurable_add))).stronglyMeasurable
  have hF_bd : ∀ x u : ℝ, ‖F x u‖ ≤ Real.poissonKernelRight y u * w (x + u) := fun x u ↦ by
    have hnn := mul_nonneg (Real.poissonKernelRight_nonneg hy.le u) (hw_pos (x + u)).le
    by_cases hx : x ∈ E <;> simp [F, ψ, hx, Real.norm_of_nonneg hnn, hnn]
  have hFu_meas : ∀ u : ℝ,
      AEStronglyMeasurable (fun x : ℝ ↦ Function.uncurry F (x, u)) volume := fun u ↦
    (hF_strong.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff' hF_strong.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun u ↦ ((hw_int.comp_add_right u).const_mul
        (Real.poissonKernelRight y u)).mono' (hFu_meas u)
        (Filter.Eventually.of_forall fun x ↦ hF_bd x u), ?_⟩
    refine ((Real.integrable_poissonKernelRight hy).mul_const (∫ x : ℝ, w x)).mono'
      hF_strong.norm.integral_prod_left.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hw_int.comp_add_right u).const_mul (Real.poissonKernelRight y u))
      (Filter.Eventually.of_forall fun x ↦ hF_bd x u)
    rwa [integral_const_mul, integral_add_right_eq_self w u] at hmono
  have hLHS_int : IntegrableOn (fun x : ℝ ↦ ‖halfPlaneOuter w (x + y * Complex.I)‖) E volume := by
    simpa only [pow_zero, one_mul] using
      (integrable_pow_mul_halfPlaneOuter hw_pos hw_le hw_log 0 hy).norm.integrableOn
  have hRHS_int : IntegrableOn (fun x : ℝ ↦ ∫ u : ℝ, Real.poissonKernelRight y u * w (x + u))
      E volume := by
    have hG_strong : StronglyMeasurable
        (Function.uncurry (fun x u : ℝ ↦ Real.poissonKernelRight y u * w (x + u))) :=
      (((Real.continuous_poissonKernelRight hy.ne').measurable.comp measurable_snd).mul
        (hw_meas.comp measurable_add)).stronglyMeasurable
    refine (integrableOn_const hE_fin.ne (C := (1 : ℝ))).mono'
      hG_strong.integral_prod_right.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun u ↦
      mul_nonneg (Real.poissonKernelRight_nonneg hy.le u) (hw_pos _).le)]
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun u ↦
        mul_nonneg (Real.poissonKernelRight_nonneg hy.le u) (hw_pos (x + u)).le)
      (Real.integrable_poissonKernelRight hy) (Filter.Eventually.of_forall fun u ↦
        mul_le_of_le_one_right (Real.poissonKernelRight_nonneg hy.le u)
          ((hw_le (x + u)).trans (min_le_left _ _)))).trans_eq
      (Real.integral_poissonKernelRight hy)
  have hstep1 : ∫ x in E, ‖halfPlaneOuter w (x + y * Complex.I)‖ ≤ ∫ x : ℝ, ∫ u : ℝ, F x u := by
    have hmono := setIntegral_mono_on hLHS_int hRHS_int hE_meas fun x _ ↦ by
      refine (norm_halfPlaneOuter_le_poissonKernelRight hw_meas hw_pos hw_le
        hw_log x hy).trans_eq ?_
      refine (integral_add_right_eq_self
        (fun t ↦ Real.poissonKernelRight y (t - x) * w t) x).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_))
      dsimp only; rw [add_sub_cancel_right, add_comm u x]
    refine hmono.trans_eq ?_
    have hFu : ∀ x : ℝ, (∫ u : ℝ, F x u) =
        E.indicator (fun t ↦ ∫ u : ℝ, Real.poissonKernelRight y u * w (t + u)) x := fun x ↦ by
      dsimp [F]; rw [integral_const_mul]; by_cases hx : x ∈ E <;> simp [ψ, hx]
    simp_rw [hFu]; rw [integral_indicator hE_meas]
  refine hstep1.trans ?_
  rw [integral_integral_swap hF_int]
  have hu_le : ∀ u : ℝ, (∫ x : ℝ, F x u) ≤
      Real.poissonKernelRight y u * ((∫ x in E, w x) + ∫ x : ℝ, ‖w (x + u) - w x‖) := fun u ↦ by
    have h1 : ∫ x : ℝ, F x u = Real.poissonKernelRight y u * ∫ x in E, w (x + u) := by
      have : (fun x : ℝ ↦ F x u) =
          E.indicator (fun x ↦ Real.poissonKernelRight y u * w (x + u)) := by
        funext x; by_cases hx : x ∈ E <;> simp [ψ, F, hx]
      rw [this, integral_indicator hE_meas, integral_const_mul]
    rw [h1]; refine mul_le_mul_of_nonneg_left ?_ (Real.poissonKernelRight_nonneg hy.le _)
    have hdiff_int : Integrable (fun x : ℝ ↦ ‖w (x + u) - w x‖) volume :=
      ((hw_int.comp_add_right u).sub hw_int).norm
    have hmono := setIntegral_mono_on (hw_int.comp_add_right u).integrableOn
      (hw_int.integrableOn.add hdiff_int.integrableOn) hE_meas fun x _ ↦ by
        have h := norm_le_norm_add_norm_sub' (w (x + u)) (w x)
        rwa [Real.norm_of_nonneg (hw_pos _).le, Real.norm_of_nonneg (hw_pos _).le] at h
    simp only [Pi.add_apply] at hmono
    rw [integral_add hw_int.integrableOn hdiff_int.integrableOn] at hmono
    have hfull := setIntegral_le_integral hdiff_int
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (s := E)
    linarith
  have hΦ_int := integrable_poissonKernelRight_mul_translate_diff hw_int hy
  have hRHS_tot : Integrable (fun u : ℝ ↦
      Real.poissonKernelRight y u * ((∫ x in E, w x) + ∫ x : ℝ, ‖w (x + u) - w x‖)) volume :=
    (((Real.integrable_poissonKernelRight hy).mul_const (∫ x in E, w x)).add hΦ_int).congr
      (Filter.Eventually.of_forall fun u ↦ by dsimp; ring)
  calc ∫ u : ℝ, ∫ x : ℝ, F x u
      ≤ ∫ u : ℝ, Real.poissonKernelRight y u *
          ((∫ x in E, w x) + ∫ x : ℝ, ‖w (x + u) - w x‖) :=
        integral_mono hF_int.integral_prod_right hRHS_tot hu_le
    _ = (∫ x in E, w x) +
          ∫ u : ℝ, Real.poissonKernelRight y u * (∫ x : ℝ, ‖w (x + u) - w x‖) := by
        simp_rw [mul_add]
        rw [integral_add ((Real.integrable_poissonKernelRight hy).mul_const _) hΦ_int,
          integral_mul_const, Real.integral_poissonKernelRight hy, one_mul]

private lemma tendsto_integral_mul_of_weak_L2
    {x : ℕ → Lp ℂ 2 volume} {f_Lp : Lp ℂ 2 volume}
    (hweak : ∀ z : Lp ℂ 2 volume, Tendsto (fun k ↦ inner ℂ z (x k)) atTop (𝓝 (inner ℂ z f_Lp)))
    {g : ℕ → ℝ → ℂ} (hg_mem : ∀ k, MemLp (g k) 2 volume)
    (hx_eq : ∀ k, x k = (hg_mem k).toLp (g k))
    {φ : ℝ → ℂ} (hφ_mem : MemLp φ 2 volume) :
    Tendsto (fun k ↦ ∫ t : ℝ, φ t * g k t) atTop (𝓝 (∫ t : ℝ, φ t * f_Lp t)) := by
  let ψ : ℝ → ℂ := fun t ↦ starRingEnd ℂ (φ t)
  have hψ_mem : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hφ_mem.aestronglyMeasurable)]
    simpa [ψ] using (memLp_two_iff_integrable_sq_norm hφ_mem.aestronglyMeasurable).1 hφ_mem
  let z : Lp ℂ 2 volume := hψ_mem.toLp ψ
  have hinner_k : ∀ k : ℕ, inner ℂ z (x k) = ∫ t : ℝ, φ t * g k t := fun k ↦ by
    rw [hx_eq k, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp, (hg_mem k).coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply]; simp [ψ, mul_comm]
  have hinner_f : inner ℂ z f_Lp = ∫ t : ℝ, φ t * f_Lp t := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp] with t ht1
    rw [ht1, RCLike.inner_apply]; simp [ψ, mul_comm]
  simpa only [hinner_k, hinner_f] using hweak z

private lemma inv_add_I_mul_memLp (s : ℝ) (hs : s ≠ 0) :
    MemLp (fun t : ℝ ↦ ((t : ℂ) + s * Complex.I)⁻¹) 2 volume := by
  have hcont : Continuous (fun t : ℝ ↦ ((t : ℂ) + s * Complex.I)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun t h ↦ hs (by simpa using congrArg Complex.im h)
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine (integrable_inv_one_add_sq.const_mul (s⁻¹ ^ 2 + 1)).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_inv, inv_pow, Complex.sq_norm,
    show Complex.normSq ((t : ℂ) + s * Complex.I) = t ^ 2 + s ^ 2 from by
      simp [Complex.normSq_apply]; ring,
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hmul : s⁻¹ ^ 2 * s ^ 2 = 1 := by field_simp [hs]
  have hdiff : (s⁻¹ ^ 2 + 1) * (t ^ 2 + s ^ 2) - (1 + t ^ 2) = s⁻¹ ^ 2 * t ^ 2 + s ^ 2 := by
    rw [add_mul, mul_add, mul_add, hmul]; ring
  nlinarith [sq_nonneg (s⁻¹ * t), sq_nonneg s]

private lemma norm_inv_add_I_mul_diff_le (t y s : ℝ) (hy : 0 ≤ y)
    (h1 : (1 / 2 : ℝ) ≤ |y + s|) (h2 : (1 : ℝ) ≤ |s|) :
    ‖((t : ℂ) + y * Complex.I + s * Complex.I)⁻¹ - ((t : ℂ) + s * Complex.I)⁻¹‖ ≤ 2 * y := by
  have hne1 : (t : ℂ) + y * Complex.I + s * Complex.I ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, Complex.zero_im] at him
    rw [him, abs_zero] at h1; linarith
  have hne2 : (t : ℂ) + s * Complex.I ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, Complex.zero_im] at him
    rw [him, abs_zero] at h2; linarith
  rw [show ((t : ℂ) + y * Complex.I + s * Complex.I)⁻¹ - ((t : ℂ) + s * Complex.I)⁻¹ =
    -(y * Complex.I) / (((t : ℂ) + y * Complex.I + s * Complex.I) * ((t : ℂ) + s * Complex.I))
    from by rw [inv_sub_inv hne1 hne2]; ring,
    norm_div, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg hy, norm_mul]
  have hden1 : (1 / 2 : ℝ) ≤ ‖(t : ℂ) + y * Complex.I + s * Complex.I‖ := by
    have ha := Complex.abs_im_le_norm ((t : ℂ) + y * Complex.I + s * Complex.I)
    have hb : ((t : ℂ) + y * Complex.I + s * Complex.I).im = y + s := by simp
    linarith [hb ▸ ha]
  have hden2 : (1 : ℝ) ≤ ‖(t : ℂ) + s * Complex.I‖ := by
    have ha := Complex.abs_im_le_norm ((t : ℂ) + s * Complex.I)
    have hb : ((t : ℂ) + s * Complex.I).im = s := by simp
    linarith [hb ▸ ha]
  have hmul : (1 / 2 : ℝ) ≤ ‖(t : ℂ) + y * Complex.I + s * Complex.I‖ *
      ‖(t : ℂ) + s * Complex.I‖ := by nlinarith
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Boundary value theorem for `halfPlaneOuter w`: extracts a measurable `L²` boundary limit `f`
of `t ↦ halfPlaneOuter w (t + y * I)` as `y → 0⁺` satisfying `‖f t‖ ≤ w t` a.e., vanishing
polynomial moments of all orders `n : ℕ`, and the Cauchy integral identities at `I`. -/
theorem exists_boundary_halfPlaneOuter {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume) :
    ∃ f : ℝ → ℂ,
      AEStronglyMeasurable f volume ∧
      (∀ᵐ t ∂volume, ‖f t‖ ≤ w t) ∧
      (∀ n : ℕ, Integrable (fun t : ℝ ↦ (t : ℂ) ^ n * f t) volume ∧
        ∫ t : ℝ, (t : ℂ) ^ n * f t = 0) ∧
      Integrable (fun t : ℝ ↦ f t / ((t : ℂ) - Complex.I)) volume ∧
      ∫ t : ℝ, f t / ((t : ℂ) - Complex.I) =
        2 * Real.pi * Complex.I * halfPlaneOuter w Complex.I ∧
      Integrable (fun t : ℝ ↦ f t / ((t : ℂ) ^ 2 + 1)) volume ∧
      ∫ t : ℝ, f t / ((t : ℂ) ^ 2 + 1) = Real.pi * halfPlaneOuter w Complex.I := by
  let c : ℝ := (4 * Real.sqrt 2 * Real.pi)⁻¹
  have hc : 0 < c := by positivity
  let y_seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3)⁻¹
  have hy_mem : ∀ k : ℕ, y_seq k ∈ Set.Ioo (0 : ℝ) (1 / 2) := fun k ↦ ⟨by positivity, by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  let g : ℕ → ℝ → ℂ := fun k t ↦ halfPlaneOuter w (t + y_seq k * Complex.I)
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦
    (differentiableOn_halfPlaneOuter hw_log).continuousOn.comp_continuous (by fun_prop)
      fun t ↦ by simpa using (hy_mem k).1
  have h2c_int : Integrable (fun t : ℝ ↦ Real.exp (-(2 * c) * Real.sqrt |t|)) volume := by
    simpa using integrable_abs_pow_mul_exp_neg_sqrt (by positivity : 0 < 2 * c) 0
  have hg_bd : ∀ k t, ‖g k t‖ ≤ Real.exp (-c * Real.sqrt |t|) := fun k t ↦
    (norm_halfPlaneOuter_le_exp_neg_sqrt hw_pos hw_le hw_log (x := t) (hy_mem k).1).trans
      (Real.exp_le_exp.mpr (by
        nlinarith [hc, Real.sqrt_le_sqrt (by linarith [(hy_mem k).1] : |t| ≤ |t| + y_seq k)]))
  have hsq_le : ∀ k t, ‖g k t‖ ^ 2 ≤ Real.exp (-(2 * c) * Real.sqrt |t|) := fun k t ↦ by
    calc ‖g k t‖ ^ 2 ≤ (Real.exp (-c * Real.sqrt |t|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hg_bd k t) 2
      _ = Real.exp (-(2 * c) * Real.sqrt |t|) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hg_mem : ∀ k : ℕ, MemLp (g k) 2 volume := fun k ↦ by
    rw [memLp_two_iff_integrable_sq_norm (hg_cont k).aestronglyMeasurable]
    exact h2c_int.mono' ((hg_cont k).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le k t)
  let x : ℕ → Lp ℂ 2 volume := fun k ↦ (hg_mem k).toLp (g k)
  let B : ℝ := ∫ t : ℝ, Real.exp (-(2 * c) * Real.sqrt |t|)
  have hx_bd : ∀ k : ℕ, ‖x k‖ ≤ Real.sqrt B := fun k ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (x k), MeasureTheory.L2.inner_def]
    have hsq_int :=
      (memLp_two_iff_integrable_sq_norm (hg_cont k).aestronglyMeasurable).1 (hg_mem k)
    have hcongr : ∫ t : ℝ, inner ℂ ((x k) t) ((x k) t) = ∫ t : ℝ, ((‖g k t‖ ^ 2 : ℝ) : ℂ) :=
      integral_congr_ae ((hg_mem k).coeFn_toLp.mono fun t ht ↦ by
        dsimp only [x]
        rw [ht, inner_self_eq_norm_sq_to_K]; push_cast; rfl)
    have hre : Complex.reCLM (∫ t : ℝ, ((‖g k t‖ ^ 2 : ℝ) : ℂ)) = ∫ t : ℝ, ‖g k t‖ ^ 2 := by
      change Complex.reCLM (∫ t : ℝ, Complex.ofRealCLM (‖g k t‖ ^ 2)) = _
      rw [← Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hsq_int)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; norm_cast)
    rw [hcongr]; change Complex.reCLM _ ≤ B; rw [hre]
    exact integral_mono hsq_int h2c_int (hsq_le k)
  obtain ⟨f_Lp, σ, _, hσ_mono, hweak⟩ := Complex.exists_weak_tendsto_subseq_hilbert hx_bd
  let f : ℝ → ℂ := f_Lp
  have hf_meas : AEStronglyMeasurable f volume := Lp.aestronglyMeasurable f_Lp
  have hf_meas_full : Measurable f := (Lp.stronglyMeasurable f_Lp).measurable
  have hw_int : Integrable w volume := integrable_weight_of_le_exp_neg_sqrt hw_meas hw_pos hw_le
  have hy_tend : Tendsto (fun k : ℕ ↦ y_seq (σ k)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop).atTop_add tendsto_const_nhds),
      Filter.Eventually.of_forall fun k ↦ (hy_mem (σ k)).1⟩
  have hy_zero : Tendsto (fun k : ℕ ↦ y_seq (σ k)) atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp hy_tend).1
  have hf_le_w : ∀ᵐ t ∂volume, ‖f t‖ ≤ w t := by
    let bad : Set ℝ := {t : ℝ | w t < ‖f t‖}
    have hbad_meas : MeasurableSet bad := measurableSet_lt hw_meas hf_meas_full.norm
    have hN_zero : ∀ N : ℕ, volume (Set.Icc (-(N : ℝ)) N ∩ bad) = 0 := fun N ↦ by
      let E : Set ℝ := Set.Icc (-(N : ℝ)) N ∩ bad
      have hE_meas : MeasurableSet E := measurableSet_Icc.inter hbad_meas
      have hE_fin : volume E < ∞ :=
        (measure_mono Set.inter_subset_left).trans_lt (by simp [Real.volume_Icc])
      let φ : ℝ → ℂ := E.indicator (fun t ↦ starRingEnd ℂ (f t / (‖f t‖ : ℂ)))
      have hφ_meas : AEStronglyMeasurable φ volume :=
        ((Complex.continuous_conj.measurable.comp (hf_meas_full.div
          (Complex.continuous_ofReal.measurable.comp
            hf_meas_full.norm))).aestronglyMeasurable.indicator hE_meas)
      have hφ_bd : ∀ t ∈ E, ‖φ t‖ = 1 := fun t ht ↦ by
        have hpos : 0 < ‖f t‖ := lt_trans (hw_pos t) ht.2
        simp only [φ, Set.indicator_of_mem ht, Complex.norm_conj, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, div_self hpos.ne']
      have hφ_mem : MemLp φ 2 volume := by
        rw [memLp_two_iff_integrable_sq_norm hφ_meas]
        refine ((integrable_indicator_iff hE_meas).2
          (integrableOn_const (C := (1 : ℝ)) hE_fin.ne)).mono'
          (hφ_meas.norm.pow 2) (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases ht : t ∈ E
        · rw [Set.indicator_of_mem ht, hφ_bd t ht, one_pow]
        · simp [φ, ht]
      have hf_int_E : IntegrableOn (fun t : ℝ ↦ ‖f t‖) E volume := by
        have hf2 := (memLp_two_iff_integrable_sq_norm hf_meas).1 (Lp.memLp f_Lp)
        refine ((integrableOn_const (C := (1 : ℝ)) hE_fin.ne).add hf2.integrableOn).mono'
          hf_meas.norm.restrict (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]; change ‖f t‖ ≤ 1 + ‖f t‖ ^ 2
        nlinarith [sq_nonneg (‖f t‖ - 1 / 2)]
      have hφ_f_eq : ∫ t : ℝ, φ t * f t = ((∫ t in E, ‖f t‖ : ℝ) : ℂ) := by
        have hpt : (fun t : ℝ ↦ φ t * f t) = E.indicator (fun t ↦ (‖f t‖ : ℂ)) := by
          funext t; by_cases ht : t ∈ E
          · have hpos : 0 < ‖f t‖ := lt_trans (hw_pos t) ht.2
            simp only [φ, Set.indicator_of_mem ht, map_div₀, Complex.conj_ofReal]
            rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (f t)) (f t), Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
            push_cast; field_simp [hpos.ne']
          · simp [φ, ht]
        rw [hpt, integral_indicator hE_meas]
        exact Complex.ofRealCLM.integral_comp_comm hf_int_E
      have hlim_norm : Tendsto (fun k : ℕ ↦ ‖∫ t : ℝ, φ t * g (σ k) t‖) atTop
          (𝓝 (∫ t in E, ‖f t‖)) := by
        have h := (tendsto_integral_mul_of_weak_L2 hweak (fun k ↦ hg_mem (σ k)) (fun _ ↦ rfl)
          hφ_mem).norm
        rwa [hφ_f_eq, Complex.norm_real,
          Real.norm_of_nonneg (setIntegral_nonneg hE_meas fun _ _ ↦ norm_nonneg _)] at h
      have hint_le : ∫ t in E, ‖f t‖ ≤ ∫ t in E, w t := by
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        have h1 : ∀ᶠ k in atTop, (∫ t in E, ‖f t‖) - ε / 2 < ‖∫ t : ℝ, φ t * g (σ k) t‖ :=
          (Metric.tendsto_nhds.mp hlim_norm (ε / 2) (half_pos hε)).mono fun k hk ↦ by
            rw [Real.dist_eq, abs_lt] at hk; linarith
        have h2 : ∀ᶠ k in atTop, ∫ t : ℝ, Real.poissonKernelRight (y_seq (σ k)) t *
            (∫ x : ℝ, ‖w (x + t) - w x‖) < ε / 2 :=
          (Metric.tendsto_nhds.mp ((tendsto_poissonKernelRight_mul_translate_diff hw_int).comp
            hy_tend) (ε / 2) (half_pos hε)).mono fun k hk ↦ by
              have hnn : 0 ≤ ∫ u : ℝ, Real.poissonKernelRight (y_seq (σ k)) u *
                  (∫ x : ℝ, ‖w (x + u) - w x‖) :=
                integral_nonneg fun u ↦ mul_nonneg
                  (Real.poissonKernelRight_nonneg (hy_mem (σ k)).1.le _)
                  (integral_nonneg fun _ ↦ norm_nonneg _)
              dsimp only [Function.comp_apply] at hk
              rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk
        obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
        have hbd_k : ‖∫ t : ℝ, φ t * g (σ k) t‖ ≤ ∫ t in E, ‖g (σ k) t‖ := by
          refine (norm_integral_le_integral_norm _).trans ?_
          have heq : (fun t : ℝ ↦ ‖φ t * g (σ k) t‖) = E.indicator (fun t ↦ ‖g (σ k) t‖) := by
            funext t; by_cases ht : t ∈ E
            · simp only [Set.indicator_of_mem ht, norm_mul, hφ_bd t ht, one_mul]
            · simp [φ, ht]
          rw [heq, integral_indicator hE_meas]
        have hpois := setIntegral_norm_halfPlaneOuter_le_add_poisson_diff hw_meas hw_pos hw_le
          hw_log hw_int hE_meas hE_fin (hy_mem (σ k)).1
        dsimp [g] at hbd_k; linarith
      have hdiff_le : ∫ t in E, (‖f t‖ - w t) ≤ 0 := by
        rw [integral_sub hf_int_E hw_int.integrableOn]; linarith
      by_contra hpos
      have hint_sub : IntegrableOn (fun t ↦ ‖f t‖ - w t) E volume :=
        hf_int_E.sub hw_int.integrableOn
      have hsub : E ⊆ Function.support fun t ↦ ‖f t‖ - w t := fun t ht ↦ by
        dsimp only [E] at ht; exact sub_ne_zero.mpr ht.2.ne'
      have hlt_pos : 0 < ∫ t in E, (‖f t‖ - w t) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem hE_meas fun t ht ↦ by
            dsimp only [E] at ht; exact sub_nonneg.mpr ht.2.le)
          hint_sub,
          Set.inter_eq_right.mpr hsub]
        exact pos_iff_ne_zero.mpr hpos
      linarith
    have hunion : bad = ⋃ N : ℕ, Set.Icc (-(N : ℝ)) N ∩ bad := by
      ext t; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      refine ⟨fun ht ↦ ?_, fun ⟨_, h⟩ ↦ h.2⟩
      obtain ⟨N, hN⟩ := exists_nat_ge |t|
      exact ⟨N, ⟨⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩, ht⟩⟩
    rw [ae_iff, show {t : ℝ | ¬‖f t‖ ≤ w t} = bad from by ext t; simp [bad], hunion]
    exact measure_iUnion_null hN_zero
  have hf_mom : ∀ n : ℕ, Integrable (fun t : ℝ ↦ (t : ℂ) ^ n * f t) volume ∧
      ∫ t : ℝ, (t : ℂ) ^ n * f t = 0 := fun n ↦ by
    let M : ℝ → ℝ := fun t ↦ |t| ^ n * Real.exp (-(min c 1) * Real.sqrt |t|)
    have hM_int : Integrable M volume := integrable_abs_pow_mul_exp_neg_sqrt (lt_min hc one_pos) n
    have hf_dom : ∀ᵐ (t : ℝ) ∂volume, ‖(t : ℂ) ^ n * f t‖ ≤ M t := by
      filter_upwards [hf_le_w] with t ht
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hexp : Real.exp (-Real.sqrt |t|) ≤ Real.exp (-(min c 1) * Real.sqrt |t|) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_right c 1, Real.sqrt_nonneg |t|])
      exact mul_le_mul_of_nonneg_left (ht.trans (((hw_le t).trans (min_le_right _ _)).trans hexp))
        (by positivity)
    have hf_int : Integrable (fun t : ℝ ↦ (t : ℂ) ^ n * f t) volume :=
      hM_int.mono' ((continuous_ofReal.pow n).aestronglyMeasurable.mul hf_meas) hf_dom
    refine ⟨hf_int, ?_⟩
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (norm_nonneg _)
    have hM_trunc : Tendsto (fun N : ℕ ↦ ∫ t : ℝ, (Set.Icc (-(N : ℝ)) N).indicator M t)
        atTop (𝓝 (∫ t : ℝ, M t)) := by
      refine tendsto_integral_of_dominated_convergence M
        (fun N ↦ hM_int.aestronglyMeasurable.indicator measurableSet_Icc) hM_int
        (fun N ↦ Filter.Eventually.of_forall fun t ↦ ?_) (Filter.Eventually.of_forall fun t ↦ ?_)
      · by_cases ht : t ∈ Set.Icc (-(N : ℝ)) N <;>
          simp [ht, Real.norm_of_nonneg (show 0 ≤ M t by positivity), show 0 ≤ M t by positivity]
      · obtain ⟨N₀, hN₀⟩ := exists_nat_ge |t|
        have hev : ∀ᶠ N : ℕ in atTop, M t = (Set.Icc (-(N : ℝ)) N).indicator M t :=
          Filter.eventually_atTop.2 ⟨N₀, fun N hN ↦ by
            have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN
            have ht_mem : t ∈ Set.Icc (-(N : ℝ)) N :=
              ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩
            exact (Set.indicator_of_mem ht_mem M).symm⟩
        exact tendsto_const_nhds.congr' hev
    have htail : Tendsto (fun N : ℕ ↦ ∫ t in (Set.Icc (-(N : ℝ)) N)ᶜ, M t) atTop (𝓝 0) := by
      have heq : ∀ N : ℕ, ∫ t in (Set.Icc (-(N : ℝ)) N)ᶜ, M t =
          (∫ t : ℝ, M t) - ∫ t : ℝ, (Set.Icc (-(N : ℝ)) N).indicator M t := fun N ↦ by
        rw [integral_indicator measurableSet_Icc,
          ← integral_add_compl measurableSet_Icc hM_int]
        ring
      simpa only [heq, sub_self] using (tendsto_const_nhds (x := ∫ t : ℝ, M t)).sub hM_trunc
    obtain ⟨N, hN_lt⟩ := (Metric.tendsto_nhds.mp htail (ε / 3) (by positivity)).exists
    have hN_tail : ∫ t in (Set.Icc (-(N : ℝ)) N)ᶜ, M t < ε / 3 := by
      have hnn : 0 ≤ ∫ t in (Set.Icc (-(N : ℝ)) N)ᶜ, M t :=
        setIntegral_nonneg (measurableSet_Icc (a := -(N : ℝ)) (b := N)).compl
          fun t _ ↦ by dsimp only [M]; positivity
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hN_lt
    let S : Set ℝ := Set.Icc (-(N : ℝ)) N
    have hS_fin : volume S < ∞ := by simp [S, Real.volume_Icc]
    let φN : ℝ → ℂ := S.indicator (fun t : ℝ ↦ (t : ℂ) ^ n)
    have hφN_mem : MemLp φN 2 volume := by
      have hm : AEStronglyMeasurable φN volume :=
        ((continuous_ofReal.pow n).aestronglyMeasurable).indicator measurableSet_Icc
      rw [memLp_two_iff_integrable_sq_norm hm]
      refine ((integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (C := ((N : ℝ) ^ n) ^ 2) hS_fin.ne)).mono' (hm.norm.pow 2)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases ht : t ∈ S
      · simp only [φN, Set.indicator_of_mem ht, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        rw [Set.indicator_of_mem ht]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) n) 2
      · simp only [φN, Set.indicator_of_notMem ht, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) t
    obtain ⟨k, hk_lt⟩ := (Metric.tendsto_nhds.mp (tendsto_integral_mul_of_weak_L2 hweak
      (fun k ↦ hg_mem (σ k)) (fun _ ↦ rfl) hφN_mem) (ε / 3) (by positivity)).exists
    have hweak_diff : ‖(∫ t : ℝ, φN t * f t) - ∫ t : ℝ, φN t * g (σ k) t‖ < ε / 3 := by
      dsimp [f]; simpa [dist_eq_norm, norm_sub_rev] using hk_lt
    have hgk_split : ∫ t : ℝ, φN t * g (σ k) t = -∫ t in Sᶜ, (t : ℂ) ^ n * g (σ k) t := by
      have h1 : (fun t : ℝ ↦ φN t * g (σ k) t) =
          S.indicator (fun t ↦ (t : ℂ) ^ n * g (σ k) t) := by
        funext t; by_cases ht : t ∈ S <;> simp [φN, ht]
      rw [h1, integral_indicator measurableSet_Icc]
      have h2 := integral_add_compl (measurableSet_Icc (a := -(N : ℝ)) (b := N))
        (integrable_pow_mul_halfPlaneOuter hw_pos hw_le hw_log n (hy_mem (σ k)).1)
      rw [integral_pow_mul_halfPlaneOuter_eq_zero hw_pos hw_le hw_log n (hy_mem (σ k)).1] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have hf_split : ∫ t : ℝ, (t : ℂ) ^ n * f t =
        (∫ t : ℝ, φN t * f t) + ∫ t in Sᶜ, (t : ℂ) ^ n * f t := by
      have h1 : (fun t : ℝ ↦ φN t * f t) = S.indicator (fun t ↦ (t : ℂ) ^ n * f t) := by
        funext t; by_cases ht : t ∈ S <;> simp [φN, ht]
      rw [h1, integral_indicator measurableSet_Icc, integral_add_compl measurableSet_Icc hf_int]
    have htail_f : ‖∫ t in Sᶜ, (t : ℂ) ^ n * f t‖ < ε / 3 :=
      (norm_integral_le_integral_norm _).trans_lt
        ((setIntegral_mono_ae_restrict hf_int.norm.integrableOn hM_int.integrableOn
          (ae_restrict_of_ae hf_dom)).trans_lt hN_tail)
    have htail_g : ‖∫ t in Sᶜ, (t : ℂ) ^ n * g (σ k) t‖ < ε / 3 := by
      have hint_g := integrable_pow_mul_halfPlaneOuter hw_pos hw_le hw_log n (hy_mem (σ k)).1
      have hS_compl_meas : MeasurableSet Sᶜ :=
        (measurableSet_Icc (a := -(N : ℝ)) (b := N)).compl
      have hmono := setIntegral_mono_on (s := Sᶜ) hint_g.norm.integrableOn
        hM_int.integrableOn hS_compl_meas fun t _ ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have hexp : Real.exp (-c * Real.sqrt |t|) ≤ Real.exp (-(min c 1) * Real.sqrt |t|) :=
            Real.exp_le_exp.mpr (by nlinarith [min_le_left c 1, Real.sqrt_nonneg |t|])
          exact mul_le_mul_of_nonneg_left ((hg_bd (σ k) t).trans hexp) (by positivity)
      exact (norm_integral_le_integral_norm _).trans_lt (hmono.trans_lt hN_tail)
    rw [show ∫ t : ℝ, (t : ℂ) ^ n * f t =
        ((∫ t : ℝ, φN t * f t) - ∫ t : ℝ, φN t * g (σ k) t) +
          (∫ t in Sᶜ, (t : ℂ) ^ n * f t) - ∫ t in Sᶜ, (t : ℂ) ^ n * g (σ k) t by
      rw [hf_split, hgk_split]; ring]
    calc ‖((∫ t : ℝ, φN t * f t) - ∫ t : ℝ, φN t * g (σ k) t) +
            (∫ t in Sᶜ, (t : ℂ) ^ n * f t) - ∫ t in Sᶜ, (t : ℂ) ^ n * g (σ k) t‖
        ≤ ‖((∫ t : ℝ, φN t * f t) - ∫ t : ℝ, φN t * g (σ k) t) +
            (∫ t in Sᶜ, (t : ℂ) ^ n * f t)‖ + ‖∫ t in Sᶜ, (t : ℂ) ^ n * g (σ k) t‖ :=
          norm_sub_le _ _
      _ ≤ ‖(∫ t : ℝ, φN t * f t) - ∫ t : ℝ, φN t * g (σ k) t‖ +
            ‖∫ t in Sᶜ, (t : ℂ) ^ n * f t‖ + ‖∫ t in Sᶜ, (t : ℂ) ^ n * g (σ k) t‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hweak_diff htail_f) htail_g
      _ = 0 + ε := by ring
  have hcauchy_aux : ∀ s : ℝ, |s| = 1 → (∀ k : ℕ, (1 / 2 : ℝ) ≤ |y_seq (σ k) + s|) →
      Integrable (fun t : ℝ ↦ f t / ((t : ℂ) + s * Complex.I)) volume ∧
      Tendsto (fun k : ℕ ↦
          ∫ t : ℝ, g (σ k) t / ((t : ℂ) + y_seq (σ k) * Complex.I + s * Complex.I))
        atTop (𝓝 (∫ t : ℝ, f t / ((t : ℂ) + s * Complex.I))) := fun s hs hhalf ↦ by
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
    have hcont_den : Continuous (fun t : ℝ ↦ ((t : ℂ) + s * Complex.I)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun t h ↦ hs0 (by simpa using congrArg Complex.im h)
    have hf_int_s : Integrable (fun t : ℝ ↦ f t / ((t : ℂ) + s * Complex.I)) volume := by
      refine (integrable_abs_pow_mul_exp_neg_sqrt one_pos 0).mono'
        (by simp_rw [div_eq_mul_inv]; exact hf_meas.mul hcont_den.aestronglyMeasurable) ?_
      filter_upwards [hf_le_w] with t ht
      rw [norm_div, pow_zero, one_mul, neg_one_mul]
      have hden : (1 : ℝ) ≤ ‖(t : ℂ) + s * Complex.I‖ := by
        have ha := Complex.abs_im_le_norm ((t : ℂ) + s * Complex.I)
        have hb : ((t : ℂ) + s * Complex.I).im = s := by simp
        linarith [hb ▸ ha]
      exact (div_le_self (norm_nonneg _) hden).trans
        (ht.trans ((hw_le t).trans (min_le_right _ _)))
    refine ⟨hf_int_s, ?_⟩
    have hlim_weak : Tendsto (fun k : ℕ ↦ ∫ t : ℝ, g (σ k) t / ((t : ℂ) + s * Complex.I))
        atTop (𝓝 (∫ t : ℝ, f t / ((t : ℂ) + s * Complex.I))) := by
      simpa only [div_eq_mul_inv, mul_comm (g _ _), mul_comm (f _)] using
        tendsto_integral_mul_of_weak_L2 hweak (fun k ↦ hg_mem (σ k)) (fun _ ↦ rfl)
          (inv_add_I_mul_memLp s hs0)
    have hc_int : Integrable (fun t : ℝ ↦ Real.exp (-c * Real.sqrt |t|)) volume := by
      simpa using integrable_abs_pow_mul_exp_neg_sqrt hc 0
    have hdiff_zero : Tendsto (fun k : ℕ ↦
        (∫ t : ℝ, g (σ k) t / ((t : ℂ) + y_seq (σ k) * Complex.I + s * Complex.I)) -
          ∫ t : ℝ, g (σ k) t / ((t : ℂ) + s * Complex.I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa only [mul_zero] using
          hy_zero.const_mul (2 * ∫ t : ℝ, Real.exp (-c * Real.sqrt |t|)))
      have hint1 : Integrable (fun t : ℝ ↦ g (σ k) t /
          ((t : ℂ) + y_seq (σ k) * Complex.I + s * Complex.I)) volume := by
        have h := integrable_halfPlaneOuter_div_add_I_mul hw_pos hw_le hw_log (hy_mem (σ k)).1
          (by norm_num : (0 : ℝ) < 1 / 2) (hhalf k)
        refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [g]; congr 1; push_cast; ring
      have hint2 : Integrable (fun t : ℝ ↦ g (σ k) t / ((t : ℂ) + s * Complex.I)) volume :=
        integrable_halfPlaneOuter_div_add_I_mul hw_pos hw_le hw_log (hy_mem (σ k)).1 one_pos
          (by linarith [hs])
      rw [← integral_sub hint1 hint2]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ t : ℝ,
          ‖g (σ k) t / ((t : ℂ) + y_seq (σ k) * Complex.I + s * Complex.I) -
            g (σ k) t / ((t : ℂ) + s * Complex.I)‖ ≤
          (2 * y_seq (σ k)) * Real.exp (-c * Real.sqrt |t|) := fun t ↦ by
        have hsub : g (σ k) t / ((t : ℂ) + y_seq (σ k) * Complex.I + s * Complex.I) -
            g (σ k) t / ((t : ℂ) + s * Complex.I) =
            g (σ k) t * (((t : ℂ) + y_seq (σ k) * Complex.I + s * Complex.I)⁻¹ -
              ((t : ℂ) + s * Complex.I)⁻¹) := by ring
        rw [hsub, norm_mul, mul_comm (2 * y_seq (σ k))]
        exact mul_le_mul (hg_bd (σ k) t) (norm_inv_add_I_mul_diff_le t (y_seq (σ k)) s
          (hy_mem (σ k)).1.le (hhalf k) (by linarith [hs])) (norm_nonneg _) (Real.exp_pos _).le
      have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hc_int.const_mul (2 * y_seq (σ k))) (Filter.Eventually.of_forall hpt)
      refine hle.trans_eq ?_; rw [integral_const_mul]; ring
    simpa only [add_sub_cancel, add_zero] using hlim_weak.add hdiff_zero
  obtain ⟨hf_sub_int, hlim_sub⟩ := hcauchy_aux (-1) (by norm_num) fun k ↦ by
    have hlt := (hy_mem (σ k)).2; have hpos := (hy_mem (σ k)).1
    rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨hf_add_int, hlim_add⟩ := hcauchy_aux 1 (by norm_num) fun k ↦ by
    have hpos := (hy_mem (σ k)).1; rw [abs_of_pos (by linarith)]; linarith
  have hf_sub_eq : ∫ t : ℝ, f t / ((t : ℂ) - Complex.I) =
      2 * Real.pi * Complex.I * halfPlaneOuter w Complex.I := by
    have hconst : (fun k : ℕ ↦ ∫ t : ℝ, g (σ k) t /
        ((t : ℂ) + y_seq (σ k) * Complex.I + (-1 : ℝ) * Complex.I)) =
        fun _ ↦ 2 * Real.pi * Complex.I * halfPlaneOuter w Complex.I := funext fun k ↦
      (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, g, ← sub_eq_add_neg,
          add_sub_assoc])).trans
        (integral_halfPlaneOuter_div_sub_I hw_pos hw_le hw_log (hy_mem (σ k)))
    have hlim' : Tendsto (fun _ : ℕ ↦ 2 * Real.pi * Complex.I * halfPlaneOuter w Complex.I)
        atTop (𝓝 (∫ t : ℝ, f t / ((t : ℂ) - Complex.I))) := by
      rw [← hconst]
      simpa only [ofReal_neg, ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg] using hlim_sub
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  have hf_add_eq : ∫ t : ℝ, f t / ((t : ℂ) + Complex.I) = 0 := by
    have hconst : (fun k : ℕ ↦ ∫ t : ℝ, g (σ k) t /
        ((t : ℂ) + y_seq (σ k) * Complex.I + (1 : ℝ) * Complex.I)) = fun _ ↦ 0 := funext fun k ↦
      (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        simp only [ofReal_one, one_mul, g, add_assoc])).trans
        (integral_halfPlaneOuter_div_add_I_eq_zero hw_pos hw_le hw_log (hy_mem (σ k)).1)
    have hlim' : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop
        (𝓝 (∫ t : ℝ, f t / ((t : ℂ) + Complex.I))) := by
      rw [← hconst]; simpa only [ofReal_one, one_mul] using hlim_add
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  have hf_sq_decomp : (fun t : ℝ ↦ f t / ((t : ℂ) ^ 2 + 1)) = fun t : ℝ ↦
      (2 * Complex.I)⁻¹ * (f t / ((t : ℂ) - Complex.I) - f t / ((t : ℂ) + Complex.I)) := by
    funext t
    have hne1 : (t : ℂ) - Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h; simp at him
    have hne2 : (t : ℂ) + Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h; simp at him
    have hsq : (t : ℂ) ^ 2 + 1 = ((t : ℂ) - Complex.I) * ((t : ℂ) + Complex.I) := by
      calc (t : ℂ) ^ 2 + 1 = (t : ℂ) ^ 2 - Complex.I ^ 2 := by rw [Complex.I_sq]; ring
        _ = _ := by ring
    rw [hsq]; field_simp [hne1, hne2, Complex.I_ne_zero]; ring
  have hf_sub_int' : Integrable (fun t : ℝ ↦ f t / ((t : ℂ) - Complex.I)) volume := by
    simpa only [ofReal_neg, ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg] using hf_sub_int
  have hf_add_int' : Integrable (fun t : ℝ ↦ f t / ((t : ℂ) + Complex.I)) volume := by
    simpa only [ofReal_one, one_mul] using hf_add_int
  have hf_sq_int : Integrable (fun t : ℝ ↦ f t / ((t : ℂ) ^ 2 + 1)) volume := by
    rw [hf_sq_decomp]; exact (hf_sub_int'.sub hf_add_int').const_mul _
  have hf_sq_eq : ∫ t : ℝ, f t / ((t : ℂ) ^ 2 + 1) = Real.pi * halfPlaneOuter w Complex.I := by
    rw [hf_sq_decomp, integral_const_mul, integral_sub hf_sub_int' hf_add_int', hf_sub_eq,
      hf_add_eq, sub_zero]
    field_simp [Complex.I_ne_zero]
  exact ⟨f, hf_meas, hf_le_w, hf_mom, hf_sub_int', hf_sub_eq, hf_sq_int, hf_sq_eq⟩

/-- Existence of a real-valued measurable moment annihilator `g : ℝ → ℝ` dominated everywhere by
a Krein log-integrable weight `w`, with `0 < ∫ t, g t / (1 + t ^ 2)`. -/
theorem exists_real_annihilator_of_log_integrable {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume) :
    ∃ g : ℝ → ℝ,
      Measurable g ∧
      (∀ t, |g t| ≤ w t) ∧
      (∀ n : ℕ, Integrable (fun t : ℝ ↦ t ^ n * g t) volume ∧ ∫ t : ℝ, t ^ n * g t = 0) ∧
      Integrable (fun t : ℝ ↦ g t / (1 + t ^ 2)) volume ∧
      0 < ∫ t : ℝ, g t / (1 + t ^ 2) := by
  obtain ⟨f, hf_meas, hf_le, hf_mom, _, _, hf_sq_int, hf_sq_eq⟩ :=
    exists_boundary_halfPlaneOuter hw_meas hw_pos hw_le hw_log
  let F : ℂ := halfPlaneOuter w Complex.I
  have hF_norm_pos : 0 < ‖F‖ := norm_pos_iff.mpr (halfPlaneOuter_ne_zero w Complex.I)
  let c₀ : ℂ := starRingEnd ℂ F / (‖F‖ : ℂ)
  have hc₀_norm : ‖c₀‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hF_norm_pos.le,
      div_self hF_norm_pos.ne']
  let f₀ : ℝ → ℂ := hf_meas.mk f
  have hf₀_meas : Measurable f₀ := hf_meas.stronglyMeasurable_mk.measurable
  have hf_ae : f =ᵐ[volume] f₀ := hf_meas.ae_eq_mk
  let g₀ : ℝ → ℝ := fun t ↦ (c₀ * f₀ t).re
  have hg₀_meas : Measurable g₀ :=
    Complex.continuous_re.measurable.comp (measurable_const.mul hf₀_meas)
  let g : ℝ → ℝ := fun t ↦ if |g₀ t| ≤ w t then g₀ t else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hg₀_meas) hw_meas)
      hg₀_meas measurable_const
  have hg_le : ∀ t, |g t| ≤ w t := fun t ↦ by
    dsimp [g]
    split_ifs with h
    · exact h
    · simpa [abs_zero] using (hw_pos t).le
  have hg_ae : g =ᵐ[volume] g₀ := by
    filter_upwards [hf_le, hf_ae] with t ht hft
    have hbd : |g₀ t| ≤ w t := calc
      |g₀ t| ≤ ‖c₀ * f₀ t‖ := Complex.abs_re_le_norm _
      _ = ‖c₀‖ * ‖f₀ t‖ := norm_mul _ _
      _ = ‖f t‖ := by rw [hc₀_norm, one_mul, hft]
      _ ≤ w t := ht
    simp [g, hbd]
  have hg_mom : ∀ n : ℕ, Integrable (fun t : ℝ ↦ t ^ n * g t) volume ∧
      ∫ t : ℝ, t ^ n * g t = 0 := fun n ↦ by
    have hf₀_n : Integrable (fun t : ℝ ↦ c₀ * ((t : ℂ) ^ n * f₀ t)) volume :=
      ((hf_mom n).1.congr (hf_ae.mono fun t hft ↦ by simp [hft])).const_mul c₀
    have hcongr : (fun t : ℝ ↦ t ^ n * g t) =ᵐ[volume]
        fun t : ℝ ↦ Complex.reCLM (c₀ * ((t : ℂ) ^ n * f₀ t)) := by
      filter_upwards [hg_ae] with t hgt
      rw [hgt]; dsimp [g₀]
      rw [← mul_assoc, mul_comm c₀ ((t : ℂ) ^ n), mul_assoc,
        show (t : ℂ) ^ n = ((t ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    refine ⟨(Complex.reCLM.integrable_comp hf₀_n).congr hcongr.symm, ?_⟩
    rw [integral_congr_ae hcongr, Complex.reCLM.integral_comp_comm hf₀_n,
      show ∫ t : ℝ, c₀ * ((t : ℂ) ^ n * f₀ t) = c₀ * ∫ t : ℝ, (t : ℂ) ^ n * f t by
        rw [integral_const_mul]; congr 1
        exact integral_congr_ae (hf_ae.mono fun t hft ↦ by simp [hft]),
      (hf_mom n).2, mul_zero, Complex.reCLM_apply, Complex.zero_re]
  have hg_sq_congr : (fun t : ℝ ↦ g t / (1 + t ^ 2)) =ᵐ[volume]
      fun t : ℝ ↦ Complex.reCLM (c₀ * (f₀ t / ((t : ℂ) ^ 2 + 1))) := by
    filter_upwards [hg_ae] with t hgt
    rw [hgt]; dsimp [g₀]
    rw [show c₀ * (f₀ t / ((t : ℂ) ^ 2 + 1)) = ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ * (c₀ * f₀ t) by
      push_cast; rw [add_comm (1 : ℂ) ((t : ℂ) ^ 2)]; ring,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul]; ring
  have hf_sq_int₀ : Integrable (fun t : ℝ ↦ c₀ * (f₀ t / ((t : ℂ) ^ 2 + 1))) volume :=
    (hf_sq_int.congr (hf_ae.mono fun t hft ↦ by simp [hft])).const_mul c₀
  refine ⟨g, hg_meas, hg_le, hg_mom,
    (Complex.reCLM.integrable_comp hf_sq_int₀).congr hg_sq_congr.symm, ?_⟩
  rw [integral_congr_ae hg_sq_congr, Complex.reCLM.integral_comp_comm hf_sq_int₀,
    show ∫ t : ℝ, c₀ * (f₀ t / ((t : ℂ) ^ 2 + 1)) = c₀ * ∫ t : ℝ, f t / ((t : ℂ) ^ 2 + 1) by
      rw [integral_const_mul]; congr 1
      exact integral_congr_ae (hf_ae.mono fun t hft ↦ by simp [hft]),
    hf_sq_eq]
  have hprod : c₀ * ((Real.pi : ℂ) * F) = ((Real.pi * ‖F‖ : ℝ) : ℂ) := by
    calc c₀ * ((Real.pi : ℂ) * F)
        = ((Real.pi : ℂ) * (F * starRingEnd ℂ F)) / (‖F‖ : ℂ) := by dsimp [c₀]; ring
      _ = ((Real.pi : ℂ) * ((‖F‖ ^ 2 : ℝ) : ℂ)) / (‖F‖ : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ((Real.pi * ‖F‖ : ℝ) : ℂ) := by push_cast; field_simp [hF_norm_pos.ne']
  rw [Complex.reCLM_apply, hprod, Complex.ofReal_re]
  exact mul_pos Real.pi_pos hF_norm_pos

/-- Existence of an even real-valued measurable moment annihilator `g : ℝ → ℝ` dominated
everywhere by an even Krein log-integrable weight `w`, with `0 < ∫ t, g t / (1 + t ^ 2)`. -/
theorem exists_even_real_annihilator_of_even_weight {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    (hw_even : ∀ t, w (-t) = w t) :
    ∃ g : ℝ → ℝ,
      Measurable g ∧
      (∀ t, g (-t) = g t) ∧
      (∀ t, |g t| ≤ w t) ∧
      (∀ n : ℕ, Integrable (fun t : ℝ ↦ t ^ n * g t) volume ∧ ∫ t : ℝ, t ^ n * g t = 0) ∧
      Integrable (fun t : ℝ ↦ g t / (1 + t ^ 2)) volume ∧
      0 < ∫ t : ℝ, g t / (1 + t ^ 2) := by
  obtain ⟨g₀, hg₀_meas, hg₀_le, hg₀_mom, hg₀_sq_int, hg₀_sq_pos⟩ :=
    exists_real_annihilator_of_log_integrable hw_meas hw_pos hw_le hw_log
  let g : ℝ → ℝ := fun t ↦ (g₀ t + g₀ (-t)) / 2
  have hg_le : ∀ t, |g t| ≤ w t := fun t ↦ by
    have h1 := hg₀_le t
    have h2 : |g₀ (-t)| ≤ w t := by simpa only [hw_even t] using hg₀_le (-t)
    dsimp [g]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith [abs_add_le (g₀ t) (g₀ (-t))]
  have hg_mom : ∀ n : ℕ, Integrable (fun t : ℝ ↦ t ^ n * g t) volume ∧
      ∫ t : ℝ, t ^ n * g t = 0 := fun n ↦ by
    have hpow_eq : (fun t : ℝ ↦ t ^ n * g₀ (-t)) =
        fun t : ℝ ↦ (-1 : ℝ) ^ n * ((-t) ^ n * g₀ (-t)) := funext fun t ↦ by
      rw [← mul_assoc, ← mul_pow]; simp
    have hneg_int : Integrable (fun t : ℝ ↦ t ^ n * g₀ (-t)) volume := by
      rw [hpow_eq]; exact ((hg₀_mom n).1.comp_neg).const_mul ((-1 : ℝ) ^ n)
    have hdecomp : (fun t : ℝ ↦ t ^ n * g t) =
        fun t : ℝ ↦ (t ^ n * g₀ t + t ^ n * g₀ (-t)) / 2 := funext fun t ↦ by dsimp [g]; ring
    rw [hdecomp]
    refine ⟨((hg₀_mom n).1.add hneg_int).div_const 2, ?_⟩
    rw [integral_div, integral_add (hg₀_mom n).1 hneg_int, (hg₀_mom n).2, hpow_eq,
      integral_const_mul, integral_neg_eq_self (fun u ↦ u ^ n * g₀ u), (hg₀_mom n).2]
    norm_num
  have hneg_sq_eq_fun : (fun t : ℝ ↦ g₀ (-t) / (1 + t ^ 2)) =
      fun t : ℝ ↦ g₀ (-t) / (1 + (-t) ^ 2) := funext fun t ↦ by simp
  have hneg_sq_int : Integrable (fun t : ℝ ↦ g₀ (-t) / (1 + t ^ 2)) volume := by
    rw [hneg_sq_eq_fun]; exact hg₀_sq_int.comp_neg
  have hsq_decomp : (fun t : ℝ ↦ g t / (1 + t ^ 2)) =
      fun t : ℝ ↦ (g₀ t / (1 + t ^ 2) + g₀ (-t) / (1 + t ^ 2)) / 2 :=
    funext fun t ↦ by dsimp [g]; ring
  refine ⟨g, (hg₀_meas.add (hg₀_meas.comp measurable_neg)).div_const 2,
    fun t ↦ by dsimp [g]; simp only [neg_neg, add_comm], hg_le, hg_mom,
    by rw [hsq_decomp]; exact (hg₀_sq_int.add hneg_sq_int).div_const 2, by
    rw [hsq_decomp, integral_div, integral_add hg₀_sq_int hneg_sq_int, hneg_sq_eq_fun,
      integral_neg_eq_self (fun u : ℝ ↦ g₀ u / (1 + u ^ 2))]; linarith⟩

end BoundaryValueAndAnnihilators

end ProbabilityTheory
