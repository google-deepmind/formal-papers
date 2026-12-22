/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Variable-Coefficient Inhomogeneous Differential Grönwall Inequalities

This module establishes variable-coefficient inhomogeneous differential Grönwall inequalities on
compact real intervals `[t₀, t₁]` under both classical interior-differentiable and
absolutely-continuous almost-everywhere assumptions, without requiring integrability of `u'`,
together with nontrivial positive and sharpness witnesses:

1. **Interior-differentiable inhomogeneous differential Grönwall**: if `u` is continuous on
   `[t₀, t₁]`, `a` and `b` are continuous on `(t₀, t₁)` and interval integrable on `[t₀, t₁]`,
   and `HasDerivAt u (u' t) t` with `u' t ≤ a t * u t + b t` for every `t ∈ (t₀, t₁)`, then for
   all `t ∈ [t₀, t₁]`,
   `u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) + ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s`.
   Specializations cover the right endpoint `t = t₁`, `deriv u`, homogeneous `b = 0`, and constant
   rate `a ≡ c`.
2. **Absolutely continuous almost-everywhere differential Grönwall**: if `u` is
   `AbsolutelyContinuousOnInterval u t₀ t₁`, `a` and `b` are merely `IntervalIntegrable` on
   `[t₀, t₁]` (no continuity required), and `u' t ≤ a t * u t + b t` a.e. on `(t₀, t₁)`, then
   the same variation-of-constants inequality holds on `[t₀, t₁]`, yielding homogeneous `b = 0`,
   zero-uniqueness (`u t₀ = 0`, `0 ≤ u`, `u' ≤ a * u` a.e. implies `u ≡ 0` on `[t₀, t₁]`), and
   automatic `deriv u` corollaries via `AbsolutelyContinuousOnInterval.ae_differentiableAt`.
3. **Positive and sharpness witnesses**: a signed-rate, signed-forcing, signed-solution equality
   witness on `[-1, 1]`; a negative-rate exponential decay witness; a piecewise-linear AC witness
   with discontinuous forcing; and a sharpness counterexample on `[0, 1]` (`u t = Real.sinh t`,
   `a ≡ 1`, `b s = Real.exp (-s)`) showing that replacing the backward kernel
   `exp (∫ r in s..t, a r)` by the initial-anchored kernel `exp (∫ r in t₀..s, a r)` fails.

## Main declarations

* `ODE.le_mul_exp_add_integral_of_hasDerivAt_le_mul_add`,
  `ODE.le_mul_exp_add_integral_of_hasDerivAt_le_mul_add_right`,
  `ODE.le_mul_exp_add_integral_of_deriv_le_mul_add`,
  `ODE.le_mul_exp_integral_of_hasDerivAt_le_mul`,
  `ODE.le_mul_exp_sub_add_integral_of_hasDerivAt_le_const_mul_add`,
  `ODE.le_mul_exp_sub_of_hasDerivAt_le_const_mul`: interior-differentiable variable-coefficient
  and constant-rate differential Grönwall inequalities.
* `ODE.le_mul_exp_add_integral_of_ae_hasDerivAt_le_mul_add`,
  `ODE.le_mul_exp_add_integral_of_ae_hasDerivAt_le_mul_add_right`,
  `ODE.le_mul_exp_integral_of_ae_hasDerivAt_le_mul`,
  `ODE.eq_zero_on_Icc_of_ae_hasDerivAt_le_mul`,
  `ODE.le_mul_exp_add_integral_of_ae_deriv_le_mul_add`,
  `ODE.le_mul_exp_integral_of_ae_deriv_le_mul`,
  `ODE.eq_zero_on_Icc_of_ae_deriv_le_mul`: absolutely continuous almost-everywhere differential
  Grönwall inequalities and zero-uniqueness corollaries.
* `ODE.exists_signed_hasDerivAt_eq_mul_add_equality_witness`,
  `ODE.exists_neg_rate_exp_decay_witness`,
  `ODE.exists_ac_discontinuous_coeff_equality_witness`,
  `ODE.exists_hasDerivAt_eq_mul_add_strictly_exceeding_initial_kernel`: signed equality,
  exponential decay, discontinuous-forcing AC, and initial-kernel failure witnesses.

## References

* N. A. Larkin, *Global Regular Solutions for the Multi-dimensional Kuramoto-Sivashinsky
  Equation posed on Smooth Domains*, arXiv:2203.14739 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### Local integrating-factor helpers -/

section Helpers

private lemma hasDerivAt_primitive_Ioo_of_intervalIntegrable {t₀ t₁ s : ℝ} (ht : t₀ ≤ t₁)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo t₀ t₁)) (hgInt : IntervalIntegrable g volume t₀ t₁)
    (hs : s ∈ Ioo t₀ t₁) :
    HasDerivAt (fun r ↦ ∫ τ in t₀..r, g τ) (g s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (hgInt.mono_set (uIcc_subset_uIcc_left (by
      simpa only [uIcc_of_le ht] using Ioo_subset_Icc_self hs)))
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hg s hs)
    (hg.continuousAt (isOpen_Ioo.mem_nhds hs))

private lemma mul_exp_integral_bound {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u a b : ℝ → ℝ}
    (haInt : IntervalIntegrable a volume t₀ t₁) {t : ℝ} (hmem : t ∈ Icc t₀ t₁)
    (hle : u t * Real.exp (-(∫ s in t₀..t, a s)) ≤
      u t₀ + ∫ s in t₀..t, Real.exp (-(∫ r in t₀..s, a r)) * b s) :
    u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) +
      ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s := by
  let A : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, a s
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (A t)).le
  have hlhs : Real.exp (A t) * (u t * Real.exp (-A t)) = u t := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hrhs_int : Real.exp (A t) * ∫ s in t₀..t, Real.exp (-A s) * b s =
      ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have ht_u : t ∈ uIcc t₀ t₁ := uIcc_of_le ht ▸ hmem
    have hs_u : s ∈ uIcc t₀ t₁ := uIcc_subset_uIcc left_mem_uIcc ht_u hs
    have hsub : A t - A s = ∫ r in s..t, a r :=
      intervalIntegral.integral_interval_sub_left
        (haInt.mono_set (uIcc_subset_uIcc_left ht_u))
        (haInt.mono_set (uIcc_subset_uIcc_left hs_u))
    rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, hsub]
  rw [hlhs, mul_add, hrhs_int, mul_comm (Real.exp (A t)) (u t₀)] at hmul
  exact hmul

end Helpers

/-! ### 1. Interior-differentiable inhomogeneous differential Grönwall inequalities -/

section ClassicalVariableGronwall

/-- **Interior-differentiable inhomogeneous differential Grönwall inequality.**
If `u` is continuous on `[t₀, t₁]`, `a` and `b` are continuous on `(t₀, t₁)` and interval
integrable on `[t₀, t₁]`, and `u' t ≤ a t * u t + b t` with `HasDerivAt u (u' t) t` on
`(t₀, t₁)`, then for every `t ∈ [t₀, t₁]`,
`u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) + ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s`.
Integrability of `u'` is not required. -/
theorem le_mul_exp_add_integral_of_hasDerivAt_le_mul_add
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u u' a b : ℝ → ℝ}
    (hu : ContinuousOn u (Icc t₀ t₁))
    (ha : ContinuousOn a (Ioo t₀ t₁))
    (hb : ContinuousOn b (Ioo t₀ t₁))
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hbInt : IntervalIntegrable b volume t₀ t₁)
    (hu' : ∀ t ∈ Ioo t₀ t₁, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Ioo t₀ t₁, u' t ≤ a t * u t + b t) :
    ∀ t ∈ Icc t₀ t₁,
      u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) +
        ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s := by
  let A : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, a s
  have hA_cont : ContinuousOn A (Icc t₀ t₁) := by
    simpa only [A, uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' haInt left_mem_uIcc
  have hexp_cont : ContinuousOn (fun r ↦ Real.exp (-A r)) (Icc t₀ t₁) :=
    Real.continuous_exp.comp_continuousOn hA_cont.neg
  have hA_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt A (a s) s :=
    fun s hs ↦ hasDerivAt_primitive_Ioo_of_intervalIntegrable ht ha haInt hs
  let g : ℝ → ℝ := fun r ↦ Real.exp (-A r) * b r
  have hg_int : IntervalIntegrable g volume t₀ t₁ :=
    hbInt.continuousOn_mul (by rwa [uIcc_of_le ht])
  have hg_cont : ContinuousOn g (Ioo t₀ t₁) :=
    (hexp_cont.mono Ioo_subset_Icc_self).mul hb
  let B : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, g s
  have hB_cont : ContinuousOn B (Icc t₀ t₁) := by
    simpa only [B, uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  have hB_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt B (g s) s :=
    fun s hs ↦ hasDerivAt_primitive_Ioo_of_intervalIntegrable ht hg_cont hg_int hs
  let G : ℝ → ℝ := fun r ↦ u r * Real.exp (-A r) - B r
  have hG_cont : ContinuousOn G (Icc t₀ t₁) := (hu.mul hexp_cont).sub hB_cont
  have hG_anti : AntitoneOn G (Icc t₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) hG_cont
      (f' := fun s ↦ (u' s - a s * u s - b s) * Real.exp (-A s)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact ((((hu' s hs).mul (hA_deriv s hs).neg.exp).sub
        (hB_deriv s hs)).congr_deriv (by dsimp [g]; ring)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq s hs]) (Real.exp_pos _).le
  intro t hmem
  have hGt : G t ≤ G t₀ := hG_anti (left_mem_Icc.mpr ht) hmem hmem.1
  simp only [G, A, B, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
    sub_zero] at hGt
  exact mul_exp_integral_bound ht haInt hmem (by linarith)

/-- **Right-endpoint specialization of `ODE.le_mul_exp_add_integral_of_hasDerivAt_le_mul_add`.** -/
theorem le_mul_exp_add_integral_of_hasDerivAt_le_mul_add_right
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u u' a b : ℝ → ℝ}
    (hu : ContinuousOn u (Icc t₀ t₁))
    (ha : ContinuousOn a (Ioo t₀ t₁))
    (hb : ContinuousOn b (Ioo t₀ t₁))
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hbInt : IntervalIntegrable b volume t₀ t₁)
    (hu' : ∀ t ∈ Ioo t₀ t₁, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Ioo t₀ t₁, u' t ≤ a t * u t + b t) :
    u t₁ ≤ u t₀ * Real.exp (∫ s in t₀..t₁, a s) +
      ∫ s in t₀..t₁, Real.exp (∫ r in s..t₁, a r) * b s :=
  le_mul_exp_add_integral_of_hasDerivAt_le_mul_add ht hu ha hb haInt hbInt hu' hineq
    t₁ (right_mem_Icc.mpr ht)

/-- **Interior-differentiable inhomogeneous differential Grönwall inequality (`deriv` form).** -/
theorem le_mul_exp_add_integral_of_deriv_le_mul_add
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u a b : ℝ → ℝ}
    (hu : ContinuousOn u (Icc t₀ t₁))
    (ha : ContinuousOn a (Ioo t₀ t₁))
    (hb : ContinuousOn b (Ioo t₀ t₁))
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hbInt : IntervalIntegrable b volume t₀ t₁)
    (hud : DifferentiableOn ℝ u (Ioo t₀ t₁))
    (hineq : ∀ t ∈ Ioo t₀ t₁, deriv u t ≤ a t * u t + b t) :
    ∀ t ∈ Icc t₀ t₁,
      u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) +
        ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s :=
  le_mul_exp_add_integral_of_hasDerivAt_le_mul_add ht hu ha hb haInt hbInt
    (fun _ hs ↦ (hud.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt) hineq

/-- **Homogeneous specialization of `ODE.le_mul_exp_add_integral_of_hasDerivAt_le_mul_add`.**
When `u' t ≤ a t * u t` on `(t₀, t₁)`, `u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s)` on
`[t₀, t₁]`. -/
theorem le_mul_exp_integral_of_hasDerivAt_le_mul
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u u' a : ℝ → ℝ}
    (hu : ContinuousOn u (Icc t₀ t₁))
    (ha : ContinuousOn a (Ioo t₀ t₁))
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hu' : ∀ t ∈ Ioo t₀ t₁, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Ioo t₀ t₁, u' t ≤ a t * u t) :
    ∀ t ∈ Icc t₀ t₁, u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) := fun t hmem ↦ by
  simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using
    le_mul_exp_add_integral_of_hasDerivAt_le_mul_add (b := fun _ ↦ 0) ht hu ha
      continuousOn_const haInt intervalIntegrable_const hu'
      (fun s hs ↦ by simpa only [add_zero] using hineq s hs) t hmem

/-- **Constant-rate inhomogeneous differential Grönwall inequality.**
For any `c : ℝ` (of either sign), if `u' t ≤ c * u t + b t` on `(t₀, t₁)`, then for all
`t ∈ [t₀, t₁]`,
`u t ≤ u t₀ * Real.exp (c * (t - t₀)) + ∫ s in t₀..t, Real.exp (c * (t - s)) * b s`. -/
theorem le_mul_exp_sub_add_integral_of_hasDerivAt_le_const_mul_add
    {t₀ t₁ c : ℝ} (ht : t₀ ≤ t₁) {u u' b : ℝ → ℝ}
    (hu : ContinuousOn u (Icc t₀ t₁))
    (hb : ContinuousOn b (Ioo t₀ t₁))
    (hbInt : IntervalIntegrable b volume t₀ t₁)
    (hu' : ∀ t ∈ Ioo t₀ t₁, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Ioo t₀ t₁, u' t ≤ c * u t + b t) :
    ∀ t ∈ Icc t₀ t₁,
      u t ≤ u t₀ * Real.exp (c * (t - t₀)) +
        ∫ s in t₀..t, Real.exp (c * (t - s)) * b s := fun t hmem ↦ by
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ c] using
    le_mul_exp_add_integral_of_hasDerivAt_le_mul_add (a := fun _ ↦ c) ht hu continuousOn_const
      hb intervalIntegrable_const hbInt hu' hineq t hmem

/-- **Constant-rate homogeneous exponential bound.**
For any `c : ℝ` (of either sign), if `u' t ≤ c * u t` on `(t₀, t₁)`, then
`u t ≤ u t₀ * Real.exp (c * (t - t₀))` for all `t ∈ [t₀, t₁]`. -/
theorem le_mul_exp_sub_of_hasDerivAt_le_const_mul
    {t₀ t₁ c : ℝ} (ht : t₀ ≤ t₁) {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Icc t₀ t₁))
    (hu' : ∀ t ∈ Ioo t₀ t₁, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Ioo t₀ t₁, u' t ≤ c * u t) :
    ∀ t ∈ Icc t₀ t₁, u t ≤ u t₀ * Real.exp (c * (t - t₀)) := fun t hmem ↦ by
  simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using
    le_mul_exp_sub_add_integral_of_hasDerivAt_le_const_mul_add (c := c) (b := fun _ ↦ 0) ht hu
      continuousOn_const intervalIntegrable_const hu'
      (fun s hs ↦ by simpa only [add_zero] using hineq s hs) t hmem

end ClassicalVariableGronwall

/-! ### 2. Absolutely continuous almost-everywhere differential Grönwall inequalities -/

section AbsolutelyContinuousVariableGronwall

/-- **Absolutely continuous inhomogeneous differential Grönwall inequality.**
If `u` is `AbsolutelyContinuousOnInterval u t₀ t₁`, `a` and `b` are interval integrable on
`[t₀, t₁]` (with no continuity assumptions), and `HasDerivAt u (u' t) t` with
`u' t ≤ a t * u t + b t` for almost every `t ∈ (t₀, t₁)`, then for every `t ∈ [t₀, t₁]`,
`u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) + ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s`. -/
theorem le_mul_exp_add_integral_of_ae_hasDerivAt_le_mul_add
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u u' a b : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u t₀ t₁)
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hbInt : IntervalIntegrable b volume t₀ t₁)
    (hu' : ∀ᵐ t, t ∈ Ioo t₀ t₁ → HasDerivAt u (u' t) t)
    (hineq : ∀ᵐ t, t ∈ Ioo t₀ t₁ → u' t ≤ a t * u t + b t) :
    ∀ t ∈ Icc t₀ t₁,
      u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) +
        ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s := by
  let A : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, a s
  have hA : AbsolutelyContinuousOnInterval A t₀ t₁ :=
    haInt.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hexpNeg : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-A s)) t₀ t₁ :=
    hA.neg.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hW_all : AbsolutelyContinuousOnInterval (fun s ↦ u s * Real.exp (-A s)) t₀ t₁ :=
    hu.mul hexpNeg
  have hrhs_int_all : IntervalIntegrable (fun s ↦ Real.exp (-A s) * b s) volume t₀ t₁ :=
    hbInt.continuousOn_mul hexpNeg.continuousOn
  intro t hmem
  have hsub_uIcc : uIcc t₀ t ⊆ uIcc t₀ t₁ :=
    uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht ▸ hmem)
  have hW_ac : AbsolutelyContinuousOnInterval (fun s ↦ u s * Real.exp (-A s)) t₀ t :=
    hW_all.mono hsub_uIcc
  let W' : ℝ → ℝ := fun s ↦ (u' s - a s * u s) * Real.exp (-A s)
  have hW' : ∀ᵐ s, s ∈ uIoc t₀ t → HasDerivAt (fun r ↦ u r * Real.exp (-A r)) (W' s) s := by
    filter_upwards [hu', haInt.ae_hasDerivAt_integral, Measure.ae_ne volume t]
      with s hus hsA hst hs_mem
    rw [uIoc_of_le hmem.1] at hs_mem
    have hs_oo : s ∈ Ioo t₀ t₁ := ⟨hs_mem.1, (lt_of_le_of_ne hs_mem.2 hst).trans_le hmem.2⟩
    have hs_uIcc : s ∈ uIcc t₀ t₁ := uIcc_of_le ht ▸ Ioo_subset_Icc_self hs_oo
    have hdA := hsA hs_uIcc t₀ left_mem_uIcc
    exact ((hus hs_oo).mul hdA.neg.exp).congr_deriv (by dsimp [W', A]; ring)
  have hW_int : IntervalIntegrable W' volume t₀ t :=
    hW_ac.intervalIntegrable_of_ae_hasDerivAt hW'
  have hW_ftc : ∫ s in t₀..t, W' s =
      u t * Real.exp (-A t) - u t₀ * Real.exp (-A t₀) :=
    hW_ac.integral_eq_sub_of_ae_hasDerivAt hW'
  have hrhs_int : IntervalIntegrable (fun s ↦ Real.exp (-A s) * b s) volume t₀ t :=
    hrhs_int_all.mono_set hsub_uIcc
  have hle_ae : W' ≤ᵐ[volume.restrict (Icc t₀ t)] (fun s ↦ Real.exp (-A s) * b s) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hineq, Measure.ae_ne volume t₀, Measure.ae_ne volume t]
      with s hs_ineq hst₀ hst hs_cc
    have hs_oo : s ∈ Ioo t₀ t₁ :=
      ⟨lt_of_le_of_ne hs_cc.1 hst₀.symm, (lt_of_le_of_ne hs_cc.2 hst).trans_le hmem.2⟩
    have hsub : u' s - a s * u s ≤ b s := by linarith [hs_ineq hs_oo]
    simpa [W', mul_comm (Real.exp (-A s))] using
      mul_le_mul_of_nonneg_right hsub (Real.exp_pos (-A s)).le
  have hint_mono := intervalIntegral.integral_mono_ae_restrict hmem.1 hW_int hrhs_int hle_ae
  simp only [A, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hW_ftc
  exact mul_exp_integral_bound ht haInt hmem (by linarith)

/-- **Right-endpoint specialization of `ODE.le_mul_exp_add_integral_of_ae_hasDerivAt_le_mul_add`.**
-/
theorem le_mul_exp_add_integral_of_ae_hasDerivAt_le_mul_add_right
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u u' a b : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u t₀ t₁)
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hbInt : IntervalIntegrable b volume t₀ t₁)
    (hu' : ∀ᵐ t, t ∈ Ioo t₀ t₁ → HasDerivAt u (u' t) t)
    (hineq : ∀ᵐ t, t ∈ Ioo t₀ t₁ → u' t ≤ a t * u t + b t) :
    u t₁ ≤ u t₀ * Real.exp (∫ s in t₀..t₁, a s) +
      ∫ s in t₀..t₁, Real.exp (∫ r in s..t₁, a r) * b s :=
  le_mul_exp_add_integral_of_ae_hasDerivAt_le_mul_add ht hu haInt hbInt hu' hineq
    t₁ (right_mem_Icc.mpr ht)

/-- **Homogeneous absolutely continuous differential Grönwall inequality.** -/
theorem le_mul_exp_integral_of_ae_hasDerivAt_le_mul
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u u' a : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u t₀ t₁)
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hu' : ∀ᵐ t, t ∈ Ioo t₀ t₁ → HasDerivAt u (u' t) t)
    (hineq : ∀ᵐ t, t ∈ Ioo t₀ t₁ → u' t ≤ a t * u t) :
    ∀ t ∈ Icc t₀ t₁, u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) := fun t hmem ↦ by
  simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using
    le_mul_exp_add_integral_of_ae_hasDerivAt_le_mul_add (b := fun _ ↦ 0) ht hu haInt
      intervalIntegrable_const hu'
      (hineq.mono fun s hs hs_oo ↦ by simpa only [add_zero] using hs hs_oo) t hmem

/-- **Zero-uniqueness for a nonnegative absolutely continuous function.**
If `u` is `AbsolutelyContinuousOnInterval u t₀ t₁`, nonnegative on `[t₀, t₁]`, `u t₀ = 0`, and
`u' ≤ a * u` a.e. on `(t₀, t₁)` with integrable `a`, then `u t = 0` for all `t ∈ [t₀, t₁]`. -/
theorem eq_zero_on_Icc_of_ae_hasDerivAt_le_mul
    {t₀ t₁ : ℝ} {u u' a : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u t₀ t₁)
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hu₀ : u t₀ = 0)
    (hunn : ∀ t ∈ Icc t₀ t₁, 0 ≤ u t)
    (hu' : ∀ᵐ t, t ∈ Ioo t₀ t₁ → HasDerivAt u (u' t) t)
    (hineq : ∀ᵐ t, t ∈ Ioo t₀ t₁ → u' t ≤ a t * u t) :
    ∀ t ∈ Icc t₀ t₁, u t = 0 := fun t hmem ↦ by
  have hle := le_mul_exp_integral_of_ae_hasDerivAt_le_mul (hmem.1.trans hmem.2)
    hu haInt hu' hineq t hmem
  rw [hu₀, zero_mul] at hle
  exact le_antisymm hle (hunn t hmem)

/-- **Absolutely continuous inhomogeneous differential Grönwall inequality (`deriv` form).**
Because an absolutely continuous function is differentiable a.e., no separate differentiability
hypothesis is needed. -/
theorem le_mul_exp_add_integral_of_ae_deriv_le_mul_add
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u a b : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u t₀ t₁)
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hbInt : IntervalIntegrable b volume t₀ t₁)
    (hineq : ∀ᵐ t, t ∈ Ioo t₀ t₁ → deriv u t ≤ a t * u t + b t) :
    ∀ t ∈ Icc t₀ t₁,
      u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) +
        ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s := by
  refine le_mul_exp_add_integral_of_ae_hasDerivAt_le_mul_add ht hu haInt hbInt ?_ hineq
  filter_upwards [hu.ae_differentiableAt] with s hds hs
  exact (hds (uIcc_of_le ht ▸ Ioo_subset_Icc_self hs)).hasDerivAt

/-- **Homogeneous absolutely continuous differential Grönwall inequality (`deriv` form).** -/
theorem le_mul_exp_integral_of_ae_deriv_le_mul
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u a : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u t₀ t₁)
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hineq : ∀ᵐ t, t ∈ Ioo t₀ t₁ → deriv u t ≤ a t * u t) :
    ∀ t ∈ Icc t₀ t₁, u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) := fun t hmem ↦ by
  simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using
    le_mul_exp_add_integral_of_ae_deriv_le_mul_add (b := fun _ ↦ 0) ht hu haInt
      intervalIntegrable_const
      (hineq.mono fun s hs hs_oo ↦ by simpa only [add_zero] using hs hs_oo) t hmem

/-- **Zero-uniqueness for a nonnegative absolutely continuous function (`deriv` form).** -/
theorem eq_zero_on_Icc_of_ae_deriv_le_mul
    {t₀ t₁ : ℝ} {u a : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u t₀ t₁)
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hu₀ : u t₀ = 0)
    (hunn : ∀ t ∈ Icc t₀ t₁, 0 ≤ u t)
    (hineq : ∀ᵐ t, t ∈ Ioo t₀ t₁ → deriv u t ≤ a t * u t) :
    ∀ t ∈ Icc t₀ t₁, u t = 0 := fun t hmem ↦ by
  have hle := le_mul_exp_integral_of_ae_deriv_le_mul (hmem.1.trans hmem.2)
    hu haInt hineq t hmem
  rw [hu₀, zero_mul] at hle
  exact le_antisymm hle (hunn t hmem)

end AbsolutelyContinuousVariableGronwall

/-! ### 3. Nontrivial positive and sharpness witnesses -/

section Witnesses

/-- **Signed-coefficient, signed-forcing, signed-solution equality witness.**
On `[-1, 1]`, setting `a t = -2 * t`, `b t = 2 * t * Real.exp (-t ^ 2)`, and
`u t = (t ^ 2 - 1 / 2) * Real.exp (-t ^ 2)`, all three functions change sign on `(-1, 1)`,
`HasDerivAt u (a t * u t + b t) t` holds for all `t`, and exact equality holds for every
`t ∈ [-1, 1]`. -/
theorem exists_signed_hasDerivAt_eq_mul_add_equality_witness :
    ∃ u a b : ℝ → ℝ,
      ContinuousOn u (Icc (-1) 1) ∧ ContinuousOn a (Icc (-1) 1) ∧
      ContinuousOn b (Icc (-1) 1) ∧
      0 < a (-1 / 2) ∧ a (1 / 2) < 0 ∧
      b (-1 / 2) < 0 ∧ 0 < b (1 / 2) ∧
      u 0 < 0 ∧ 0 < u 1 ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (a t * u t + b t) t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1,
        u t = u (-1) * Real.exp (∫ s in (-1 : ℝ)..t, a s) +
          ∫ s in (-1 : ℝ)..t, Real.exp (∫ r in s..t, a r) * b s) := by
  let a : ℝ → ℝ := fun t ↦ -2 * t
  let b : ℝ → ℝ := fun t ↦ 2 * t * Real.exp (-t ^ 2)
  let u : ℝ → ℝ := fun t ↦ (t ^ 2 - 1 / 2) * Real.exp (-t ^ 2)
  refine ⟨u, a, b, (Continuous.continuousOn (by fun_prop)),
    (Continuous.continuousOn (by fun_prop)), (Continuous.continuousOn (by fun_prop)),
    by dsimp [a]; norm_num, by dsimp [a]; norm_num,
    by dsimp [b]; exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _),
    by dsimp [b]; exact mul_pos (by norm_num) (Real.exp_pos _),
    by dsimp [u]; norm_num,
    by dsimp [u]; exact mul_pos (by norm_num) (Real.exp_pos _), ?_, ?_⟩
  · intro t _
    have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1 / 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const (1 / 2 : ℝ))
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Real.exp (-t ^ 2) * (-2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).fun_neg.exp).congr_deriv (by ring)
    exact (hpoly.mul hexp).congr_deriv (by dsimp [u, a, b]; ring)
  · intro t _
    have ha_int : ∀ c d : ℝ, (∫ r in c..d, a r) = c ^ 2 - d ^ 2 := fun c d ↦ by
      have hd : ∀ r ∈ uIcc c d, HasDerivAt (fun s : ℝ ↦ -s ^ 2) (a r) r := fun r _ ↦ by
        simpa [a] using ((hasDerivAt_pow 2 r).fun_neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
      ring
    have hu_init : u (-1) * Real.exp (∫ s in (-1 : ℝ)..t, a s) =
        (1 / 2) * Real.exp (-t ^ 2) := by
      rw [ha_int (-1) t]
      dsimp [u]
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have hint_eq : (∫ s in (-1 : ℝ)..t, Real.exp (∫ r in s..t, a r) * b s) =
        (t ^ 2 - 1) * Real.exp (-t ^ 2) := by
      have hcongr : (∫ s in (-1 : ℝ)..t, Real.exp (∫ r in s..t, a r) * b s) =
          ∫ s in (-1 : ℝ)..t, Real.exp (-t ^ 2) * (2 * s) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [ha_int s t]
        dsimp [b]
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
      have hd2 : ∀ s ∈ uIcc (-1 : ℝ) t,
          HasDerivAt (fun r : ℝ ↦ Real.exp (-t ^ 2) * r ^ 2) (Real.exp (-t ^ 2) * (2 * s)) s :=
        fun s _ ↦ by
          simpa using ((hasDerivAt_pow 2 s).const_mul (Real.exp (-t ^ 2))).congr_deriv (by ring)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
      ring
    rw [hu_init, hint_eq]
    dsimp [u]
    ring

/-- **Negative-rate exponential decay witness.**
For any `c > 0`, `t₀ < t₁`, and `u₀ > 0`, `u t = u₀ * Real.exp (-c * (t - t₀))` satisfies
`u' = -c * u`, reaches `u t = u₀ * Real.exp (-c * (t - t₀))` on `[t₀, t₁]`, and strictly decays
(`u t₁ < u₀`). -/
theorem exists_neg_rate_exp_decay_witness {c t₀ t₁ u₀ : ℝ}
    (hc : 0 < c) (ht : t₀ < t₁) (hu₀ : 0 < u₀) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Icc t₀ t₁) ∧
      (∀ t ∈ Ioo t₀ t₁, HasDerivAt u (-c * u t) t) ∧
      u t₀ = u₀ ∧
      (∀ t ∈ Icc t₀ t₁, u t = u₀ * Real.exp (-c * (t - t₀))) ∧
      u t₁ < u₀ := by
  let u : ℝ → ℝ := fun t ↦ u₀ * Real.exp (-c * (t - t₀))
  refine ⟨u, (Continuous.continuousOn (by fun_prop)), ?_,
    by simp [u], fun _ _ ↦ rfl, ?_⟩
  · intro t _
    have hd : HasDerivAt (fun s : ℝ ↦ -c * (s - t₀)) (-c) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-c)
    exact (hd.exp.const_mul u₀).congr_deriv (by dsimp [u]; ring)
  · have hexp : Real.exp (-c * (t₁ - t₀)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    dsimp [u]
    nlinarith

/-- **Absolutely continuous discontinuous-forcing witness.**
On `[0, 1]`, `u t = max (t - 1 / 2) 0` is Lipschitz (hence `AbsolutelyContinuousOnInterval`),
not differentiable at `1 / 2`, and solves `u' = b` a.e. for the discontinuous integrable forcing
`b t = if t < 1 / 2 then 0 else 1` (`a ≡ 0`), achieving exact equality at `t = 1`. -/
theorem exists_ac_discontinuous_coeff_equality_witness :
    ∃ u a b : ℝ → ℝ,
      AbsolutelyContinuousOnInterval u 0 1 ∧
      IntervalIntegrable a volume 0 1 ∧
      IntervalIntegrable b volume 0 1 ∧
      ¬ ContinuousOn b (Ioo 0 1) ∧
      ¬ DifferentiableAt ℝ u (1 / 2) ∧
      (∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt u (a t * u t + b t) t) ∧
      u 1 = u 0 * Real.exp (∫ s in (0 : ℝ)..1, a s) +
        ∫ s in (0 : ℝ)..1, Real.exp (∫ r in s..1, a r) * b s := by
  let u : ℝ → ℝ := fun t ↦ max (t - 1 / 2) 0
  let a : ℝ → ℝ := fun _ ↦ 0
  let b : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 0 else 1
  have hu_lip : LipschitzWith 1 u := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, u]
    rw [abs_le]
    rcases le_total (x - 1 / 2) 0 with hx | hx <;>
      rcases le_total (y - 1 / 2) 0 with hy | hy
    · rw [max_eq_right hx, max_eq_right hy, sub_zero]
      constructor <;> linarith [abs_nonneg (x - y)]
    · rw [max_eq_right hx, max_eq_left hy, zero_sub]
      constructor <;> linarith [abs_nonneg (x - y), neg_abs_le (x - y)]
    · rw [max_eq_left hx, max_eq_right hy, sub_zero]
      constructor <;> linarith [abs_nonneg (x - y), le_abs_self (x - y)]
    · rw [max_eq_left hx, max_eq_left hy]
      constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
  have hb_int : IntervalIntegrable b volume 0 1 := by
    have hmeas : Measurable b :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr ?_
    refine IntegrableOn.of_bound (measure_Icc_lt_top) hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    dsimp [b]
    split_ifs <;> norm_num
  have hb_not_cont : ¬ ContinuousOn b (Ioo 0 1) := by
    intro hcont
    have hca : ContinuousAt b (1 / 2) :=
      hcont.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
    have htend : Tendsto b (𝓝[<] (1 / 2)) (𝓝 (b (1 / 2))) :=
      hca.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto b (𝓝[<] (1 / 2)) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventually_of_mem self_mem_nhdsWithin fun x (hx : x < 1 / 2) ↦ by
          dsimp only [b]; split_ifs; rfl)
    have heq := tendsto_nhds_unique htend hzero
    dsimp only [b] at heq
    norm_num at heq
  have hu_not_diff : ¬ DifferentiableAt ℝ u (1 / 2) := by
    intro hd
    have hderiv := hd.hasDerivAt
    have hR : Tendsto (fun t : ℝ ↦ (u t - u (1 / 2)) / (t - 1 / 2)) (𝓝[>] (1 / 2))
        (𝓝 (deriv u (1 / 2))) :=
      ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsGT_le_nhdsNE (1 / 2))).congr'
        (eventually_of_mem self_mem_nhdsWithin fun t _ ↦ by
          simp [slope, smul_eq_mul, div_eq_inv_mul])
    have hL : Tendsto (fun t : ℝ ↦ (u t - u (1 / 2)) / (t - 1 / 2)) (𝓝[<] (1 / 2))
        (𝓝 (deriv u (1 / 2))) :=
      ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsLT_le_nhdsNE (1 / 2))).congr'
        (eventually_of_mem self_mem_nhdsWithin fun t _ ↦ by
          simp [slope, smul_eq_mul, div_eq_inv_mul])
    have hR1 : Tendsto (fun t : ℝ ↦ (u t - u (1 / 2)) / (t - 1 / 2)) (𝓝[>] (1 / 2)) (𝓝 1) :=
      tendsto_const_nhds.congr'
        (eventually_of_mem self_mem_nhdsWithin fun t (ht : 1 / 2 < t) ↦ by
          have hpos : 0 ≤ t - 1 / 2 := by linarith
          have hne : t - 1 / 2 ≠ 0 := by linarith
          dsimp only [u]
          rw [max_eq_left hpos, sub_self, max_eq_right le_rfl, sub_zero, div_self hne])
    have hL0 : Tendsto (fun t : ℝ ↦ (u t - u (1 / 2)) / (t - 1 / 2)) (𝓝[<] (1 / 2)) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventually_of_mem self_mem_nhdsWithin fun t (ht : t < 1 / 2) ↦ by
          have hneg : t - 1 / 2 ≤ 0 := by linarith
          dsimp only [u]
          rw [max_eq_right hneg, sub_self, max_eq_right le_rfl, sub_zero, zero_div])
    have h1 := tendsto_nhds_unique hR hR1
    have h0 := tendsto_nhds_unique hL hL0
    linarith
  have hueq : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt u (a t * u t + b t) t := by
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ)] with t ht _
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hzero : a t * u t + b t = 0 := by
        dsimp only [a, b]; split_ifs <;> [ring; contradiction]
      rw [hzero]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 1 / 2)
      dsimp only [u]; rw [max_eq_right (by linarith)]
    · have hone : a t * u t + b t = 1 := by
        dsimp only [a, b]; split_ifs <;> [linarith; ring]
      rw [hone]
      refine ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s (hs : 1 / 2 < s)
      change max (s - 1 / 2) 0 = s - 1 / 2
      rw [max_eq_left (by linarith)]
  have hint_b : (∫ s in (0 : ℝ)..1, b s) = 1 / 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ))
      (b := (1 / 2 : ℝ)) (c := (1 : ℝ))
      (hb_int.mono_set (by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),
          uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Icc_subset_Icc_right (by norm_num)))
      (hb_int.mono_set (by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),
          uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_left (by norm_num)))
    have hI1 : (∫ s in (0 : ℝ)..(1 / 2), b s) = 0 := by
      have hc : (∫ s in (0 : ℝ)..(1 / 2), b s) = ∫ s in (0 : ℝ)..(1 / 2), (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ)] with s hs hs_mem
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs_mem
        dsimp only [b]
        split_ifs <;> [rfl; exact False.elim (by linarith [lt_of_le_of_ne hs_mem.2 hs])]
      rw [hc, intervalIntegral.integral_zero]
    have hI2 : (∫ s in (1 / 2 : ℝ)..1, b s) = 1 / 2 := by
      have hc : (∫ s in (1 / 2 : ℝ)..1, b s) = ∫ s in (1 / 2 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs_mem
        rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs_mem
        dsimp only [b]; split_ifs <;> [exact False.elim (by linarith [hs_mem.1]); rfl]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    linarith
  refine ⟨u, a, b, hu_lip.lipschitzOnWith.absolutelyContinuousOnInterval,
    intervalIntegrable_const, hb_int, hb_not_cont, hu_not_diff, hueq, ?_⟩
  have hu0 : u 0 = 0 := by norm_num [u]
  have hu1 : u 1 = 1 / 2 := by norm_num [u]
  simp only [a, intervalIntegral.integral_zero, Real.exp_zero, one_mul, hu0, zero_mul, zero_add]
  rw [hu1, hint_b]

/-- **Sharpness counterexample refuting the initial-anchored kernel.**
On `[0, 1]`, taking `a _ := 1`, `b s := Real.exp (-s)`, and `u t := Real.sinh t`, we have
`u 0 = 0`, `HasDerivAt u (a t * u t + b t) t` everywhere on `[0, 1]`, and the naive
initial-anchored kernel expression
`u 0 * Real.exp (∫ s in (0 : ℝ)..1, a s) +`
`∫ s in (0 : ℝ)..1, Real.exp (∫ r in (0 : ℝ)..s, a r) * b s`
evaluates to `1`, which is strictly less than `u 1 = Real.sinh 1`. -/
theorem exists_hasDerivAt_eq_mul_add_strictly_exceeding_initial_kernel :
    ∃ u a b : ℝ → ℝ,
      ContinuousOn u (Icc 0 1) ∧ ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧
      u 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (a t * u t + b t) t) ∧
      u 0 * Real.exp (∫ s in (0 : ℝ)..1, a s) +
        ∫ s in (0 : ℝ)..1, Real.exp (∫ r in (0 : ℝ)..s, a r) * b s = 1 ∧
      1 < u 1 ∧
      u 0 * Real.exp (∫ s in (0 : ℝ)..1, a s) +
        ∫ s in (0 : ℝ)..1, Real.exp (∫ r in (0 : ℝ)..s, a r) * b s < u 1 := by
  let a : ℝ → ℝ := fun _ ↦ 1
  let b : ℝ → ℝ := fun s ↦ Real.exp (-s)
  let u : ℝ → ℝ := Real.sinh
  have hkernel : u 0 * Real.exp (∫ s in (0 : ℝ)..1, a s) +
      ∫ s in (0 : ℝ)..1, Real.exp (∫ r in (0 : ℝ)..s, a r) * b s = 1 := by
    have hint : ∀ s : ℝ, Real.exp (∫ r in (0 : ℝ)..s, a r) * b s = 1 := fun s ↦ by
      dsimp [a, b]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero]
    simp only [u, Real.sinh_zero, zero_mul, zero_add]
    simp_rw [hint]
    simp
  have hsinh1 : 1 < u 1 := by
    dsimp [u]
    rw [Real.sinh_eq]
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have heneg : Real.exp (-1) < (2.7182818283 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) he1
    linarith
  refine ⟨u, a, b, Real.continuous_sinh.continuousOn, continuousOn_const,
    (Continuous.continuousOn (by fun_prop)), Real.sinh_zero, ?_, hkernel, hsinh1,
    hkernel.symm ▸ hsinh1⟩
  intro t _
  have heq : a t * u t + b t = Real.cosh t := by
    dsimp [a, b, u]
    rw [one_mul, Real.sinh_eq, Real.cosh_eq]
    ring
  rw [heq]
  exact Real.hasDerivAt_sinh t

end Witnesses

end ODE
