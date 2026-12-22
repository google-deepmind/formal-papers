/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.BihariOsgood
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Monotone-Weight Grönwall Inequalities, Logistic Riccati Flows, and Superlinear Zero-Trapping

This module develops four domain-agnostic scalar integral and differential comparison principles
together with sharpness counterexamples on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

1. **Derivative-forcing Bellman–Grönwall via integration by parts**: combining
   `ODE.le_add_integral_exp_of_le_add_integral_mul` with integration by parts yields
   `u t ≤ a c * exp (∫ c..t, b) + ∫ s in c..t, a' s * exp (∫ s..t, b)` when `a'` is interval
   integrable, plus unconditional specializations for integral forcing and constant rate `B ≥ 0`.
   The Volterra oscillating forcing `ODE.volterraOscForcing` shows `IntervalIntegrable (deriv a)`
   cannot be dropped.
2. **Outer monotone-weight Grönwall inequalities**: for `u t ≤ a t + b t * ∫ s in c..t, u s` with
   `0 ≤ b`, an integrating factor yields the uncollapsed bound for arbitrary signed `a`, and the
   collapsed bound `u t ≤ a t * exp (b t * (t - c))` when `a, b` are nondecreasing and `0 ≤ a t`.
   A signed counterexample (`a ≡ -1`, `b t = 4 * t`) proves `0 ≤ a t` cannot be omitted.
3. **Autonomous logistic Riccati ODE `y' = (r - y) * y`**: exact trajectory
   `ODE.logisticTrajectory r y₀ t` with continuous `r = 0` branch `y₀ / (1 + y₀ * t)`, proved
   smooth and denominator-nonvanishing for all `r : ℝ`, `0 ≤ y₀`, `0 ≤ t`, with differential
   comparisons, uniqueness via `TauCeti.le_mul_exp_integral_of_deriv_le_mul`, and a totalized
   `0 / 0 = 0` collapse witness.
4. **Superlinear power zero-trapping**: for `1 ≤ p` and arbitrary `C : ℝ`, continuous nonnegative
   `y` on `[a, b]` with `y a = 0` and `y' t ≤ C * (y t) ^ p` on `(a, b)` vanishes on `[a, b]`,
   with `p = 3 / 2` specialization and Peano branching counterexamples for `p ∈ (0, 1)` and `1 / 2`.

## Main declarations

* `ODE.add_integral_mul_exp_eq_mul_exp_add_integral`: integration-by-parts kernel identity.
* `ODE.le_mul_exp_add_integral_hasDerivAt_mul_exp`, `ODE.le_mul_exp_add_integral_deriv_mul_exp`:
  derivative-forcing Bellman–Grönwall inequalities via integration by parts.
* `ODE.le_mul_exp_add_integral_of_integral_forcing`, `ODE.le_mul_exp_add_integral_const_rate`:
  integral-forcing and constant-rate specializations.
* `ODE.volterraOscForcing` and API (`_def`, `_zero`, `_of_ne_zero`, `hasDerivAt_*`,
  `differentiable_*`, `continuous_*`, `not_intervalIntegrable_deriv_volterraOscForcing`),
  `ODE.exists_continuous_differentiable_forcing_violating_ibp_gronwall`.
* `ODE.le_add_mul_integral_exp_of_le_add_mul_integral`: uncollapsed outer-weight Grönwall bound.
* `ODE.le_mul_exp_mul_sub_of_le_add_mul_integral_of_monotoneOn`,
  `ODE.le_mul_exp_mul_sub_of_le_add_mul_integral_of_init_nonneg`: collapsed outer-weight bounds.
* `ODE.exists_monotoneOn_neg_forcing_violating_outer_gronwall`: signed sharpness counterexample.
* `ODE.logisticTrajectory` and API (`_def`, `_zero_rate`, `_of_ne_zero`, `_at_zero`, `_zero_init`,
  `_denom_pos`, `_denom_neg`, `_denom_ne_zero`, `hasDerivAt_*`, `continuousOn_*`,
  `tendsto_logisticTrajectory_zero`, `_nonneg`, `_pos`, `_le_max`, `_le_rate`, `_le_one`).
* `ODE.le_logisticTrajectory_of_hasDerivAt_le`, `ODE.logisticTrajectory_le_of_le_hasDerivAt`,
  `ODE.eq_logisticTrajectory_of_hasDerivAt`: comparisons and uniqueness for `y' = (r - y) * y`.
* `ODE.exists_zero_rate_logistic_ratio_collapse`: `r = 0` totalized-ratio collapse witness.
* `ODE.eq_zero_of_hasDerivAt_le_mul_rpow`, `ODE.eq_zero_of_hasDerivAt_le_mul_rpow_three_halves`:
  superlinear power zero-trapping inequalities (`1 ≤ p` and `p = 3 / 2`).
* `ODE.exists_nonzero_sol_hasDerivAt_rpow`, `ODE.exists_nonzero_sol_hasDerivAt_rpow_half`:
  sublinear Peano branching counterexamples (`p ∈ (0, 1)` and `p = 1 / 2`).

## References

* Nagesh Kale, *New Retarded Nonlinear Integral Inequalities of the Gronwall-Bellman-Pachpatte
  Type and Their Applications*, arXiv:2310.06053 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### Local interval-integral helpers -/

section Helpers

private lemma continuousOn_primitive_Icc {g : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc c d)) : ContinuousOn (fun r ↦ ∫ s in c..r, g s) (Icc c d) :=
  uIcc_of_le hcd ▸
    intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hcd ▸ hg.integrableOn_Icc)

private lemma hasDerivAt_primitive_Ioo {g : ℝ → ℝ} {c d s : ℝ}
    (hg : ContinuousOn g (Icc c d)) (hs : s ∈ Ioo c d) :
    HasDerivAt (fun r ↦ ∫ τ in c..r, g τ) (g s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (uIcc_subset_Icc (left_mem_Icc.mpr (hs.1.le.trans hs.2.le))
      (Ioo_subset_Icc_self hs))).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) s hs)
    ((hg.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hs.1 hs.2))

private lemma hasDerivWithinAt_primitive_Ici' {g : ℝ → ℝ} {c d r : ℝ}
    (hg : ContinuousOn g (Icc c d)) (hr : r ∈ Ico c d) :
    HasDerivWithinAt (fun u ↦ ∫ s in c..u, g s) (g r) (Ici r) r := by
  have hmem : Icc c d ∈ 𝓝[>] r := Icc_mem_nhdsGT_of_mem hr
  have hsub : uIcc c r ⊆ Icc c d := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2.le
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hg.integrableOn_Icc.mono_set hsub).intervalIntegrable
    ((hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r).filter_mono
      (nhdsWithin_le_of_mem hmem))
    ((hg r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin hmem)

private lemma integral_sub_eq_of_mem_Icc {b : ℝ → ℝ} {c d t s : ℝ}
    (hb : ContinuousOn b (Icc c d)) (ht : t ∈ Icc c d) (hs : s ∈ Icc c t) :
    (∫ τ in c..t, b τ) - (∫ τ in c..s, b τ) = ∫ τ in s..t, b τ :=
  intervalIntegral.integral_interval_sub_left
    ((hb.mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)).intervalIntegrable
      (μ := volume))
    ((hb.mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2))
      ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable (μ := volume))

private lemma continuousOn_exp_tail_integral {b : ℝ → ℝ} {c d t : ℝ}
    (hb : ContinuousOn b (Icc c d)) (ht : t ∈ Icc c d) :
    ContinuousOn (fun s ↦ Real.exp (∫ τ in s..t, b τ)) (Icc c t) :=
  (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.sub ((continuousOn_primitive_Icc (ht.1.trans ht.2) hb).mono
      (Icc_subset_Icc_right ht.2)))).congr fun _ hs ↦
    congrArg Real.exp (integral_sub_eq_of_mem_Icc hb ht hs).symm

end Helpers

/-! ### 1. Derivative-forcing Bellman–Grönwall via integration by parts -/

section DerivativeForcingGronwall

/-- **Integration-by-parts identity for the Bellman–Grönwall kernel.**
If `a` and `b` are continuous on `[c, d]`, `a` has derivative `a'` on `(c, d)`, and `a'` is
interval integrable on `[c, d]`, then for every `t ∈ [c, d]`,
`a t + ∫ s in c..t, a s * b s * Real.exp (∫ τ in s..t, b τ) =
  a c * Real.exp (∫ s in c..t, b s) + ∫ s in c..t, a' s * Real.exp (∫ τ in s..t, b τ)`. -/
theorem add_integral_mul_exp_eq_mul_exp_add_integral {a a' b : ℝ → ℝ} {c d t : ℝ}
    (ha : ContinuousOn a (Icc c d)) (hb : ContinuousOn b (Icc c d))
    (ha' : ∀ s ∈ Ioo c d, HasDerivAt a (a' s) s) (hint : IntervalIntegrable a' volume c d)
    (ht : t ∈ Icc c d) :
    a t + ∫ s in c..t, a s * b s * Real.exp (∫ τ in s..t, b τ) =
      a c * Real.exp (∫ s in c..t, b s) + ∫ s in c..t, a' s * Real.exp (∫ τ in s..t, b τ) := by
  rcases ht.1.eq_or_lt with rfl | hct
  · simp
  have hcd : c ≤ d := ht.1.trans ht.2
  let B : ℝ → ℝ := fun r ↦ ∫ τ in c..r, b τ
  let E : ℝ → ℝ := fun s ↦ Real.exp (B t - B s)
  have hsub : Icc c t ⊆ Icc c d := Icc_subset_Icc_right ht.2
  have hE_cont : ContinuousOn E (Icc c t) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.sub ((continuousOn_primitive_Icc hcd hb).mono hsub))
  have hAE_deriv : ∀ s ∈ Ioo c t,
      HasDerivAt (fun s ↦ a s * E s) (a' s * E s - a s * b s * E s) s := fun s hs ↦ by
    have hs_oo : s ∈ Ioo c d := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hdE : HasDerivAt E (-(b s * E s)) s :=
      (((hasDerivAt_primitive_Ioo hb hs_oo).const_sub (B t)).exp).congr_deriv (by ring)
    exact ((ha' s hs_oo).mul hdE).congr_deriv (by ring)
  have hint_1 : IntervalIntegrable (fun s ↦ a' s * E s) volume c t :=
    (hint.mono_set (by rw [uIcc_of_le hct.le, uIcc_of_le hcd]; exact hsub)).mul_continuousOn
      (by rwa [uIcc_of_le hct.le])
  have hint_2 : IntervalIntegrable (fun s ↦ a s * b s * E s) volume c t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hct.le]; exact ((ha.mono hsub).mul (hb.mono hsub)).mul hE_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hct.le
    ((ha.mono hsub).mul hE_cont) hAE_deriv (hint_1.sub hint_2)
  rw [intervalIntegral.integral_sub hint_1 hint_2] at hftc
  have hE_congr : ∀ s ∈ uIcc c t, Real.exp (∫ τ in s..t, b τ) = E s := fun s hs ↦
    congrArg Real.exp (integral_sub_eq_of_mem_Icc hb ht (uIcc_of_le hct.le ▸ hs)).symm
  have hI1 : (∫ s in c..t, a' s * Real.exp (∫ τ in s..t, b τ)) = ∫ s in c..t, a' s * E s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [hE_congr s hs]
  have hI2 : (∫ s in c..t, a s * b s * Real.exp (∫ τ in s..t, b τ)) =
      ∫ s in c..t, a s * b s * E s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [hE_congr s hs]
  rw [hI1, hI2]
  simp only [Pi.mul_apply, E, B, sub_self, Real.exp_zero, mul_one,
    intervalIntegral.integral_same, sub_zero] at hftc
  linarith

/-- **Derivative-forcing Bellman–Grönwall inequality (explicit derivative function).**
If `u, a, b` are continuous on `[c, d]`, `0 ≤ b` on `[c, d]`, `a` has derivative `a'` on `(c, d)`
with `IntervalIntegrable a' volume c d`, and `u t ≤ a t + ∫ s in c..t, b s * u s` on `[c, d]`,
then `u t ≤ a c * Real.exp (∫ s in c..t, b s) + ∫ s in c..t, a' s * Real.exp (∫ τ in s..t, b τ)`
for all `t ∈ [c, d]`. -/
theorem le_mul_exp_add_integral_hasDerivAt_mul_exp {u a a' b : ℝ → ℝ} {c d : ℝ}
    (hu : ContinuousOn u (Icc c d)) (ha : ContinuousOn a (Icc c d))
    (hb : ContinuousOn b (Icc c d)) (hb₀ : ∀ t ∈ Icc c d, 0 ≤ b t)
    (ha' : ∀ s ∈ Ioo c d, HasDerivAt a (a' s) s) (hint : IntervalIntegrable a' volume c d)
    (hle : ∀ t ∈ Icc c d, u t ≤ a t + ∫ s in c..t, b s * u s) :
    ∀ t ∈ Icc c d,
      u t ≤ a c * Real.exp (∫ s in c..t, b s) +
        ∫ s in c..t, a' s * Real.exp (∫ τ in s..t, b τ) := fun t ht ↦ by
  have hbg := le_add_integral_exp_of_le_add_integral_mul hu ha hb hb₀ hle t ht
  rwa [add_integral_mul_exp_eq_mul_exp_add_integral ha hb ha' hint ht] at hbg

/-- **Derivative-forcing Bellman–Grönwall inequality (`deriv` form).**
If `u, a, b` are continuous on `[c, d]`, `0 ≤ b` on `[c, d]`, `a` is differentiable on `(c, d)`
with `IntervalIntegrable (deriv a) volume c d`, and `u t ≤ a t + ∫ s in c..t, b s * u s` on
`[c, d]`, then
`u t ≤ a c * Real.exp (∫ s in c..t, b s) + ∫ s in c..t, deriv a s * Real.exp (∫ τ in s..t, b τ)`
for all `t ∈ [c, d]`. -/
theorem le_mul_exp_add_integral_deriv_mul_exp {u a b : ℝ → ℝ} {c d : ℝ}
    (hu : ContinuousOn u (Icc c d)) (ha : ContinuousOn a (Icc c d))
    (hb : ContinuousOn b (Icc c d)) (hb₀ : ∀ t ∈ Icc c d, 0 ≤ b t)
    (had : DifferentiableOn ℝ a (Ioo c d)) (hint : IntervalIntegrable (deriv a) volume c d)
    (hle : ∀ t ∈ Icc c d, u t ≤ a t + ∫ s in c..t, b s * u s) :
    ∀ t ∈ Icc c d,
      u t ≤ a c * Real.exp (∫ s in c..t, b s) +
        ∫ s in c..t, deriv a s * Real.exp (∫ τ in s..t, b τ) :=
  le_mul_exp_add_integral_hasDerivAt_mul_exp hu ha hb hb₀
    (fun _ hs ↦ (had.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt) hint hle

/-- **Bellman–Grönwall inequality for integral forcing.**
When `a t = a₀ + ∫ s in c..t, g s` with `g` continuous on `[c, d]`, no separate integrability
assumption on `deriv a` is required. -/
theorem le_mul_exp_add_integral_of_integral_forcing {u g b : ℝ → ℝ} {c d a₀ : ℝ}
    (hu : ContinuousOn u (Icc c d)) (hg : ContinuousOn g (Icc c d))
    (hb : ContinuousOn b (Icc c d)) (hb₀ : ∀ t ∈ Icc c d, 0 ≤ b t)
    (hle : ∀ t ∈ Icc c d, u t ≤ a₀ + (∫ s in c..t, g s) + ∫ s in c..t, b s * u s) :
    ∀ t ∈ Icc c d,
      u t ≤ a₀ * Real.exp (∫ s in c..t, b s) +
        ∫ s in c..t, g s * Real.exp (∫ τ in s..t, b τ) := fun t ht ↦ by
  have hcd : c ≤ d := ht.1.trans ht.2
  simpa only [intervalIntegral.integral_same, add_zero] using
    le_mul_exp_add_integral_hasDerivAt_mul_exp hu (a := fun r ↦ a₀ + ∫ s in c..r, g s)
      (continuousOn_const.add (continuousOn_primitive_Icc hcd hg)) hb hb₀
      (fun _ hs ↦ (hasDerivAt_primitive_Ioo hg hs).const_add a₀)
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hcd])) hle t ht

/-- **Constant-rate Bellman–Grönwall inequality for integral forcing.**
For constant `B ≥ 0` and continuous forcing density `g` on `[c, d]`, if
`u t ≤ a₀ + (∫ s in c..t, g s) + B * ∫ s in c..t, u s` on `[c, d]`, then
`u t ≤ a₀ * Real.exp (B * (t - c)) + ∫ s in c..t, g s * Real.exp (B * (t - s))` on `[c, d]`. -/
theorem le_mul_exp_add_integral_const_rate {u g : ℝ → ℝ} {c d a₀ B : ℝ}
    (hu : ContinuousOn u (Icc c d)) (hg : ContinuousOn g (Icc c d)) (hB : 0 ≤ B)
    (hle : ∀ t ∈ Icc c d, u t ≤ a₀ + (∫ s in c..t, g s) + B * ∫ s in c..t, u s) :
    ∀ t ∈ Icc c d,
      u t ≤ a₀ * Real.exp (B * (t - c)) + ∫ s in c..t, g s * Real.exp (B * (t - s)) :=
  fun t ht ↦ by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ B] using
      le_mul_exp_add_integral_of_integral_forcing hu hg (continuousOn_const (c := B))
        (fun _ _ ↦ hB) (fun s hs ↦ by rw [intervalIntegral.integral_const_mul]; exact hle s hs)
        t ht

/-- **Volterra oscillating forcing function.**
Defined by `t ^ 2 * Real.sin (1 / t ^ 2)` for `t ≠ 0` and `0` at `t = 0`. It is everywhere
differentiable on `ℝ`, yet its derivative fails to be Lebesgue integrable on `[0, T]` for every
`T > 0`. -/
noncomputable def volterraOscForcing (t : ℝ) : ℝ :=
  if t = 0 then 0 else t ^ 2 * Real.sin (1 / t ^ 2)

theorem volterraOscForcing_def (t : ℝ) :
    volterraOscForcing t = if t = 0 then 0 else t ^ 2 * Real.sin (1 / t ^ 2) := rfl

@[simp]
theorem volterraOscForcing_zero : volterraOscForcing 0 = 0 := by simp [volterraOscForcing_def]

theorem volterraOscForcing_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    volterraOscForcing t = t ^ 2 * Real.sin (1 / t ^ 2) := by simp [volterraOscForcing_def, ht]

/-- Derivative of `ODE.volterraOscForcing` at any nonzero point `t ≠ 0`. -/
theorem hasDerivAt_volterraOscForcing_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt volterraOscForcing
      (2 * t * Real.sin (1 / t ^ 2) - 2 / t * Real.cos (1 / t ^ 2)) t := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2) ((0 * t ^ 2 - 1 * (2 * t)) / (t ^ 2) ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).div hpow (pow_ne_zero 2 ht)
  have hprod : HasDerivAt (fun x : ℝ ↦ x ^ 2 * Real.sin (1 / x ^ 2))
      (2 * t * Real.sin (1 / t ^ 2) - 2 / t * Real.cos (1 / t ^ 2)) t :=
    (hpow.mul hinv.sin).congr_deriv (by field_simp [ht]; ring)
  exact hprod.congr_of_eventuallyEq <|
    Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) fun _ hx ↦ volterraOscForcing_of_ne_zero hx

/-- Derivative of `ODE.volterraOscForcing` at `0` equals `0`. -/
theorem hasDerivAt_volterraOscForcing_zero : HasDerivAt volterraOscForcing 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t|) ?_
    (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t ≠ 0 := ht
  rw [zero_add, volterraOscForcing_zero, sub_zero, volterraOscForcing_of_ne_zero hne,
    smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_pow, sq]
  have hpos : |t| ≠ 0 := abs_ne_zero.mpr hne
  rw [show |t|⁻¹ * (|t| * |t| * |Real.sin (1 / t ^ 2)|) = |t| * |Real.sin (1 / t ^ 2)| by
    field_simp [hpos]]
  exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)

/-- `ODE.volterraOscForcing` is differentiable everywhere on `ℝ`. -/
theorem differentiable_volterraOscForcing : Differentiable ℝ volterraOscForcing := fun t ↦ by
  by_cases ht : t = 0
  · subst ht; exact hasDerivAt_volterraOscForcing_zero.differentiableAt
  · exact (hasDerivAt_volterraOscForcing_of_ne_zero ht).differentiableAt

/-- `ODE.volterraOscForcing` is continuous everywhere on `ℝ`. -/
theorem continuous_volterraOscForcing : Continuous volterraOscForcing :=
  differentiable_volterraOscForcing.continuous

/-- `ODE.volterraOscForcing` is continuous on every closed interval `[c, d]`. -/
theorem continuousOn_volterraOscForcing (c d : ℝ) : ContinuousOn volterraOscForcing (Icc c d) :=
  continuous_volterraOscForcing.continuousOn

private noncomputable def volterraLo (n : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi * n + 3 * Real.pi / 2))⁻¹

private noncomputable def volterraHi (n : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi * n + Real.pi / 2))⁻¹

private lemma volterraLo_pos (n : ℕ) : 0 < volterraLo n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private lemma volterraLo_lt_hi (n : ℕ) : volterraLo n < volterraHi n :=
  inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_pos]))

private lemma volterra_intervals_disjoint :
    Pairwise fun m n ↦ Disjoint (Ioc (volterraLo m) (volterraHi m))
      (Ioc (volterraLo n) (volterraHi n)) := by
  have hanti : Antitone volterraHi := fun _ _ hmn ↦
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by gcongr))
  have hstep : ∀ k : ℕ, volterraHi (k + 1) < volterraLo k := fun k ↦
    inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith [Real.pi_pos]))
  intro m n hmn
  rw [Set.disjoint_left]
  intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · linarith [hxm.1, hxn.2, hanti hlt, hstep m]
  · linarith [hxn.1, hxm.2, hanti hlt, hstep n]

private lemma volterra_integral_norm_ge (n : ℕ) :
    (2 * Real.pi)⁻¹ * ((n + 1 : ℝ)⁻¹) ≤
      ∫ t in Ioc (volterraLo n) (volterraHi n), ‖deriv volterraOscForcing t‖ := by
  have hne : ∀ t ∈ Icc (volterraLo n) (volterraHi n), t ≠ 0 :=
    fun _ ht ↦ ((volterraLo_pos n).trans_le ht.1).ne'
  have hderiv_on : ContinuousOn (deriv volterraOscForcing) (Icc (volterraLo n) (volterraHi n)) := by
    have hne2 : ∀ t ∈ Icc (volterraLo n) (volterraHi n), t ^ 2 ≠ 0 :=
      fun t ht ↦ pow_ne_zero 2 (hne t ht)
    refine (((continuousOn_const.mul continuousOn_id).mul
      (Real.continuous_sin.comp_continuousOn (continuousOn_const.div (continuousOn_id.pow 2)
        hne2))).sub ((continuousOn_const.div continuousOn_id hne).mul
      (Real.continuous_cos.comp_continuousOn (continuousOn_const.div (continuousOn_id.pow 2)
        hne2)))).congr fun t ht ↦ (hasDerivAt_volterraOscForcing_of_ne_zero (hne t ht)).deriv
  have hftc : (∫ t in volterraLo n..volterraHi n, deriv volterraOscForcing t) =
      volterraOscForcing (volterraHi n) - volterraOscForcing (volterraLo n) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (differentiable_volterraOscForcing t).hasDerivAt)
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le (volterraLo_lt_hi n).le]))
  have hval_hi : volterraOscForcing (volterraHi n) = (2 * Real.pi * n + Real.pi / 2)⁻¹ := by
    have hpos : 0 < volterraHi n := (volterraLo_pos n).trans (volterraLo_lt_hi n)
    rw [volterraOscForcing_of_ne_zero hpos.ne', volterraHi, inv_pow,
      Real.sq_sqrt (by positivity), one_div, inv_inv,
      show 2 * Real.pi * n + Real.pi / 2 = Real.pi / 2 + n * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
  have hval_lo : volterraOscForcing (volterraLo n) = -(2 * Real.pi * n + 3 * Real.pi / 2)⁻¹ := by
    rw [volterraOscForcing_of_ne_zero (volterraLo_pos n).ne', volterraLo, inv_pow,
      Real.sq_sqrt (by positivity), one_div, inv_inv,
      show 2 * Real.pi * n + 3 * Real.pi / 2 = (Real.pi / 2 + Real.pi) + n * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two, mul_neg_one]
  have hdiff_ge : (2 * Real.pi)⁻¹ * ((n + 1 : ℝ)⁻¹) ≤
      volterraOscForcing (volterraHi n) - volterraOscForcing (volterraLo n) := by
    rw [hval_hi, hval_lo, sub_neg_eq_add]
    have hpos : 0 ≤ (2 * Real.pi * n + 3 * Real.pi / 2)⁻¹ := by positivity
    have hinv_le : (2 * Real.pi * (n + 1))⁻¹ ≤ (2 * Real.pi * n + Real.pi / 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith [Real.pi_pos])
    rw [mul_inv] at hinv_le; linarith
  rw [← intervalIntegral.integral_of_le (volterraLo_lt_hi n).le]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := deriv volterraOscForcing) (volterraLo_lt_hi n).le
  have hle_abs : volterraOscForcing (volterraHi n) - volterraOscForcing (volterraLo n) ≤
      ‖∫ t in volterraLo n..volterraHi n, deriv volterraOscForcing t‖ := by
    rw [hftc, Real.norm_eq_abs]; exact le_abs_self _
  exact hdiff_ge.trans (hle_abs.trans hnorm)

/-- For every `T > 0`, `deriv ODE.volterraOscForcing` is not interval integrable on `[0, T]`. -/
theorem not_intervalIntegrable_deriv_volterraOscForcing {T : ℝ} (hT : 0 < T) :
    ¬ IntervalIntegrable (deriv volterraOscForcing) volume 0 T := by
  intro hint
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / T ^ 2) / (2 * Real.pi))
  have hd_le_T : ∀ n : ℕ, N ≤ n → volterraHi n ≤ T := fun n hn ↦ by
    have h1 : 1 / T ^ 2 < 2 * Real.pi * N := by rwa [div_lt_iff₀' (by positivity)] at hN
    have h2 : 2 * Real.pi * N ≤ 2 * Real.pi * n := by gcongr
    have hsq := Real.sqrt_le_sqrt (show 1 / T ^ 2 ≤ 2 * Real.pi * n + Real.pi / 2 by
      linarith [Real.pi_pos])
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hT.le] at hsq
    simpa only [volterraHi, inv_inv] using inv_anti₀ (inv_pos.mpr hT) hsq
  have hInt : IntegrableOn (fun t ↦ ‖deriv volterraOscForcing t‖) (Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hint.norm
  have hsum_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, ((N + k + 1 : ℝ)⁻¹) ≤
      2 * Real.pi * ∫ t in Ioc 0 T, ‖deriv volterraOscForcing t‖ := fun M ↦ by
    let s : Finset ℕ := Finset.Ico N (N + M)
    have hsub : (⋃ n ∈ s, Ioc (volterraLo n) (volterraHi n)) ⊆ Ioc 0 T :=
      Set.iUnion₂_subset fun n hn ↦
        Ioc_subset_Ioc (volterraLo_pos n).le (hd_le_T n (Finset.mem_Ico.mp hn).1)
    have hstep1 : ∑ n ∈ s, (2 * Real.pi)⁻¹ * ((n + 1 : ℝ)⁻¹) ≤
        ∫ t in (⋃ n ∈ s, Ioc (volterraLo n) (volterraHi n)), ‖deriv volterraOscForcing t‖ := by
      rw [integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioc)
        (fun _ _ _ _ hij ↦ volterra_intervals_disjoint hij) fun n hn ↦
        hInt.mono_set (Ioc_subset_Ioc (volterraLo_pos n).le (hd_le_T n (Finset.mem_Ico.mp hn).1))]
      exact Finset.sum_le_sum fun n _ ↦ volterra_integral_norm_ge n
    have hcomb : (2 * Real.pi)⁻¹ * ∑ n ∈ s, ((n + 1 : ℝ)⁻¹) ≤
        ∫ t in Ioc 0 T, ‖deriv volterraOscForcing t‖ := by
      rw [Finset.mul_sum]
      exact hstep1.trans (setIntegral_mono_set hInt (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Eventually.of_forall hsub))
    have hshift : ∑ k ∈ Finset.range M, ((N + k + 1 : ℝ)⁻¹) = ∑ n ∈ s, ((n + 1 : ℝ)⁻¹) := by
      rw [Finset.sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring_nf
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [hshift, show ∑ n ∈ s, ((n + 1 : ℝ)⁻¹) =
        (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∑ n ∈ s, ((n + 1 : ℝ)⁻¹)) by field_simp [hpi.ne']]
    exact mul_le_mul_of_nonneg_left hcomb hpi.le
  have hsumm : Summable (fun k : ℕ ↦ 1 / ((k + (N + 1) : ℕ) : ℝ)) :=
    (summable_of_sum_range_le (fun _ ↦ by positivity) hsum_le).congr fun _ ↦ by
      rw [one_div]; push_cast; ring_nf
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (N + 1)).mp hsumm)

/-- **Sharpness counterexample for derivative-forcing Bellman–Grönwall.**
On `[0, √(2 / π)]`, taking `u = a = ODE.volterraOscForcing` and `b = 0` satisfies continuity of
`u, a, b`, nonnegativity of `b`, differentiability of `a` on `(0, T)`, and
`u t ≤ a t + ∫ s in 0..t, b s * u s`, yet `deriv a` is not interval integrable on `[0, T]` and
the totalized integration-by-parts right-hand side equals `0 < 2 / π = u T`. -/
theorem exists_continuous_differentiable_forcing_violating_ibp_gronwall :
    ∃ (T : ℝ) (u a b : ℝ → ℝ), 0 < T ∧
      ContinuousOn u (Icc 0 T) ∧ ContinuousOn a (Icc 0 T) ∧ ContinuousOn b (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ b t) ∧ DifferentiableOn ℝ a (Ioo 0 T) ∧
      (∀ t ∈ Icc 0 T, u t ≤ a t + ∫ s in (0 : ℝ)..t, b s * u s) ∧
      ¬ IntervalIntegrable (deriv a) volume 0 T ∧
      a 0 * Real.exp (∫ s in (0 : ℝ)..T, b s) +
        (∫ s in (0 : ℝ)..T, deriv a s * Real.exp (∫ τ in s..T, b τ)) = 0 ∧
      u T = 2 / Real.pi ∧
      a 0 * Real.exp (∫ s in (0 : ℝ)..T, b s) +
        (∫ s in (0 : ℝ)..T, deriv a s * Real.exp (∫ τ in s..T, b τ)) < u T := by
  let T : ℝ := Real.sqrt (2 / Real.pi)
  have hT_pos : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hnot_int := not_intervalIntegrable_deriv_volterraOscForcing hT_pos
  have huT : volterraOscForcing T = 2 / Real.pi := by
    rw [volterraOscForcing_of_ne_zero hT_pos.ne', Real.sq_sqrt (by positivity), one_div_div,
      Real.sin_pi_div_two, mul_one]
  have hrhs : volterraOscForcing 0 * Real.exp (∫ s in (0 : ℝ)..T, (0 : ℝ)) +
      (∫ s in (0 : ℝ)..T, deriv volterraOscForcing s * Real.exp (∫ τ in s..T, (0 : ℝ))) = 0 := by
    simp only [volterraOscForcing_zero, intervalIntegral.integral_zero, Real.exp_zero, zero_add,
      mul_one]
    exact intervalIntegral.integral_undef hnot_int
  refine ⟨T, volterraOscForcing, volterraOscForcing, fun _ ↦ 0, hT_pos,
    continuousOn_volterraOscForcing 0 T, continuousOn_volterraOscForcing 0 T,
    continuousOn_const, fun _ _ ↦ le_rfl, differentiable_volterraOscForcing.differentiableOn,
    fun t _ ↦ by simp, hnot_int, hrhs, huT, by rw [hrhs, huT]; positivity⟩

end DerivativeForcingGronwall

/-! ### 2. Outer monotone-weight Grönwall inequalities -/

section OuterWeightGronwall

/-- **Uncollapsed outer-weight Grönwall inequality (arbitrary signed forcing `a`).**
If `u, a, b` are continuous on `[c, d]`, `0 ≤ b` on `[c, d]`, and
`u t ≤ a t + b t * ∫ s in c..t, u s` on `[c, d]`, then
`u t ≤ a t + b t * ∫ s in c..t, a s * Real.exp (∫ τ in s..t, b τ)` for all `t ∈ [c, d]`. -/
theorem le_add_mul_integral_exp_of_le_add_mul_integral {u a b : ℝ → ℝ} {c d : ℝ}
    (hu : ContinuousOn u (Icc c d)) (ha : ContinuousOn a (Icc c d))
    (hb : ContinuousOn b (Icc c d)) (hb₀ : ∀ t ∈ Icc c d, 0 ≤ b t)
    (hle : ∀ t ∈ Icc c d, u t ≤ a t + b t * ∫ s in c..t, u s) :
    ∀ t ∈ Icc c d,
      u t ≤ a t + b t * ∫ s in c..t, a s * Real.exp (∫ τ in s..t, b τ) := by
  intro t ht
  have hcd : c ≤ d := ht.1.trans ht.2
  let B : ℝ → ℝ := fun r ↦ ∫ τ in c..r, b τ
  let U : ℝ → ℝ := fun r ↦ ∫ τ in c..r, u τ
  let v : ℝ → ℝ := fun r ↦ Real.exp (-B r) * U r
  let W : ℝ → ℝ := fun r ↦ ∫ s in c..r, a s * Real.exp (-B s)
  have hB_cont := continuousOn_primitive_Icc hcd hb
  have hg_cont : ContinuousOn (fun s ↦ a s * Real.exp (-B s)) (Icc c d) :=
    ha.mul (Real.continuous_exp.comp_continuousOn hB_cont.neg)
  have hv_cont : ContinuousOn v (Icc c d) :=
    (Real.continuous_exp.comp_continuousOn hB_cont.neg).mul (continuousOn_primitive_Icc hcd hu)
  have hv_deriv : ∀ r ∈ Ico c d,
      HasDerivWithinAt v (Real.exp (-B r) * (u r - b r * U r)) (Ici r) r := fun r hr ↦
    (((hasDerivWithinAt_primitive_Ici' hb hr).neg.exp).mul
      (hasDerivWithinAt_primitive_Ici' hu hr)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hW_cont : ContinuousOn W (Icc c d) := continuousOn_primitive_Icc hcd hg_cont
  have hvW : v t ≤ W t := by
    refine image_le_of_deriv_right_le_deriv_boundary hv_cont hv_deriv ?_ hW_cont
      (fun r hr ↦ hasDerivWithinAt_primitive_Ici' hg_cont hr) ?_ ht
    · simp [v, W, U]
    · intro r hr
      have hmul := mul_le_mul_of_nonneg_left
        (show u r - b r * U r ≤ a r by linarith [hle r (Ico_subset_Icc_self hr)])
        (Real.exp_pos (-B r)).le
      linarith
  have hU_le : U t ≤ ∫ s in c..t, a s * Real.exp (∫ τ in s..t, b τ) := by
    have hmul := mul_le_mul_of_nonneg_left hvW (Real.exp_pos (B t)).le
    have hlhs : Real.exp (B t) * v t = U t := by
      simp only [v, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hlhs, ← intervalIntegral.integral_const_mul] at hmul
    refine hmul.trans_eq (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le ht.1] at hs
    rw [← integral_sub_eq_of_mem_Icc hb ht hs, sub_eq_add_neg, Real.exp_add]; ring
  have hbt := mul_le_mul_of_nonneg_left hU_le (hb₀ t ht)
  linarith [hle t ht]

private lemma integral_const_mul_exp_sub (k c t : ℝ) :
    k * ∫ s in c..t, Real.exp (k * (t - s)) = Real.exp (k * (t - c)) - 1 := by
  rw [← intervalIntegral.integral_const_mul]
  have hP : ∀ s ∈ uIcc c t,
      HasDerivAt (fun r ↦ -Real.exp (k * (t - r))) (k * Real.exp (k * (t - s))) s := fun s _ ↦
    ((show HasDerivAt (fun r ↦ k * (t - r)) (-k) s by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul k).exp.neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
  simp only [sub_self, mul_zero, Real.exp_zero]; ring

/-- **Collapsed outer monotone-weight Grönwall inequality (pointwise `0 ≤ a t`).**
If `u, a, b` are continuous on `[c, d]`, `0 ≤ b` on `[c, d]`, `a` and `b` are nondecreasing on
`[c, d]`, and `u t ≤ a t + b t * ∫ s in c..t, u s` on `[c, d]`, then for every `t ∈ [c, d]` with
`0 ≤ a t`, `u t ≤ a t * Real.exp (b t * (t - c))`. -/
theorem le_mul_exp_mul_sub_of_le_add_mul_integral_of_monotoneOn {u a b : ℝ → ℝ} {c d : ℝ}
    (hu : ContinuousOn u (Icc c d)) (ha : ContinuousOn a (Icc c d))
    (ham : MonotoneOn a (Icc c d)) (hb : ContinuousOn b (Icc c d))
    (hbm : MonotoneOn b (Icc c d)) (hb₀ : ∀ t ∈ Icc c d, 0 ≤ b t)
    (hle : ∀ t ∈ Icc c d, u t ≤ a t + b t * ∫ s in c..t, u s) :
    ∀ t ∈ Icc c d, 0 ≤ a t → u t ≤ a t * Real.exp (b t * (t - c)) := by
  intro t ht hat
  have h1 := le_add_mul_integral_exp_of_le_add_mul_integral hu ha hb hb₀ hle t ht
  have hexp_cont := continuousOn_exp_tail_integral hb ht
  have hint_mid : IntervalIntegrable (fun s ↦ a t * Real.exp (∫ τ in s..t, b τ)) volume c t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht.1]; exact continuousOn_const.mul hexp_cont)
  have hmono_a : (∫ s in c..t, a s * Real.exp (∫ τ in s..t, b τ)) ≤
      ∫ s in c..t, a t * Real.exp (∫ τ in s..t, b τ) :=
    intervalIntegral.integral_mono_on ht.1
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]; exact (ha.mono (Icc_subset_Icc_right ht.2)).mul hexp_cont))
      hint_mid fun s hs ↦
        mul_le_mul_of_nonneg_right (ham ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2) (Real.exp_pos _).le
  have hmono_b : (∫ s in c..t, a t * Real.exp (∫ τ in s..t, b τ)) ≤
      ∫ s in c..t, a t * Real.exp (b t * (t - s)) := by
    have hint_rhs : IntervalIntegrable (fun s ↦ a t * Real.exp (b t * (t - s))) volume c t :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    refine intervalIntegral.integral_mono_on ht.1 hint_mid hint_rhs fun s hs ↦ ?_
    have hsb : IntervalIntegrable b volume s t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hs.2]; exact hb.mono (Icc_subset_Icc hs.1 ht.2))
    have hint_b : (∫ τ in s..t, b τ) ≤ b t * (t - s) := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ (b t)] using
        intervalIntegral.integral_mono_on hs.2 hsb intervalIntegrable_const fun τ hτ ↦
          hbm ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩ ht hτ.2
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_b) hat
  have hbound : b t * ∫ s in c..t, a s * Real.exp (∫ τ in s..t, b τ) ≤
      a t * (Real.exp (b t * (t - c)) - 1) := by
    calc b t * ∫ s in c..t, a s * Real.exp (∫ τ in s..t, b τ)
        ≤ b t * ∫ s in c..t, a t * Real.exp (b t * (t - s)) :=
          mul_le_mul_of_nonneg_left (hmono_a.trans hmono_b) (hb₀ t ht)
      _ = a t * (Real.exp (b t * (t - c)) - 1) := by
          rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (b t) (a t), mul_assoc,
            integral_const_mul_exp_sub]
  linarith

/-- **Collapsed outer monotone-weight Grönwall inequality (`0 ≤ a c` form).**
When the nondecreasing forcing `a` is nonnegative at `c`, the bound
`u t ≤ a t * Real.exp (b t * (t - c))` holds for every `t ∈ [c, d]`. -/
theorem le_mul_exp_mul_sub_of_le_add_mul_integral_of_init_nonneg {u a b : ℝ → ℝ} {c d : ℝ}
    (hu : ContinuousOn u (Icc c d)) (ha : ContinuousOn a (Icc c d))
    (ham : MonotoneOn a (Icc c d)) (hb : ContinuousOn b (Icc c d))
    (hbm : MonotoneOn b (Icc c d)) (hb₀ : ∀ t ∈ Icc c d, 0 ≤ b t) (hac : 0 ≤ a c)
    (hle : ∀ t ∈ Icc c d, u t ≤ a t + b t * ∫ s in c..t, u s) :
    ∀ t ∈ Icc c d, u t ≤ a t * Real.exp (b t * (t - c)) := fun t ht ↦
  le_mul_exp_mul_sub_of_le_add_mul_integral_of_monotoneOn hu ha ham hb hbm hb₀ hle t ht
    (hac.trans (ham (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1))

/-- **Sharpness counterexample for the nonnegativity hypothesis `0 ≤ a` in outer-weight Grönwall.**
On `[0, 1]`, taking `a t = -1`, `b t = 4 * t`, and `u t = -(1 + 4 * t ^ 2) * Real.exp (2 * t ^ 2)`
satisfies continuity, `0 ≤ b`, `MonotoneOn a`, `MonotoneOn b`, and
`u t ≤ a t + b t * ∫ s in 0..t, u s` on `[0, 1]`, while at `t = 1`,
`a 1 * Real.exp (b 1 * (1 - 0)) = -Real.exp 4 < -5 * Real.exp 2 = u 1`. -/
theorem exists_monotoneOn_neg_forcing_violating_outer_gronwall :
    ∃ u a b : ℝ → ℝ,
      ContinuousOn u (Icc 0 1) ∧ ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧
      MonotoneOn a (Icc 0 1) ∧ MonotoneOn b (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, u t ≤ a t + b t * ∫ s in (0 : ℝ)..t, u s) ∧
      a 1 * Real.exp (b 1 * (1 - 0)) < u 1 := by
  let u : ℝ → ℝ := fun t ↦ -(1 + 4 * t ^ 2) * Real.exp (2 * t ^ 2)
  let a : ℝ → ℝ := fun _ ↦ -1
  let b : ℝ → ℝ := fun t ↦ 4 * t
  refine ⟨u, a, b, (Continuous.continuousOn (by fun_prop)), continuousOn_const,
    (Continuous.continuousOn (by fun_prop)), monotoneOn_const,
    fun x _ y _ hxy ↦ by dsimp only [b]; linarith,
    fun t ht ↦ by dsimp only [b]; linarith [ht.1], ?_, ?_⟩
  · intro t _
    have hF : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r : ℝ ↦ -r * Real.exp (2 * r ^ 2)) (u s) s :=
      fun s _ ↦ ((hasDerivAt_id s).neg.mul
        ((show HasDerivAt (fun r : ℝ ↦ 2 * r ^ 2) (4 * s) s by
          convert (hasDerivAt_pow 2 s).const_mul 2 using 1; ring).exp)).congr_deriv
        (by simp only [u, Pi.neg_apply, id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    have hexp_ge : 1 ≤ Real.exp (2 * t ^ 2) := Real.one_le_exp (by positivity)
    simp only [u, a, b, neg_zero, zero_mul, sub_zero]; linarith
  · have he2 : (5 : ℝ) < Real.exp 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum; linarith
    have hexp4 : Real.exp (4 : ℝ) = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    dsimp only [u, a, b]; norm_num; rw [hexp4]; nlinarith

end OuterWeightGronwall

/-! ### 3. Autonomous logistic Riccati ODE `y' = (r - y) * y` -/

section LogisticRiccati

/-- **Exact trajectory of the autonomous logistic Riccati ODE `y' = (r - y) * y`.**
Uses the continuous limit branch `y₀ / (1 + y₀ * t)` at `r = 0` so the trajectory avoids the
`0 / 0` totalized collapse of the naive ratio `r * y₀ / ((r - y₀) * exp (-r * t) + y₀)`. -/
noncomputable def logisticTrajectory (r y₀ t : ℝ) : ℝ :=
  if r = 0 then y₀ / (1 + y₀ * t) else r * y₀ / ((r - y₀) * Real.exp (-r * t) + y₀)

theorem logisticTrajectory_def (r y₀ t : ℝ) :
    logisticTrajectory r y₀ t =
      if r = 0 then y₀ / (1 + y₀ * t) else r * y₀ / ((r - y₀) * Real.exp (-r * t) + y₀) := rfl

theorem logisticTrajectory_zero_rate (y₀ t : ℝ) :
    logisticTrajectory 0 y₀ t = y₀ / (1 + y₀ * t) := by simp [logisticTrajectory_def]

theorem logisticTrajectory_of_ne_zero {r : ℝ} (hr : r ≠ 0) (y₀ t : ℝ) :
    logisticTrajectory r y₀ t = r * y₀ / ((r - y₀) * Real.exp (-r * t) + y₀) := by
  simp [logisticTrajectory_def, hr]

@[simp]
theorem logisticTrajectory_at_zero (r y₀ : ℝ) : logisticTrajectory r y₀ 0 = y₀ := by
  by_cases hr : r = 0
  · subst hr; simp [logisticTrajectory_zero_rate]
  · rw [logisticTrajectory_of_ne_zero hr]; simp [mul_div_cancel_left₀ y₀ hr]

@[simp]
theorem logisticTrajectory_zero_init (r t : ℝ) : logisticTrajectory r 0 t = 0 := by
  by_cases hr : r = 0 <;> simp [logisticTrajectory_def, hr]

/-- Denominator positivity for `ODE.logisticTrajectory` when `0 < r`, `0 ≤ y₀`, `0 ≤ t`. -/
theorem logisticTrajectory_denom_pos {r y₀ t : ℝ} (hr : 0 < r) (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) :
    0 < (r - y₀) * Real.exp (-r * t) + y₀ := by
  have hexp_le : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : 0 < r * Real.exp (-r * t) := mul_pos hr (Real.exp_pos _)
  have h2 : 0 ≤ y₀ * (1 - Real.exp (-r * t)) := mul_nonneg hy₀ (sub_nonneg.mpr hexp_le)
  linarith

/-- Denominator negativity for `ODE.logisticTrajectory` when `r < 0`, `0 ≤ y₀`, `0 ≤ t`. -/
theorem logisticTrajectory_denom_neg {r y₀ t : ℝ} (hr : r < 0) (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) :
    (r - y₀) * Real.exp (-r * t) + y₀ < 0 := by
  have hexp_ge : 1 ≤ Real.exp (-r * t) := Real.one_le_exp (by nlinarith)
  have h1 : r * Real.exp (-r * t) < 0 := mul_neg_of_neg_of_pos hr (Real.exp_pos _)
  have h2 : y₀ * (1 - Real.exp (-r * t)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy₀ (by linarith)
  linarith

/-- The denominator of `ODE.logisticTrajectory` never vanishes for `r ≠ 0`, `0 ≤ y₀`, `0 ≤ t`. -/
theorem logisticTrajectory_denom_ne_zero {r y₀ t : ℝ} (hr : r ≠ 0) (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) :
    (r - y₀) * Real.exp (-r * t) + y₀ ≠ 0 :=
  (lt_or_gt_of_ne hr).elim (fun h ↦ (logisticTrajectory_denom_neg h hy₀ ht).ne)
    (fun h ↦ (logisticTrajectory_denom_pos h hy₀ ht).ne')

/-- **Exact derivative of `ODE.logisticTrajectory`.**
For every `r : ℝ`, `0 ≤ y₀`, and `0 ≤ t`, `logisticTrajectory r y₀` satisfies
`y'(t) = (r - y(t)) * y(t)`. -/
theorem hasDerivAt_logisticTrajectory (r : ℝ) {y₀ t : ℝ} (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) :
    HasDerivAt (logisticTrajectory r y₀)
      ((r - logisticTrajectory r y₀ t) * logisticTrajectory r y₀ t) t := by
  by_cases hr : r = 0
  · subst hr
    have hden_pos : 0 < 1 + y₀ * t := by nlinarith
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + y₀ * s) y₀ t := by
      simpa using ((hasDerivAt_id t).const_mul y₀).const_add 1
    rw [show logisticTrajectory 0 y₀ = fun s ↦ y₀ / (1 + y₀ * s) from
      funext (logisticTrajectory_zero_rate y₀)]
    exact ((hasDerivAt_const t y₀).div hden hden_pos.ne').congr_deriv
      (by field_simp [hden_pos.ne']; ring)
  · have hden_ne := logisticTrajectory_denom_ne_zero hr hy₀ ht
    have hden : HasDerivAt (fun s : ℝ ↦ (r - y₀) * Real.exp (-r * s) + y₀)
        ((r - y₀) * (Real.exp (-r * t) * (-r))) t :=
      (((show HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t by
        simpa using ((hasDerivAt_id t).const_mul (-r)).exp).const_mul (r - y₀)).add_const y₀)
    rw [show logisticTrajectory r y₀ = fun s ↦ r * y₀ / ((r - y₀) * Real.exp (-r * s) + y₀) from
      funext (logisticTrajectory_of_ne_zero hr y₀)]
    refine ((hasDerivAt_const t (r * y₀)).div hden hden_ne).congr_deriv ?_
    have hsub : ∀ x : ℝ, (r - y₀) * x + y₀ ≠ 0 →
        (0 * ((r - y₀) * x + y₀) - r * y₀ * ((r - y₀) * (x * -r))) /
          ((r - y₀) * x + y₀) ^ 2 =
        (r - r * y₀ / ((r - y₀) * x + y₀)) * (r * y₀ / ((r - y₀) * x + y₀)) := fun x hx ↦ by
      field_simp [hx]; ring
    exact hsub (Real.exp (-r * t)) hden_ne

/-- Continuity of `ODE.logisticTrajectory r y₀` on `[0, ∞)` for any `r : ℝ` and `0 ≤ y₀`. -/
theorem continuousOn_logisticTrajectory (r : ℝ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    ContinuousOn (logisticTrajectory r y₀) (Ici 0) :=
  fun _ ht ↦ (hasDerivAt_logisticTrajectory r hy₀ ht).continuousAt.continuousWithinAt

/-- Continuous extension at `r = 0`: `logisticTrajectory r y₀ t → logisticTrajectory 0 y₀ t` as
`r → 0`. -/
theorem tendsto_logisticTrajectory_zero {y₀ t : ℝ} (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) :
    Tendsto (fun r : ℝ ↦ logisticTrajectory r y₀ t) (𝓝 0) (𝓝 (logisticTrajectory 0 y₀ t)) := by
  let D : ℝ → ℝ := fun r ↦ (r - y₀) * Real.exp (-r * t) + y₀
  have hD_deriv : HasDerivAt D (1 + y₀ * t) 0 :=
    (((hasDerivAt_id 0).sub_const y₀).mul
      ((show HasDerivAt (fun r : ℝ ↦ -r * t) (-t) 0 by
        simpa using (hasDerivAt_id 0).neg.mul_const t).exp) |>.add_const y₀).congr_deriv (by simp)
  have hslope : Tendsto (fun r : ℝ ↦ D r / r) (𝓝[≠] 0) (𝓝 (1 + y₀ * t)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hD_deriv).congr' <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by
        simp [D, smul_eq_mul, div_eq_inv_mul]
  have hlim_punct : Tendsto (fun r : ℝ ↦ logisticTrajectory r y₀ t)
      (𝓝[≠] 0) (𝓝 (logisticTrajectory 0 y₀ t)) := by
    rw [logisticTrajectory_zero_rate]
    refine (tendsto_const_nhds.div hslope (by nlinarith : (1 + y₀ * t) ≠ 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [logisticTrajectory_of_ne_zero hr]; simp only [Pi.div_apply, D]
    rw [div_div_eq_mul_div, mul_comm y₀ r]
  rw [← nhdsNE_sup_pure 0]
  exact hlim_punct.sup (tendsto_pure_nhds (fun r ↦ logisticTrajectory r y₀ t) 0)

/-- Nonnegativity of `ODE.logisticTrajectory` for all `r : ℝ`, `0 ≤ y₀`, `0 ≤ t`. -/
theorem logisticTrajectory_nonneg (r : ℝ) {y₀ t : ℝ} (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) :
    0 ≤ logisticTrajectory r y₀ t := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [logisticTrajectory_of_ne_zero hr.ne]
    exact div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hr.le hy₀)
      (logisticTrajectory_denom_neg hr hy₀ ht).le
  · rw [logisticTrajectory_zero_rate]; exact div_nonneg hy₀ (by nlinarith)
  · rw [logisticTrajectory_of_ne_zero hr.ne']
    exact div_nonneg (mul_nonneg hr.le hy₀) (logisticTrajectory_denom_pos hr hy₀ ht).le

/-- Strict positivity of `ODE.logisticTrajectory` for all `r : ℝ`, `0 < y₀`, `0 ≤ t`. -/
theorem logisticTrajectory_pos (r : ℝ) {y₀ t : ℝ} (hy₀ : 0 < y₀) (ht : 0 ≤ t) :
    0 < logisticTrajectory r y₀ t := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [logisticTrajectory_of_ne_zero hr.ne]
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hr hy₀)
      (logisticTrajectory_denom_neg hr hy₀.le ht)
  · rw [logisticTrajectory_zero_rate]; exact div_pos hy₀ (by nlinarith)
  · rw [logisticTrajectory_of_ne_zero hr.ne']
    exact div_pos (mul_pos hr hy₀) (logisticTrajectory_denom_pos hr hy₀.le ht)

/-- Universal upper bound `logisticTrajectory r y₀ t ≤ max r y₀` for all `r : ℝ`, `0 ≤ y₀`,
`0 ≤ t`. -/
theorem logisticTrajectory_le_max (r : ℝ) {y₀ t : ℝ} (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) :
    logisticTrajectory r y₀ t ≤ max r y₀ := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [logisticTrajectory_of_ne_zero hr.ne, max_eq_right (hr.le.trans hy₀),
      div_le_iff_of_neg (logisticTrajectory_denom_neg hr hy₀ ht)]
    have hexp_ge : 1 ≤ Real.exp (-r * t) := Real.one_le_exp (by nlinarith)
    have : y₀ * (r - y₀) * (Real.exp (-r * t) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hy₀ (by linarith))
        (by linarith)
    linarith
  · rw [logisticTrajectory_zero_rate, max_eq_right hy₀]; exact div_le_self hy₀ (by nlinarith)
  · rw [logisticTrajectory_of_ne_zero hr.ne',
      div_le_iff₀ (logisticTrajectory_denom_pos hr hy₀ ht)]
    rcases le_total y₀ r with hle | hle
    · rw [max_eq_left hle]
      have : 0 ≤ (r - y₀) * Real.exp (-r * t) :=
        mul_nonneg (sub_nonneg.mpr hle) (Real.exp_pos _).le
      nlinarith
    · rw [max_eq_right hle]
      have hexp_le : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have : 0 ≤ (y₀ - r) * (1 - Real.exp (-r * t)) :=
        mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hexp_le)
      nlinarith

/-- If `0 ≤ y₀ ≤ r` and `0 ≤ t`, then `ODE.logisticTrajectory r y₀ t ≤ r`. -/
theorem logisticTrajectory_le_rate {r y₀ t : ℝ} (hy₀ : 0 ≤ y₀) (hyr : y₀ ≤ r) (ht : 0 ≤ t) :
    logisticTrajectory r y₀ t ≤ r := by
  simpa only [max_eq_left hyr] using logisticTrajectory_le_max r hy₀ ht

/-- If `0 ≤ y₀ ≤ 1`, `r ≤ 1`, and `0 ≤ t`, then `ODE.logisticTrajectory r y₀ t ≤ 1`. -/
theorem logisticTrajectory_le_one {r y₀ t : ℝ} (hy₀ : 0 ≤ y₀) (hy1 : y₀ ≤ 1) (hr1 : r ≤ 1)
    (ht : 0 ≤ t) : logisticTrajectory r y₀ t ≤ 1 :=
  (logisticTrajectory_le_max r hy₀ ht).trans (max_le hr1 hy1)

private lemma logistic_diff_le_zero {r T : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) (h0 : f 0 ≤ g 0)
    (hf' : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t) (hg' : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, f' t - g' t ≤ (r - f t - g t) * (f t - g t)) :
    ∀ t ∈ Icc 0 T, f t ≤ g t := fun t ht ↦ by
  have hf_sub := hf.mono (Icc_subset_Icc_right ht.2)
  have hg_sub := hg.mono (Icc_subset_Icc_right ht.2)
  let q : ℝ → ℝ := fun s ↦ r - f s - g s
  have hq_cont : ContinuousOn q (Icc 0 t) := (continuousOn_const.sub hf_sub).sub hg_sub
  have hw_le := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1
    (f := fun s ↦ f s - g s) (f' := fun s ↦ f' s - g' s)
    (hf_sub.sub hg_sub) (hq_cont.mono Ioo_subset_Icc_self)
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht.1]))
    (fun s hs ↦ (hf' s ⟨hs.1, hs.2.trans_le ht.2⟩).sub (hg' s ⟨hs.1, hs.2.trans_le ht.2⟩))
    (fun s hs ↦ hineq s ⟨hs.1, hs.2.trans_le ht.2⟩)
  have hmul_le : (f 0 - g 0) * Real.exp (∫ s in (0 : ℝ)..t, q s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h0) (Real.exp_pos _).le
  linarith

/-- **Upper differential comparison for the autonomous logistic Riccati ODE.**
If `0 ≤ y₀`, `y` is continuous on `[0, T]`, `y 0 ≤ y₀`, and `y'(t) ≤ (r - y(t)) * y(t)` on
`(0, T)`, then `y(t) ≤ ODE.logisticTrajectory r y₀ t` for all `t ∈ [0, T]`. -/
theorem le_logisticTrajectory_of_hasDerivAt_le {r y₀ T : ℝ} {y y' : ℝ → ℝ}
    (hy₀ : 0 ≤ y₀) (hy_cont : ContinuousOn y (Icc 0 T)) (hy_init : y 0 ≤ y₀)
    (hy' : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, y' t ≤ (r - y t) * y t) :
    ∀ t ∈ Icc 0 T, y t ≤ logisticTrajectory r y₀ t :=
  logistic_diff_le_zero (r := r) hy_cont
    ((continuousOn_logisticTrajectory r hy₀).mono fun _ hs ↦ hs.1)
    (by simpa only [logisticTrajectory_at_zero] using hy_init)
    hy' (fun _ hs ↦ hasDerivAt_logisticTrajectory r hy₀ hs.1.le)
    (fun s hs ↦ by nlinarith [hineq s hs])

/-- **Lower differential comparison for the autonomous logistic Riccati ODE.**
If `0 ≤ y₀`, `y` is continuous on `[0, T]`, `y₀ ≤ y 0`, and `(r - y(t)) * y(t) ≤ y'(t)` on
`(0, T)`, then `ODE.logisticTrajectory r y₀ t ≤ y(t)` for all `t ∈ [0, T]`. -/
theorem logisticTrajectory_le_of_le_hasDerivAt {r y₀ T : ℝ} {y y' : ℝ → ℝ}
    (hy₀ : 0 ≤ y₀) (hy_cont : ContinuousOn y (Icc 0 T)) (hy_init : y₀ ≤ y 0)
    (hy' : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, (r - y t) * y t ≤ y' t) :
    ∀ t ∈ Icc 0 T, logisticTrajectory r y₀ t ≤ y t :=
  logistic_diff_le_zero (r := r)
    ((continuousOn_logisticTrajectory r hy₀).mono fun _ hs ↦ hs.1) hy_cont
    (by simpa only [logisticTrajectory_at_zero] using hy_init)
    (fun _ hs ↦ hasDerivAt_logisticTrajectory r hy₀ hs.1.le) hy'
    (fun s hs ↦ by nlinarith [hineq s hs])

/-- **Uniqueness theorem for the autonomous logistic Riccati ODE.**
Any continuous solution `y` of `y'(t) = (r - y(t)) * y(t)` on `[0, T]` with initial value
`y 0 = y₀ ≥ 0` agrees with `ODE.logisticTrajectory r y₀` on `[0, T]`. -/
theorem eq_logisticTrajectory_of_hasDerivAt {r y₀ T : ℝ} {y : ℝ → ℝ}
    (hy₀ : 0 ≤ y₀) (hy_cont : ContinuousOn y (Icc 0 T)) (hy_init : y 0 = y₀)
    (hy' : ∀ t ∈ Ioo 0 T, HasDerivAt y ((r - y t) * y t) t) :
    ∀ t ∈ Icc 0 T, y t = logisticTrajectory r y₀ t := fun t ht ↦
  le_antisymm
    (le_logisticTrajectory_of_hasDerivAt_le hy₀ hy_cont hy_init.le hy' (fun _ _ ↦ le_rfl) t ht)
    (logisticTrajectory_le_of_le_hasDerivAt hy₀ hy_cont hy_init.ge hy' (fun _ _ ↦ le_rfl) t ht)

/-- **Totalized-ratio collapse witness at `r = 0`.**
At `r = 0`, `y₀ = 1 / 2`, `t = 1`, the unbranched formula
`r * y₀ / ((r - y₀) * Real.exp (-r * t) + y₀)` evaluates to `0 / 0 = 0`, whereas the true logistic
trajectory `ODE.logisticTrajectory 0 (1 / 2) 1` equals `1 / 3 ≠ 0`. -/
theorem exists_zero_rate_logistic_ratio_collapse :
    ∃ r y₀ t : ℝ, 0 ≤ y₀ ∧ 0 ≤ t ∧
      r * y₀ / ((r - y₀) * Real.exp (-r * t) + y₀) = 0 ∧
      logisticTrajectory r y₀ t = 1 / 3 ∧
      r * y₀ / ((r - y₀) * Real.exp (-r * t) + y₀) ≠ logisticTrajectory r y₀ t :=
  ⟨0, 1 / 2, 1, by norm_num, by norm_num, by norm_num,
    by rw [logisticTrajectory_zero_rate]; norm_num,
    by rw [logisticTrajectory_zero_rate]; norm_num⟩

end LogisticRiccati

/-! ### 4. Superlinear power zero-trapping inequality -/

section SuperlinearZeroTrap

/-- **Superlinear power zero-trapping inequality.**
For any exponent `p ≥ 1` and any real constant `C : ℝ` (of either sign), if `y` is continuous and
nonnegative on `[a, b]` with `y a = 0` and `y' t ≤ C * (y t) ^ p` on `(a, b)`, then `y` vanishes
identically on `[a, b]`. -/
theorem eq_zero_of_hasDerivAt_le_mul_rpow {y y' : ℝ → ℝ} {a b C p : ℝ}
    (hp : 1 ≤ p) (hy : ContinuousOn y (Icc a b)) (hy₀ : ∀ t ∈ Icc a b, 0 ≤ y t)
    (hya : y a = 0) (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo a b, y' t ≤ C * y t ^ p) :
    ∀ t ∈ Icc a b, y t = 0 := fun t ht ↦ by
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (ht.1.trans ht.2)) hy
  refine TauCeti.eq_zero_on_interval_of_deriv_le_mul hy
    (fun s hs ↦ (hy' s hs).differentiableAt) hya hy₀
    (C := max C 0 * y t_max ^ (p - 1)) ?_ ht
  intro s hs
  have hys : 0 ≤ y s := hy₀ s (Ioo_subset_Icc_self hs)
  have hsplit : y s ^ p = y s ^ (p - 1) * y s := by
    rcases hys.eq_or_lt with hzero | hpos
    · rw [← hzero, Real.zero_rpow (by linarith), mul_zero]
    · conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add hpos, Real.rpow_one]
  rw [(hy' s hs).deriv]
  calc y' s ≤ C * y s ^ p := hineq s hs
    _ ≤ max C 0 * y s ^ p :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hys p)
    _ = max C 0 * y s ^ (p - 1) * y s := by rw [hsplit, mul_assoc]
    _ ≤ max C 0 * y t_max ^ (p - 1) * y s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hys (ht_max (Ioo_subset_Icc_self hs)) (sub_nonneg.mpr hp))
        (le_max_right C 0)) hys

/-- **Superlinear zero-trapping specialization for `p = 3 / 2`.**
If `y` is continuous and nonnegative on `[a, b]` with `y a = 0` and
`y' t ≤ C * (y t) ^ (3 / 2)` on `(a, b)`, then `y t = 0` for all `t ∈ [a, b]`. -/
theorem eq_zero_of_hasDerivAt_le_mul_rpow_three_halves {y y' : ℝ → ℝ} {a b C : ℝ}
    (hy : ContinuousOn y (Icc a b)) (hy₀ : ∀ t ∈ Icc a b, 0 ≤ y t)
    (hya : y a = 0) (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo a b, y' t ≤ C * y t ^ (3 / 2 : ℝ)) :
    ∀ t ∈ Icc a b, y t = 0 :=
  eq_zero_of_hasDerivAt_le_mul_rpow (by norm_num) hy hy₀ hya hy' hineq

/-- **Sublinear Peano branching counterexample for every `p ∈ (0, 1)`.**
For any `p ∈ (0, 1)`, `y(t) = ((1 - p) * t) ^ (1 / (1 - p))` on `[0, 1]` satisfies `y 0 = 0`,
`0 ≤ y t`, `HasDerivAt y ((y t) ^ p) t` for all `t ∈ (0, 1)`, and `0 < y 1`. -/
theorem exists_nonzero_sol_hasDerivAt_rpow {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ y : ℝ → ℝ,
      ContinuousOn y (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ y t) ∧ y 0 = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (y t ^ p) t) ∧ 0 < y 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  let q : ℝ := (1 - p)⁻¹
  have hq_pos : 0 < q := inv_pos.mpr h1p
  let y : ℝ → ℝ := fun t ↦ ((1 - p) * t) ^ q
  refine ⟨y, fun _ _ ↦ ((continuous_const.mul continuous_id).continuousAt.rpow_const
      (Or.inr hq_pos.le)).continuousWithinAt,
    fun _ ht ↦ Real.rpow_nonneg (mul_nonneg h1p.le ht.1) q,
    by simp [y, Real.zero_rpow hq_pos.ne'], ?_,
    by dsimp only [y]; rw [mul_one]; exact Real.rpow_pos_of_pos h1p q⟩
  intro t ht
  have harg : 0 < (1 - p) * t := mul_pos h1p ht.1
  refine ((show HasDerivAt (fun s : ℝ ↦ (1 - p) * s) (1 - p) t by
    simpa using (hasDerivAt_id t).const_mul (1 - p)).rpow_const (p := q)
    (Or.inl harg.ne')).congr_deriv ?_
  have hqp : (1 - p) * q = 1 := mul_inv_cancel₀ h1p.ne'
  have hexp : q - 1 = q * p := by dsimp only [q]; field_simp [h1p.ne']; ring
  rw [hqp, one_mul, hexp, Real.rpow_mul harg.le]

/-- **Explicit sublinear Peano branching counterexample for `p = 1 / 2`.**
On `[0, 1]`, `y(t) = (t / 2) ^ 2` satisfies `y 0 = 0`, `0 ≤ y t`, and
`HasDerivAt y ((y t) ^ (1 / 2)) t` for all `t ∈ (0, 1)`, yet `y 1 = 1 / 4 ≠ 0`. -/
theorem exists_nonzero_sol_hasDerivAt_rpow_half :
    ∃ y : ℝ → ℝ,
      ContinuousOn y (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ y t) ∧ y 0 = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (y t ^ (1 / 2 : ℝ)) t) ∧
      y 1 = 1 / 4 ∧ y 1 ≠ 0 := by
  let y : ℝ → ℝ := fun t ↦ (t / 2) ^ 2
  refine ⟨y, (Continuous.continuousOn (by fun_prop)), fun _ _ ↦ sq_nonneg _, by norm_num [y], ?_,
    by norm_num [y], by norm_num [y]⟩
  intro t ht
  have hd : HasDerivAt y (t / 2) t := by
    convert ((show HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t by
      simpa using (hasDerivAt_id t).div_const 2).pow 2) using 1; ring
  exact hd.congr_deriv (by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith [ht.1])])

end SuperlinearZeroTrap

end ODE
