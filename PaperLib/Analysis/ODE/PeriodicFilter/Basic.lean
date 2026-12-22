module

public import PaperLib.Analysis.ODE.PeriodicBernoulli

import PaperLib.Analysis.ODE.PeriodicFilter.Convexity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Stable First-Order Periodic Filters and Parametric Regularity

This module develops the forward variation-of-constants operator `PaperLib.ODE.scalarFilterIVP`
and the compact-interval periodic Green operator `PaperLib.ODE.scalarPeriodicFilter` for scalar
stable first-order linear filters `z'(t) = -a * z(t) + p(t)`:

1. **Forward variation-of-constants operator (`PaperLib.ODE.scalarFilterIVP`) and scalar CICS**:
   - Global/half-line differentiability (`PaperLib.ODE.hasDerivAt_scalarFilterIVP`,
     `PaperLib.ODE.hasDerivWithinAt_scalarFilterIVP_Ici`) and uniqueness
     (`PaperLib.ODE.eq_scalarFilterIVP_of_hasDerivWithinAt`).
   - Exact exponential contraction identity (`PaperLib.ODE.sub_eq_exp_mul_of_hasDerivWithinAt`,
     `PaperLib.ODE.abs_sub_eq_exp_mul_of_hasDerivWithinAt`), comparison monotonicity
     (`PaperLib.ODE.scalarFilterIVP_mono`), uniform boundedness
     (`PaperLib.ODE.abs_scalarFilterIVP_le`), and scalar Converging-Input Converging-State
     (`PaperLib.ODE.tendsto_zero_of_hasDerivWithinAt_neg_mul_add`).
2. **Compact-interval periodic Green operator (`PaperLib.ODE.scalarPeriodicFilter`)**:
   - `T`-periodicity (`PaperLib.ODE.periodic_scalarPeriodicFilter`), `HasDerivAt` without assuming
     differentiability of `p` (`PaperLib.ODE.hasDerivAt_scalarPeriodicFilter`), and uniqueness among
     `T`-periodic solutions (`PaperLib.ODE.eq_scalarPeriodicFilter_of_periodic_hasDerivAt`).
   - Periodic time average `a⁻¹ * ODE.periodicAverage T p`
     (`PaperLib.ODE.periodicAverage_scalarPeriodicFilter`), range bounds, and closed-form harmonic
     response (`PaperLib.ODE.scalarPeriodicFilter_sin_cos`).
3. **Parametric regularity and rate-positivity sharpness**:
   - Joint parameter-time continuity (`PaperLib.ODE.continuousOn_scalarPeriodicFilter_param`) and
     differentiation under the filter with respect to a scalar parameter alone
     (`PaperLib.ODE.hasDerivAt_scalarPeriodicFilter_param`).
   - Sharpness counterexample for `a > 0`
     (`PaperLib.ODE.not_exists_periodic_hasDerivAt_zero_rate_const_one`).

## Main definitions

- `PaperLib.ODE.scalarFilterIVP`: forward variation-of-constants trajectory for
  `z'(t) = -a * z(t) + p(t)`.
- `PaperLib.ODE.scalarPeriodicFilter`: compact-interval periodic Green operator for
  `z'(t) = -a * z(t) + p(t)`.

## Main results

- `PaperLib.ODE.hasDerivAt_scalarFilterIVP`,
  `PaperLib.ODE.hasDerivWithinAt_scalarFilterIVP_Ici`,
  `PaperLib.ODE.eq_scalarFilterIVP_of_hasDerivWithinAt`,
  `PaperLib.ODE.sub_eq_exp_mul_of_hasDerivWithinAt`,
  `PaperLib.ODE.abs_sub_eq_exp_mul_of_hasDerivWithinAt`,
  `PaperLib.ODE.scalarFilterIVP_mono`, `PaperLib.ODE.abs_scalarFilterIVP_le`,
  `PaperLib.ODE.tendsto_zero_of_hasDerivWithinAt_neg_mul_add`
- `PaperLib.ODE.periodic_scalarPeriodicFilter`, `PaperLib.ODE.hasDerivAt_scalarPeriodicFilter`,
  `PaperLib.ODE.eq_scalarPeriodicFilter_of_periodic_hasDerivAt`,
  `PaperLib.ODE.periodicAverage_scalarPeriodicFilter`, `PaperLib.ODE.scalarPeriodicFilter_sin_cos`
- `PaperLib.ODE.continuousOn_scalarPeriodicFilter_param`,
  `PaperLib.ODE.hasDerivAt_scalarPeriodicFilter_param`
- `PaperLib.ODE.not_exists_periodic_hasDerivAt_zero_rate_const_one`

## References

- P. Hartman, *Ordinary Differential Equations*, SIAM, 2002, `doi:10.1137/1.9780898719222`.
- E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I*,
  Springer, 1987, `doi:10.1007/978-3-662-12607-3`.
- G. Floquet, *Sur les équations différentielles linéaires à coefficients périodiques*,
  *Ann. Sci. Éc. Norm. Supér.* 12 (1883), 47–88, `doi:10.24033/asens.220`.
* Ram Massas, Michael Margaliot, *Gain of Entrainment in Nonlinear Cascades*, arXiv:2608.15214
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Interval intervalIntegral

namespace PaperLib.ODE

open _root_.ODE

/-! ### 1. Forward variation-of-constants operator and scalar CICS -/

/-- Forward variation-of-constants trajectory
`t ↦ exp (-a * (t - t₀)) * z₀ + ∫ s in t₀..t, exp (-a * (t - s)) * p s` for the scalar linear
filter `z'(t) = -a * z(t) + p(t)` with initial state `z(t₀) = z₀`. -/
noncomputable def scalarFilterIVP (a t₀ z₀ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-a * (t - t₀)) * z₀ + ∫ s in t₀..t, Real.exp (-a * (t - s)) * p s

/-- Definitional equation for `PaperLib.ODE.scalarFilterIVP`. -/
theorem scalarFilterIVP_def (a t₀ z₀ : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    scalarFilterIVP a t₀ z₀ p t =
      Real.exp (-a * (t - t₀)) * z₀ + ∫ s in t₀..t, Real.exp (-a * (t - s)) * p s := by rfl

@[simp, grind =]
theorem scalarFilterIVP_self (a t₀ z₀ : ℝ) (p : ℝ → ℝ) :
    scalarFilterIVP a t₀ z₀ p t₀ = z₀ := by
  simp [scalarFilterIVP_def]

private lemma scalarFilterIVP_eq_exp_mul (a t₀ z₀ : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    scalarFilterIVP a t₀ z₀ p t =
      Real.exp (-a * t) * (Real.exp (a * t₀) * z₀ + ∫ s in t₀..t, Real.exp (a * s) * p s) := by
  rw [scalarFilterIVP_def, mul_add, ← mul_assoc, ← Real.exp_add,
    ← intervalIntegral.integral_const_mul]
  congr 1
  · congr 2; ring
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring

/-- For globally continuous `p : ℝ → ℝ`, `scalarFilterIVP a t₀ z₀ p` solves
`z'(t) = -a * z(t) + p(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_scalarFilterIVP (a t₀ z₀ : ℝ) {p : ℝ → ℝ} (hp : Continuous p) (t : ℝ) :
    HasDerivAt (scalarFilterIVP a t₀ z₀ p)
      (-a * scalarFilterIVP a t₀ z₀ p t + p t) t := by
  have hcont : Continuous (fun s ↦ Real.exp (a * s) * p s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hp
  have hfun : scalarFilterIVP a t₀ z₀ p = fun x ↦
      Real.exp (-a * x) * (Real.exp (a * t₀) * z₀ + ∫ s in t₀..x, Real.exp (a * s) * p s) :=
    funext (scalarFilterIVP_eq_exp_mul a t₀ z₀ p)
  have hexp : HasDerivAt (fun x ↦ Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
  have hint : HasDerivAt (fun x ↦ Real.exp (a * t₀) * z₀ + ∫ s in t₀..x, Real.exp (a * s) * p s)
      (Real.exp (a * t) * p t) t := by
    simpa using (hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add
      (Real.exp (a * t₀) * z₀)
  rw [hfun]
  refine (hexp.mul hint).congr_deriv ?_
  have hcancel : Real.exp (-a * t) * (Real.exp (a * t) * p t) = p t := by
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
    rw [Real.exp_zero, one_mul]
  linarith

/-- For `p` continuous on `[t₀, ∞)`, `scalarFilterIVP a t₀ z₀ p` solves
`z'(t) = -a * z(t) + p(t)` within `[t₀, ∞)` at every `t ∈ [t₀, ∞)`. -/
theorem hasDerivWithinAt_scalarFilterIVP_Ici (a t₀ z₀ : ℝ) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Ici t₀)) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (scalarFilterIVP a t₀ z₀ p)
      (-a * scalarFilterIVP a t₀ z₀ p t + p t) (Ici t₀) t := by
  let p' : ℝ → ℝ := fun s ↦ p (max t₀ s)
  have hp' : Continuous p' :=
    hp.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hcongr : EqOn (scalarFilterIVP a t₀ z₀ p) (scalarFilterIVP a t₀ z₀ p') (Ici t₀) := by
    intro x hx
    rw [scalarFilterIVP_def, scalarFilterIVP_def]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx] at hs
    simp [p', max_eq_right hs.1]
  have hp't : p' t = p t := by simp [p', max_eq_right ht]
  have hd := (hasDerivAt_scalarFilterIVP a t₀ z₀ hp' t).hasDerivWithinAt (s := Ici t₀)
  rw [← hcongr ht, hp't] at hd
  exact hd.congr hcongr (hcongr ht)

/-- **Homogeneous difference law**: any two solutions `z₁, z₂` of `z'(t) = -a * z(t) + p(t)` on an
order-connected interval `J ⊆ ℝ` satisfy
`z₁ t - z₂ t = exp (-a * (t - t₀)) * (z₁ t₀ - z₂ t₀)` for all `t₀, t ∈ J`. -/
theorem sub_eq_exp_mul_of_hasDerivWithinAt {a : ℝ} {p z₁ z₂ : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected)
    (hz₁ : ∀ t ∈ J, HasDerivWithinAt z₁ (-a * z₁ t + p t) J t)
    (hz₂ : ∀ t ∈ J, HasDerivWithinAt z₂ (-a * z₂ t + p t) J t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    z₁ t - z₂ t = Real.exp (-a * (t - t₀)) * (z₁ t₀ - z₂ t₀) := by
  let w : ℝ → ℝ := fun s ↦ Real.exp (a * s) * (z₁ s - z₂ s)
  have hw : ∀ u ∈ J, HasDerivWithinAt w 0 J u := fun u hu ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul a).exp
    have hdiff : HasDerivWithinAt (fun s ↦ z₁ s - z₂ s) (-a * (z₁ u - z₂ u)) J u := by
      refine ((hz₁ u hu).sub (hz₂ u hu)).congr_deriv ?_
      ring
    refine (hexp.hasDerivWithinAt.mul hdiff).congr_deriv ?_
    ring
  have hw_eq : ∀ {u v : ℝ}, u ∈ J → v ∈ J → u ≤ v → w u = w v := by
    intro u v hu hv huv
    have hsub : Icc u v ⊆ J := hJ.out hu hv
    have hcont : ContinuousOn w (Icc u v) :=
      fun s hs ↦ ((hw s (hsub hs)).mono hsub).continuousWithinAt
    have hderiv : ∀ s ∈ Ioo u v, HasDerivAt w 0 s := fun s hs ↦
      (hw s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (mem_of_superset (Icc_mem_nhds hs.1 hs.2) hsub)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hcont hderiv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    linarith
  have hwt : w t = w t₀ := by
    rcases le_total t₀ t with hle | hle
    · exact (hw_eq ht₀ ht hle).symm
    · exact hw_eq ht ht₀ hle
  calc z₁ t - z₂ t
      = Real.exp (-a * t) * w t := by
        dsimp [w]
        rw [← mul_assoc, ← Real.exp_add]
        have hzero : -a * t + a * t = 0 := by ring
        rw [hzero, Real.exp_zero, one_mul]
    _ = Real.exp (-a * t) * w t₀ := by rw [hwt]
    _ = Real.exp (-a * (t - t₀)) * (z₁ t₀ - z₂ t₀) := by
        dsimp [w]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring

/-- Exact exponential contraction identity for absolute state differences on `J`. -/
theorem abs_sub_eq_exp_mul_of_hasDerivWithinAt {a : ℝ} {p z₁ z₂ : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected)
    (hz₁ : ∀ t ∈ J, HasDerivWithinAt z₁ (-a * z₁ t + p t) J t)
    (hz₂ : ∀ t ∈ J, HasDerivWithinAt z₂ (-a * z₂ t + p t) J t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    |z₁ t - z₂ t| = Real.exp (-a * (t - t₀)) * |z₁ t₀ - z₂ t₀| := by
  rw [sub_eq_exp_mul_of_hasDerivWithinAt hJ hz₁ hz₂ ht₀ ht, abs_mul,
    abs_of_pos (Real.exp_pos _)]

/-- **Uniqueness of forward solutions**: every solution `z` of `z'(t) = -a * z(t) + p(t)` within
`[t₀, ∞)` (with `p` continuous on `[t₀, ∞)`) coincides on `[t₀, ∞)` with
`scalarFilterIVP a t₀ (z t₀) p`. -/
theorem eq_scalarFilterIVP_of_hasDerivWithinAt {a t₀ : ℝ} {p z : ℝ → ℝ}
    (hp : ContinuousOn p (Ici t₀))
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (-a * z t + p t) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    z t = scalarFilterIVP a t₀ (z t₀) p t := by
  have hsub := sub_eq_exp_mul_of_hasDerivWithinAt ordConnected_Ici hz
    (fun s hs ↦ hasDerivWithinAt_scalarFilterIVP_Ici a t₀ (z t₀) hp hs) self_mem_Ici ht
  rw [scalarFilterIVP_self, sub_self, mul_zero, sub_eq_zero] at hsub
  exact hsub

/-- **Comparison monotonicity** of `scalarFilterIVP` on `[t₀, ∞)` with respect to initial state
and input. -/
theorem scalarFilterIVP_mono {a t₀ z₁ z₂ : ℝ} {p₁ p₂ : ℝ → ℝ}
    (hp₁ : ContinuousOn p₁ (Ici t₀)) (hp₂ : ContinuousOn p₂ (Ici t₀))
    (hz : z₁ ≤ z₂) (hp : ∀ s ∈ Ici t₀, p₁ s ≤ p₂ s) {t : ℝ} (ht : t ∈ Ici t₀) :
    scalarFilterIVP a t₀ z₁ p₁ t ≤ scalarFilterIVP a t₀ z₂ p₂ t := by
  rw [scalarFilterIVP_def, scalarFilterIVP_def]
  refine add_le_add (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le) ?_
  have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-a * (t - s)) * p₁ s) volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      |>.continuousOn.mul (hp₁.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
  have hint2 : IntervalIntegrable (fun s ↦ Real.exp (-a * (t - s)) * p₂ s) volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      |>.continuousOn.mul (hp₂.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
  exact intervalIntegral.integral_mono_on ht hint1 hint2 fun s hs ↦
    mul_le_mul_of_nonneg_left (hp s hs.1) (Real.exp_pos _).le

/-- Nonnegativity of `scalarFilterIVP` on `[t₀, ∞)` when `0 ≤ z₀` and `0 ≤ p` on `[t₀, ∞)`. -/
theorem scalarFilterIVP_nonneg {a t₀ z₀ : ℝ} {p : ℝ → ℝ} (hz₀ : 0 ≤ z₀)
    (hp : ∀ s ∈ Ici t₀, 0 ≤ p s) {t : ℝ} (ht : t ∈ Ici t₀) :
    0 ≤ scalarFilterIVP a t₀ z₀ p t := by
  rw [scalarFilterIVP_def]
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le hz₀)
    (intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (hp s hs.1))

private lemma integral_exp_neg_mul_sub_eq {a t₀ t : ℝ} (ha : a ≠ 0) :
    ∫ s in t₀..t, Real.exp (-a * (t - s)) = (1 - Real.exp (-a * (t - t₀))) / a := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-a * (t - s)) / a
  have hderiv : ∀ s ∈ uIcc t₀ t, HasDerivAt F (Real.exp (-a * (t - s))) s := by
    intro s _
    have hlin : HasDerivAt (fun r ↦ -a * (t - r)) a s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-a)
    refine (hlin.exp.div_const a).congr_deriv ?_
    field_simp [ha]
  have hcont : Continuous (fun s ↦ Real.exp (-a * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t₀ t)]
  dsimp [F]
  rw [sub_self, mul_zero, Real.exp_zero]
  ring

/-- Uniform state bound on `[t₀, ∞)` for `scalarFilterIVP` when `0 < a` and `|p| ≤ M` on
`[t₀, ∞)`. -/
theorem abs_scalarFilterIVP_le {a t₀ z₀ M : ℝ} {p : ℝ → ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hp_bdd : ∀ s ∈ Ici t₀, |p s| ≤ M) {t : ℝ} (ht : t ∈ Ici t₀) :
    |scalarFilterIVP a t₀ z₀ p t| ≤ |z₀| + M / a := by
  rw [scalarFilterIVP_def]
  have h1 : |Real.exp (-a * (t - t₀)) * z₀| ≤ |z₀| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-a * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(show t₀ ≤ t from ht)])
    nlinarith [abs_nonneg z₀]
  have hint_g : IntervalIntegrable (fun s ↦ Real.exp (-a * (t - s)) * M) volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const).intervalIntegrable t₀ t
  have h2 : |∫ s in t₀..t, Real.exp (-a * (t - s)) * p s| ≤ M / a := by
    calc |∫ s in t₀..t, Real.exp (-a * (t - s)) * p s|
        = ‖∫ s in t₀..t, Real.exp (-a * (t - s)) * p s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in t₀..t, Real.exp (-a * (t - s)) * M := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ hint_g
          exact Eventually.of_forall fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (hp_bdd s hs.1.le) (Real.exp_pos _).le
      _ = ((1 - Real.exp (-a * (t - t₀))) / a) * M := by
          rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul_sub_eq ha.ne']
      _ ≤ (1 / a) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM
          exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * (t - t₀))]) ha.le
      _ = M / a := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Scalar Converging-Input Converging-State (CICS)**: if `0 < a`, `q` is continuous on
`[t₀, ∞)` with `q(t) → 0` as `t → ∞`, and `r` solves `r'(t) = -a * r(t) + q(t)` within `[t₀, ∞)`,
then `r(t) → 0` as `t → ∞`. -/
theorem tendsto_zero_of_hasDerivWithinAt_neg_mul_add {a t₀ : ℝ} {q r : ℝ → ℝ} (ha : 0 < a)
    (hq_cont : ContinuousOn q (Ici t₀))
    (hr : ∀ t ∈ Ici t₀, HasDerivWithinAt r (-a * r t + q t) (Ici t₀) t)
    (hq_lim : Tendsto q atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hq_lim (a * ε / 2) (by positivity)
  set t₁ : ℝ := max t₀ T₁
  have ht₁ : t₀ ≤ t₁ := le_max_left _ _
  have hr_shift : ∀ t ∈ Ici t₁, HasDerivWithinAt r (-a * r t + q t) (Ici t₁) t :=
    fun t ht ↦ (hr t (ht₁.trans ht)).mono (Ici_subset_Ici.mpr ht₁)
  have hq_shift : ContinuousOn q (Ici t₁) := hq_cont.mono (Ici_subset_Ici.mpr ht₁)
  have hexp_lim : Tendsto (fun t ↦ Real.exp (-a * (t - t₁)) * |r t₁|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t - t₁) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t₁) tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ -(a * (t - t₁))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop ha)
    have h3 : Tendsto (fun t : ℝ ↦ Real.exp (-a * (t - t₁))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp h2
    simpa only [zero_mul] using h3.mul_const |r t₁|
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
  refine ⟨max t₁ T₂, fun t ht ↦ ?_⟩
  have ht_t₁ : t₁ ≤ t := (le_max_left t₁ T₂).trans ht
  have heq := eq_scalarFilterIVP_of_hasDerivWithinAt hq_shift hr_shift ht_t₁
  rw [Real.dist_eq, sub_zero, heq, scalarFilterIVP_def]
  have hterm1 : |Real.exp (-a * (t - t₁)) * r t₁| < ε / 2 := by
    have h := hT₂ t ((le_max_right t₁ T₂).trans ht)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← abs_of_pos (Real.exp_pos _),
      ← abs_mul] at h
  have hint_g : IntervalIntegrable (fun s ↦ Real.exp (-a * (t - s)) * (a * ε / 2)) volume t₁ t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const).intervalIntegrable t₁ t
  have hterm2 : |∫ s in t₁..t, Real.exp (-a * (t - s)) * q s| ≤ ε / 2 := by
    calc |∫ s in t₁..t, Real.exp (-a * (t - s)) * q s|
        = ‖∫ s in t₁..t, Real.exp (-a * (t - s)) * q s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in t₁..t, Real.exp (-a * (t - s)) * (a * ε / 2) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht_t₁ ?_ hint_g
          exact Eventually.of_forall fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hqs := hT₁ s ((le_max_right t₀ T₁).trans hs.1.le)
            rw [Real.dist_eq, sub_zero] at hqs
            exact mul_le_mul_of_nonneg_left hqs.le (Real.exp_pos _).le
      _ = ((1 - Real.exp (-a * (t - t₁))) / a) * (a * ε / 2) := by
          rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul_sub_eq ha.ne']
      _ ≤ (1 / a) * (a * ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * (t - t₁))]) ha.le
      _ = ε / 2 := by field_simp [ha.ne']
  exact (abs_add_le _ _).trans_lt (by linarith)

/-! ### 2. Compact-interval periodic Green operator `PaperLib.ODE.scalarPeriodicFilter` -/

/-- The compact-interval periodic Green operator
`t ↦ (1 - exp (-a * T))⁻¹ * ∫ u in 0..T, exp (-a * u) * p (t - u)` mapping a `T`-periodic input `p`
to the unique `T`-periodic solution of `z'(t) = -a * z(t) + p(t)`. -/
noncomputable def scalarPeriodicFilter (T a : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - Real.exp (-a * T))⁻¹ * ∫ u in (0 : ℝ)..T, Real.exp (-a * u) * p (t - u)

/-- Definitional equation for `PaperLib.ODE.scalarPeriodicFilter`. -/
theorem scalarPeriodicFilter_def (T a : ℝ) (p : ℝ → ℝ) :
    scalarPeriodicFilter T a p = fun t ↦
      (1 - Real.exp (-a * T))⁻¹ * ∫ u in (0 : ℝ)..T, Real.exp (-a * u) * p (t - u) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.scalarPeriodicFilter`. -/
theorem scalarPeriodicFilter_apply (T a : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    scalarPeriodicFilter T a p t =
      (1 - Real.exp (-a * T))⁻¹ * ∫ u in (0 : ℝ)..T, Real.exp (-a * u) * p (t - u) := by rfl

private lemma integral_exp_neg_mul_eq {a T : ℝ} (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..T, Real.exp (-a * u) = (1 - Real.exp (-a * T)) / a := by
  let F : ℝ → ℝ := fun u ↦ -Real.exp (-a * u) / a
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) T, HasDerivAt F (Real.exp (-a * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun r ↦ -a * r) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    refine (hlin.exp.neg.div_const a).congr_deriv ?_
    field_simp [ha]
  have hcont : Continuous (fun u ↦ Real.exp (-a * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
  dsimp [F]
  rw [mul_zero, Real.exp_zero]
  ring

/-- Action of `scalarPeriodicFilter T a` on a constant signal `t ↦ c`. -/
theorem scalarPeriodicFilter_const {T a : ℝ} (hT : 0 < T) (ha : 0 < a) (c t : ℝ) :
    scalarPeriodicFilter T a (fun _ ↦ c) t = a⁻¹ * c := by
  have hexp_ne : 1 - Real.exp (-a * T) ≠ 0 := by
    have : Real.exp (-a * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  rw [scalarPeriodicFilter_apply, intervalIntegral.integral_mul_const,
    integral_exp_neg_mul_eq ha.ne']
  calc (1 - Real.exp (-a * T))⁻¹ * ((1 - Real.exp (-a * T)) / a * c)
      = ((1 - Real.exp (-a * T))⁻¹ * (1 - Real.exp (-a * T))) * (a⁻¹ * c) := by
          rw [div_eq_mul_inv]; ring
    _ = a⁻¹ * c := by rw [inv_mul_cancel₀ hexp_ne, one_mul]

/-- `scalarPeriodicFilter T a` preserves `T`-periodicity for any `p : ℝ → ℝ`. -/
theorem periodic_scalarPeriodicFilter {T : ℝ} (a : ℝ) {p : ℝ → ℝ} (hp : Function.Periodic p T) :
    Function.Periodic (scalarPeriodicFilter T a p) T := by
  intro t
  simp only [scalarPeriodicFilter_apply]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show t + T - u = (t - u) + T by ring, hp (t - u)]

/-- Additivity of `scalarPeriodicFilter T a` on continuous signals. -/
theorem scalarPeriodicFilter_add (T a : ℝ) {p₁ p₂ : ℝ → ℝ}
    (hp₁ : Continuous p₁) (hp₂ : Continuous p₂) (t : ℝ) :
    scalarPeriodicFilter T a (fun s ↦ p₁ s + p₂ s) t =
      scalarPeriodicFilter T a p₁ t + scalarPeriodicFilter T a p₂ t := by
  have hi1 : IntervalIntegrable (fun u ↦ Real.exp (-a * u) * p₁ (t - u)) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hp₁.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun u ↦ Real.exp (-a * u) * p₂ (t - u)) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hp₂.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 T
  simp only [scalarPeriodicFilter_apply, mul_add]
  rw [intervalIntegral.integral_add hi1 hi2, mul_add]

/-- Scalar multiplication law for `scalarPeriodicFilter T a`. -/
theorem scalarPeriodicFilter_const_mul (T a c : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    scalarPeriodicFilter T a (fun s ↦ c * p s) t = c * scalarPeriodicFilter T a p t := by
  simp only [scalarPeriodicFilter_apply]
  have h : (fun u ↦ Real.exp (-a * u) * (c * p (t - u))) =
      fun u ↦ c * (Real.exp (-a * u) * p (t - u)) := funext fun _ ↦ by ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

/-- Subtractivity of `scalarPeriodicFilter T a` on continuous signals. -/
theorem scalarPeriodicFilter_sub (T a : ℝ) {p₁ p₂ : ℝ → ℝ}
    (hp₁ : Continuous p₁) (hp₂ : Continuous p₂) (t : ℝ) :
    scalarPeriodicFilter T a (fun s ↦ p₁ s - p₂ s) t =
      scalarPeriodicFilter T a p₁ t - scalarPeriodicFilter T a p₂ t := by
  have h : (fun s ↦ p₁ s - p₂ s) = fun s ↦ p₁ s + (-1 : ℝ) * p₂ s := funext fun _ ↦ by ring
  have hp₂' : Continuous (fun s ↦ (-1 : ℝ) * p₂ s) := continuous_const.mul hp₂
  rw [h, scalarPeriodicFilter_add T a hp₁ hp₂', scalarPeriodicFilter_const_mul]
  ring

/-- Lower range bound for `scalarPeriodicFilter T a p`. -/
theorem le_scalarPeriodicFilter_of_forall_le {T a m : ℝ} (hT : 0 < T) (ha : 0 < a)
    {p : ℝ → ℝ} (hp : Continuous p) (hm : ∀ s, m ≤ p s) (t : ℝ) :
    m / a ≤ scalarPeriodicFilter T a p t := by
  have hexp_pos : 0 < 1 - Real.exp (-a * T) := by
    have : Real.exp (-a * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  rw [div_eq_inv_mul, ← scalarPeriodicFilter_const hT ha m t, scalarPeriodicFilter_apply,
    scalarPeriodicFilter_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hexp_pos.le)
  exact intervalIntegral.integral_mono_on hT.le
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 T)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hp.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 T)
    fun u _ ↦ mul_le_mul_of_nonneg_left (hm (t - u)) (Real.exp_pos _).le

/-- Upper range bound for `scalarPeriodicFilter T a p`. -/
theorem scalarPeriodicFilter_le_of_forall_le {T a M : ℝ} (hT : 0 < T) (ha : 0 < a)
    {p : ℝ → ℝ} (hp : Continuous p) (hM : ∀ s, p s ≤ M) (t : ℝ) :
    scalarPeriodicFilter T a p t ≤ M / a := by
  have hexp_pos : 0 < 1 - Real.exp (-a * T) := by
    have : Real.exp (-a * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  rw [div_eq_inv_mul, ← scalarPeriodicFilter_const hT ha M t, scalarPeriodicFilter_apply,
    scalarPeriodicFilter_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hexp_pos.le)
  exact intervalIntegral.integral_mono_on hT.le
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hp.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 T)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 T)
    fun u _ ↦ mul_le_mul_of_nonneg_left (hM (t - u)) (Real.exp_pos _).le

/-- Uniform norm bound `|scalarPeriodicFilter T a p t| ≤ M / a` when `|p s| ≤ M` everywhere. -/
theorem abs_scalarPeriodicFilter_le_of_forall_abs_le {T a M : ℝ} (hT : 0 < T) (ha : 0 < a)
    {p : ℝ → ℝ} (hp : Continuous p) (hM : ∀ s, |p s| ≤ M) (t : ℝ) :
    |scalarPeriodicFilter T a p t| ≤ M / a := by
  rw [abs_le]
  refine ⟨?_, scalarPeriodicFilter_le_of_forall_le hT ha hp (fun s ↦ (abs_le.mp (hM s)).2) t⟩
  simpa only [neg_div] using
    le_scalarPeriodicFilter_of_forall_le hT ha hp (fun s ↦ (abs_le.mp (hM s)).1) t

/-- Nonnegativity of `scalarPeriodicFilter T a p` when `0 < T`, `0 < a`, and `0 ≤ p`. -/
theorem scalarPeriodicFilter_nonneg {T a : ℝ} (hT : 0 < T) (ha : 0 < a) {p : ℝ → ℝ}
    (hp : Continuous p) (hnn : ∀ s, 0 ≤ p s) (t : ℝ) :
    0 ≤ scalarPeriodicFilter T a p t := by
  simpa using le_scalarPeriodicFilter_of_forall_le hT ha hp hnn t

/-- **The periodic filter solves the forced ODE**: for `0 < T`, `0 < a`, and continuous
`T`-periodic `p : ℝ → ℝ` (requiring no differentiability of `p`), `scalarPeriodicFilter T a p`
satisfies `z'(t) = -a * z(t) + p(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_scalarPeriodicFilter {T a : ℝ} (hT : 0 < T) (ha : 0 < a) {p : ℝ → ℝ}
    (hp_cont : Continuous p) (hp_per : Function.Periodic p T) (t : ℝ) :
    HasDerivAt (scalarPeriodicFilter T a p)
      (-a * scalarPeriodicFilter T a p t + p t) t := by
  have hexp_ne : 1 - Real.exp (-a * T) ≠ 0 := by
    have : Real.exp (-a * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  let g : ℝ → ℝ := fun s ↦ Real.exp (a * s) * p s
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hp_cont
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  have hconv_eq : ∀ x : ℝ, (∫ u in (0 : ℝ)..T, Real.exp (-a * u) * p (x - u)) =
      Real.exp (-a * x) * (F x - F (x - T)) := by
    intro x
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun s ↦ Real.exp (-a * (x - s)) * p s) x (a := (0 : ℝ)) (b := T)
    simp only [sub_zero, sub_sub_cancel] at hsub
    rw [hsub]
    have hpull : (∫ s in (x - T)..x, Real.exp (-a * (x - s)) * p s) =
        Real.exp (-a * x) * ∫ s in (x - T)..x, g s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [g]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hsplit : F (x - T) + ∫ s in (x - T)..x, g s = F x :=
      intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (x - T))
        (hg.intervalIntegrable (x - T) x)
    rw [hpull, show ∫ s in (x - T)..x, g s = F x - F (x - T) by linarith]
  have hfun : scalarPeriodicFilter T a p = fun x ↦
      (1 - Real.exp (-a * T))⁻¹ * (Real.exp (-a * x) * (F x - F (x - T))) :=
    funext fun x ↦ by rw [scalarPeriodicFilter_apply, hconv_eq x]
  have hF_d1 : HasDerivAt F (g t) t := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF_d2 : HasDerivAt (fun x ↦ F (x - T)) (g (t - T)) t := by
    have hsub_d : HasDerivAt (fun x ↦ x - T) 1 t :=
      ((hasDerivAt_id t).fun_sub (hasDerivAt_const t T)).congr_deriv (by ring)
    have hd0 : HasDerivAt F (g (t - T)) (t - T) :=
      (hg.integral_hasStrictDerivAt 0 (t - T)).hasDerivAt
    exact (hd0.comp t hsub_d).congr_deriv (mul_one _)
  have hexp_d : HasDerivAt (fun x ↦ Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
  have hpt_per : p (t - T) = p t := by
    have h := (hp_per (t - T)).symm
    rwa [sub_add_cancel] at h
  have hsub_d : HasDerivAt (fun x ↦ F x - F (x - T)) (g t - g (t - T)) t := hF_d1.sub hF_d2
  have hmul_d : HasDerivAt (fun x ↦ Real.exp (-a * x) * (F x - F (x - T)))
      (-a * Real.exp (-a * t) * (F t - F (t - T)) + Real.exp (-a * t) * (g t - g (t - T))) t :=
    hexp_d.mul hsub_d
  have hprod_d := hmul_d.const_mul (1 - Real.exp (-a * T))⁻¹
  rw [hfun]
  refine hprod_d.congr_deriv ?_
  dsimp [g]
  rw [hpt_per]
  have h1 : Real.exp (-a * t) * (Real.exp (a * t) * p t - Real.exp (a * (t - T)) * p t) =
      (1 - Real.exp (-a * T)) * p t := by
    have ha1 : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have ha2 : Real.exp (-a * t) * Real.exp (a * (t - T)) = Real.exp (-a * T) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-a * t) * (Real.exp (a * t) * p t - Real.exp (a * (t - T)) * p t)
        = (Real.exp (-a * t) * Real.exp (a * t) -
            Real.exp (-a * t) * Real.exp (a * (t - T))) * p t := by ring
      _ = (1 - Real.exp (-a * T)) * p t := by rw [ha1, ha2]
  rw [h1, mul_add, inv_mul_cancel_left₀ hexp_ne]
  ring

/-- Continuity of `scalarPeriodicFilter T a p` for `0 < T`, `0 < a`, and continuous
`T`-periodic `p`. -/
theorem continuous_scalarPeriodicFilter {T a : ℝ} (hT : 0 < T) (ha : 0 < a) {p : ℝ → ℝ}
    (hp_cont : Continuous p) (hp_per : Function.Periodic p T) :
    Continuous (scalarPeriodicFilter T a p) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_scalarPeriodicFilter hT ha hp_cont hp_per t).continuousAt

/-- **Uniqueness of the `T`-periodic response**: if `z` is `T`-periodic (`0 < T`, `0 < a`) and
solves `z'(t) = -a * z(t) + p(t)` everywhere on `ℝ` for continuous `T`-periodic `p`, then
`z = scalarPeriodicFilter T a p`. -/
theorem eq_scalarPeriodicFilter_of_periodic_hasDerivAt {T a : ℝ} (hT : 0 < T) (ha : 0 < a)
    {p z : ℝ → ℝ} (hp_cont : Continuous p) (hp_per : Function.Periodic p T)
    (hz_per : Function.Periodic z T) (hz_deriv : ∀ t, HasDerivAt z (-a * z t + p t) t) :
    z = scalarPeriodicFilter T a p := by
  set γ := scalarPeriodicFilter T a p
  have hγ_per : Function.Periodic γ T := periodic_scalarPeriodicFilter a hp_per
  have hγ_deriv : ∀ t, HasDerivAt γ (-a * γ t + p t) t :=
    hasDerivAt_scalarPeriodicFilter hT ha hp_cont hp_per
  have hdiff_all : ∀ t : ℝ, z t - γ t = Real.exp (-a * (t - 0)) * (z 0 - γ 0) := fun t ↦
    sub_eq_exp_mul_of_hasDerivWithinAt ordConnected_univ
      (fun s _ ↦ (hz_deriv s).hasDerivWithinAt)
      (fun s _ ↦ (hγ_deriv s).hasDerivWithinAt) (mem_univ 0) (mem_univ t)
  have hT_eq := hdiff_all T
  have hzT : z T = z 0 := by simpa only [zero_add] using hz_per 0
  have hγT : γ T = γ 0 := by simpa only [zero_add] using hγ_per 0
  rw [hzT, hγT, sub_zero] at hT_eq
  have hexp_lt : Real.exp (-a * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h0 : z 0 - γ 0 = 0 := by nlinarith
  funext t
  have ht := hdiff_all t
  rw [h0, mul_zero, sub_eq_zero] at ht
  exact ht

/-- **Periodic time average of the periodic filter**: for `0 < T`, `0 < a`, and continuous
`T`-periodic `p`,
`ODE.periodicAverage T (scalarPeriodicFilter T a p) = a⁻¹ * ODE.periodicAverage T p`. -/
theorem periodicAverage_scalarPeriodicFilter {T a : ℝ} (hT : 0 < T) (ha : 0 < a) {p : ℝ → ℝ}
    (hp_cont : Continuous p) (hp_per : Function.Periodic p T) :
    periodicAverage T (scalarPeriodicFilter T a p) = a⁻¹ * periodicAverage T p := by
  set γ := scalarPeriodicFilter T a p
  have hγ_per : Function.Periodic γ T := periodic_scalarPeriodicFilter a hp_per
  have hγ_cont : Continuous γ := continuous_scalarPeriodicFilter hT ha hp_cont hp_per
  have hγ_deriv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt γ (-a * γ t + p t) t :=
    fun t _ ↦ hasDerivAt_scalarPeriodicFilter hT ha hp_cont hp_per t
  have hlin_int : IntervalIntegrable (fun t ↦ -a * γ t) volume 0 T :=
    (continuous_const.mul hγ_cont).intervalIntegrable 0 T
  have hp_int : IntervalIntegrable p volume 0 T := hp_cont.intervalIntegrable 0 T
  have havg_zero := periodicAverage_deriv_eq_zero hγ_per hγ_deriv (hlin_int.add hp_int)
  rw [periodicAverage_add (f := fun t ↦ -a * γ t) (g := p) hlin_int hp_int,
    periodicAverage_const_mul] at havg_zero
  have hmul : a * periodicAverage T γ = periodicAverage T p := by linarith
  calc periodicAverage T γ = a⁻¹ * (a * periodicAverage T γ) := by field_simp [ha.ne']
    _ = a⁻¹ * periodicAverage T p := by rw [hmul]

/-- **Harmonic response of `scalarPeriodicFilter`**: if `0 < T`, `0 < a`, and `sin (ω * ·)`,
`cos (ω * ·)` are `T`-periodic, then the periodic filter maps
`t ↦ c₁ * sin (ω * t) + c₂ * cos (ω * t)` to
`t ↦ ((a * c₁ + ω * c₂) * sin (ω * t) + (a * c₂ - ω * c₁) * cos (ω * t)) / (a ^ 2 + ω ^ 2)`. -/
theorem scalarPeriodicFilter_sin_cos {T a ω c₁ c₂ : ℝ} (hT : 0 < T) (ha : 0 < a)
    (hsin : Function.Periodic (fun t ↦ Real.sin (ω * t)) T)
    (hcos : Function.Periodic (fun t ↦ Real.cos (ω * t)) T) (t : ℝ) :
    scalarPeriodicFilter T a (fun s ↦ c₁ * Real.sin (ω * s) + c₂ * Real.cos (ω * s)) t =
      ((a * c₁ + ω * c₂) * Real.sin (ω * t) + (a * c₂ - ω * c₁) * Real.cos (ω * t)) /
        (a ^ 2 + ω ^ 2) := by
  let p : ℝ → ℝ := fun s ↦ c₁ * Real.sin (ω * s) + c₂ * Real.cos (ω * s)
  let z : ℝ → ℝ := fun s ↦
    ((a * c₁ + ω * c₂) * Real.sin (ω * s) + (a * c₂ - ω * c₁) * Real.cos (ω * s)) /
      (a ^ 2 + ω ^ 2)
  have hdenom : a ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hp_cont : Continuous p := by fun_prop
  have hp_per : Function.Periodic p T := fun s ↦ by
    simp only [p, hsin s, hcos s]
  have hz_per : Function.Periodic z T := fun s ↦ by
    simp only [z, hsin s, hcos s]
  have hz_deriv : ∀ s, HasDerivAt z (-a * z s + p s) s := by
    intro s
    have hds : HasDerivAt (fun r ↦ Real.sin (ω * r)) (ω * Real.cos (ω * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul ω).sin
    have hdc : HasDerivAt (fun r ↦ Real.cos (ω * r)) (-ω * Real.sin (ω * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul ω).cos
    refine (((hds.const_mul (a * c₁ + ω * c₂)).add
      (hdc.const_mul (a * c₂ - ω * c₁))).div_const (a ^ 2 + ω ^ 2)).congr_deriv ?_
    dsimp [z, p]
    field_simp [hdenom]
    ring
  exact (congrFun (eq_scalarPeriodicFilter_of_periodic_hasDerivAt hT ha hp_cont hp_per hz_per
    hz_deriv) t).symm

/-! ### 3. Parametric continuity, differentiation under the filter, and sharpness -/

/-- **Joint parameter-time continuity**: if `(ε, t) ↦ p ε t` is continuous on `U ×ˢ univ`, then
`(ε, t) ↦ scalarPeriodicFilter T a (p ε) t` is continuous on `U ×ˢ univ`. -/
theorem continuousOn_scalarPeriodicFilter_param (T a : ℝ) {U : Set ℝ} {p : ℝ → ℝ → ℝ}
    (hp : ContinuousOn p.uncurry (U ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ scalarPeriodicFilter T a (p q.1) q.2) (U ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let G : ↥(U ×ˢ (univ : Set ℝ)) → ℝ → ℝ := fun q u ↦ Real.exp (-a * u) * p q.val.1 (q.val.2 - u)
  have hG : Continuous G.uncurry := by
    have hmap : Continuous (fun r : ↥(U ×ˢ (univ : Set ℝ)) × ℝ ↦
        (⟨(r.1.val.1, r.1.val.2 -
            r.2), ⟨r.1.property.1, mem_univ _⟩⟩ : ↥(U ×ˢ (univ : Set ℝ)))) := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
        ((continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)).sub continuous_snd)
    have hp_restr : Continuous ((U ×ˢ (univ : Set ℝ)).domRestrict p.uncurry) :=
      continuousOn_iff_continuous_domRestrict.mp hp
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      (hp_restr.comp hmap))
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hG 0 T
  exact continuous_const.mul hint

/-- **Parametric differentiation under `scalarPeriodicFilter`** (requiring no differentiability
in time `t`): if `U ⊆ ℝ` is open, `p` and `p'` are jointly continuous on `U ×ˢ univ`, and
`ε ↦ p ε t` has derivative `p' ε t` for every `ε ∈ U` and `t : ℝ`, then
`ε ↦ scalarPeriodicFilter T a (p ε) t` has derivative `scalarPeriodicFilter T a (p' ε₀) t` at
every `ε₀ ∈ U` and `t : ℝ`. -/
theorem hasDerivAt_scalarPeriodicFilter_param (T a : ℝ) {U : Set ℝ} (hU : IsOpen U)
    {p p' : ℝ → ℝ → ℝ} (hp : ContinuousOn p.uncurry (U ×ˢ univ))
    (hp' : ContinuousOn p'.uncurry (U ×ˢ univ))
    (hderiv : ∀ ε ∈ U, ∀ t : ℝ, HasDerivAt (fun ξ ↦ p ξ t) (p' ε t) ε)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ U) (t : ℝ) :
    HasDerivAt (fun ε ↦ scalarPeriodicFilter T a (p ε) t)
      (scalarPeriodicFilter T a (p' ε₀) t) ε₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU ε₀ hε₀
  set δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  set B : Set ℝ := Metric.closedBall ε₀ δ
  have hB_nhds : B ∈ 𝓝 ε₀ := Metric.closedBall_mem_nhds ε₀ hδ
  have hB_sub : B ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let F : ℝ → ℝ → ℝ := fun ε u ↦ Real.exp (-a * u) * p ε (t - u)
  let F' : ℝ → ℝ → ℝ := fun ε u ↦ Real.exp (-a * u) * p' ε (t - u)
  have hF'_cont : ContinuousOn F'.uncurry (B ×ˢ uIcc 0 T) := by
    have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, t - q.2)) (B ×ˢ uIcc 0 T) :=
      (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
    have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.1, t - q.2)) (B ×ˢ uIcc 0 T) (U ×ˢ univ) :=
      fun q hq ↦ ⟨hB_sub hq.1, mem_univ _⟩
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
      (hp'.comp hmap hmaps)
  have hK : IsCompact (B ×ˢ uIcc 0 T) := (isCompact_closedBall ε₀ δ).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont
  have hF_meas : ∀ᶠ ε in 𝓝 ε₀, AEStronglyMeasurable (F ε) (volume.restrict (Ι 0 T)) := by
    filter_upwards [hU.mem_nhds hε₀] with ε hε
    have hc : Continuous (F ε) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hp.comp_continuous (continuous_const.prodMk (continuous_const.sub continuous_id))
          fun u ↦ ⟨hε, mem_univ _⟩)
    exact hc.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F ε₀) volume 0 T := by
    have hc : Continuous (F ε₀) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hp.comp_continuous (continuous_const.prodMk (continuous_const.sub continuous_id))
          fun u ↦ ⟨hε₀, mem_univ _⟩)
    exact hc.intervalIntegrable 0 T
  have hF'0_meas : AEStronglyMeasurable (F' ε₀) (volume.restrict (Ι 0 T)) := by
    have hc : Continuous (F' ε₀) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hp'.comp_continuous (continuous_const.prodMk (continuous_const.sub continuous_id))
          fun u ↦ ⟨hε₀, mem_univ _⟩)
    exact hc.aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂volume, u ∈ Ι 0 T → ∀ ε ∈ B, ‖F' ε u‖ ≤ C :=
    Eventually.of_forall fun u hu ε hε ↦ hC (ε, u) ⟨hε, uIoc_subset_uIcc hu⟩
  have h_diff : ∀ᵐ u ∂volume, u ∈ Ι 0 T → ∀ ε ∈ B, HasDerivAt (fun ξ ↦ F ξ u) (F' ε u) ε :=
    Eventually.of_forall fun u _ ε hε ↦ (hderiv ε (hB_sub hε) (t - u)).const_mul (Real.exp (-a * u))
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hB_nhds hF_meas
    hF_int hF'0_meas h_bound intervalIntegrable_const h_diff).2
  simpa only [scalarPeriodicFilter_apply] using hd.const_mul (1 - Real.exp (-a * T))⁻¹

/-- **Sharpness of `0 < a`**: when `a = 0` and `p ≡ 1`, no `2 * π`-periodic differentiable function
solves `z'(t) = -0 * z(t) + 1` on `ℝ`. -/
theorem not_exists_periodic_hasDerivAt_zero_rate_const_one :
    ¬ ∃ z : ℝ → ℝ, Function.Periodic z (2 * Real.pi) ∧
      ∀ t : ℝ, HasDerivAt z (-0 * z t + 1) t := by
  rintro ⟨z, hz_per, hz_d⟩
  have havg := periodicAverage_deriv_eq_zero hz_per
    (fun t _ ↦ (hz_d t).congr_deriv (by ring) : ∀ t ∈ uIcc 0 (2 * Real.pi), HasDerivAt z 1 t)
    intervalIntegrable_const
  rw [periodicAverage_const Real.two_pi_pos.ne'] at havg
  exact one_ne_zero havg

end PaperLib.ODE
