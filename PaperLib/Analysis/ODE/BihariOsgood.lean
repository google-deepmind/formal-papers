/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Variable-Rate Bellman–Grönwall, Bihari–LaSalle, and Osgood Uniqueness

This module establishes three foundational nonlinear and variable-rate comparison principles for
ordinary differential equations and integral inequalities on canonical `Mathlib` and `TauCeti`
carriers:

1. **Variable-rate Bellman–Grönwall integral inequalities**: exact variation-of-constants upper
   bounds for `u(t) ≤ α(t) + ∫ s in a..t, β(s) u(s)` under continuous nonnegative variable rate
   `β`, multiplicative exponential bounds for nondecreasing forcing `α` and constant forcing `c`
   (extending `TauCeti.le_mul_exp_of_le_add_mul_integral` to time-varying rates `β(t)`), and
   normed-space trajectory distance estimates under time-varying spatial Lipschitz rates `β(t)`.
2. **Bihari–LaSalle nonlinear integral inequality**: the primitive
   `ODE.bihariPrimitive ω r₀ r = ∫ σ in r₀..r, (ω σ)⁻¹`, its calculus and strict monotonicity on
   `(0, ∞)`, and the nonlinear integral bound transforming `u(t) ≤ c + ∫ s in a..t, β(s) ω(u(s))`
   into `bihariPrimitive ω r₀ u(t) ≤ bihariPrimitive ω r₀ c + ∫ s in a..t, β(s)`.
3. **Osgood's modulus-of-continuity uniqueness criterion and sharpness**: the predicate
   `ODE.IsOsgoodModulus`, scaling and domination permanence laws, the Osgood zero-integral lemma,
   Osgood uniqueness for normed-space ordinary differential equations on `Icc a b`, `Ico a b`,
   `Ici a`, `Ioo a b`, and `ℝ`, the positive linear Lipschitz witness `r ↦ L * max r 0`, and the
   negative Hölder-`1/2` witness `r ↦ 2 * Real.sqrt (max r 0)` with Peano's branching solutions.

## Main declarations

* `ODE.le_add_integral_exp_of_le_add_integral_mul`: exact variation-of-constants variable-rate
  Bellman–Grönwall integral inequality.
* `ODE.le_mul_exp_integral_of_le_add_integral_mul`: multiplicative variable-rate Bellman–Grönwall
  bound for nondecreasing forcing `α`.
* `ODE.le_mul_exp_integral_of_le_const_add_integral_mul`: constant-forcing specialization
  `u t ≤ c * Real.exp (∫ s in a..t, β s)`.
* `ODE.dist_le_mul_exp_integral_of_trajectories_of_mem`,
  `ODE.dist_le_mul_exp_integral_of_trajectories`: normed-space trajectory distance bounds under
  time-varying Lipschitz rate `β(t)`.
* `ODE.bihariPrimitive`: nonlinear reciprocal primitive `∫ σ in r₀..r, (ω σ)⁻¹`, together with
  `ODE.bihariPrimitive_def`, `ODE.bihariPrimitive_self`, `ODE.bihariPrimitive_add_adjacent`,
  `ODE.hasDerivAt_bihariPrimitive`, and `ODE.strictMonoOn_bihariPrimitive`.
* `ODE.bihari_lasalle_add_integral`, `ODE.bihari_lasalle`: Bihari–LaSalle nonlinear integral
  inequality on `c + ∫ s in a..t, β s * ω (u s)` and at positive values `0 < u t`.
* `ODE.IsOsgoodModulus`: Osgood modulus of continuity predicate on `ℝ → ℝ`, with
  `ODE.isOsgoodModulus_def`, `ODE.isOsgoodModulus_iff`, `ODE.IsOsgoodModulus.const_mul`, and
  `ODE.IsOsgoodModulus.of_le_on_Ioi`.
* `ODE.eq_zero_of_le_integral_mul_osgood`: Osgood zero-integral lemma.
* `ODE.solution_unique_of_osgood`, `ODE.solution_unique_of_osgood_univ`,
  `ODE.solution_unique_of_osgood_Ico`, `ODE.solution_unique_of_osgood_Ici`,
  `ODE.solution_unique_of_osgood_Ioo`, `ODE.solution_unique_of_osgood_of_hasDerivAt`: Osgood's
  ODE uniqueness theorem on compact, half-open, forward-ray, open, and global `ℝ` intervals in
  arbitrary real normed spaces.
* `ODE.isOsgoodModulus_mul_max_zero`: positive linear Lipschitz Osgood modulus witness
  `r ↦ L * max r 0` (`0 < L`).
* `ODE.not_isOsgoodModulus_two_mul_sqrt_max`, `ODE.exists_ne_solutions_two_mul_sqrt_max`:
  negative Hölder-`1/2` witness and non-unique branching ODE trajectories on `[0, 1]`.

## References

* Stephen Pankavich, *Scattering and Asymptotic Behavior of Solutions to the Vlasov-Poisson
  System in High Dimension*, arXiv:2201.09464 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### Interval primitive helpers -/

section PrimitiveHelpers

private lemma hasDerivWithinAt_primitive_Ici {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g t) (Ici t) t := by
  have hint : IntegrableOn g (Icc a b) := hg.integrableOn_Icc
  have hmem : Icc a b ∈ 𝓝[>] t := Icc_mem_nhdsGT_of_mem ht
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2.le
  refine intervalIntegral.integral_hasDerivWithinAt_right (hint.mono_set hsub).intervalIntegrable
    ?_ ((hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem)
  exact (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
    (nhdsWithin_le_of_mem hmem)

end PrimitiveHelpers

/-! ### Variable-rate Bellman–Grönwall integral inequalities -/

section BellmanGronwall

/-- **Exact variation-of-constants Bellman–Grönwall integral inequality.**
If `u`, `α`, and `β` are continuous on `[a, b]`, `β ≥ 0` on `[a, b]`, and
`u t ≤ α t + ∫ s in a..t, β s * u s` for all `t ∈ [a, b]`, then for all `t ∈ [a, b]`,
`u t ≤ α t + ∫ s in a..t, α s * β s * Real.exp (∫ τ in s..t, β τ)`. -/
theorem le_add_integral_exp_of_le_add_integral_mul {u α β : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hα : ContinuousOn α (Icc a b))
    (hβ : ContinuousOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hle : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, β s * u s) :
    ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, α s * β s * Real.exp (∫ τ in s..t, β τ) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let B : ℝ → ℝ := fun r ↦ ∫ s in a..r, β s
  let I : ℝ → ℝ := fun r ↦ ∫ s in a..r, β s * u s
  have hB_cont : ContinuousOn B (Icc a b) :=
    uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hβ.integrableOn_Icc)
  have hβuc : ContinuousOn (fun s ↦ β s * u s) (Icc a b) := hβ.mul hu
  have hI_cont : ContinuousOn I (Icc a b) :=
    uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hβuc.integrableOn_Icc)
  let F : ℝ → ℝ := fun r ↦ Real.exp (-B r) * I r
  have hg_cont : ContinuousOn (fun s ↦ α s * β s * Real.exp (-B s)) (Icc a b) :=
    (hα.mul hβ).mul (Real.continuous_exp.comp_continuousOn hB_cont.neg)
  let G : ℝ → ℝ := fun r ↦ ∫ s in a..r, α s * β s * Real.exp (-B s)
  have hF_cont : ContinuousOn F (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hB_cont.neg).mul hI_cont
  have hG_cont : ContinuousOn G (Icc a b) :=
    uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hg_cont.integrableOn_Icc)
  have hF_deriv : ∀ r ∈ Ico a b,
      HasDerivWithinAt F (Real.exp (-B r) * (β r * (u r - I r))) (Ici r) r := by
    intro r hr
    have hdB : HasDerivWithinAt B (β r) (Ici r) r := hasDerivWithinAt_primitive_Ici hβ hr
    have hdI : HasDerivWithinAt I (β r * u r) (Ici r) r :=
      hasDerivWithinAt_primitive_Ici hβuc hr
    exact ((hdB.neg.exp).mul hdI).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hG_deriv : ∀ r ∈ Ico a b,
      HasDerivWithinAt G (α r * β r * Real.exp (-B r)) (Ici r) r :=
    fun r hr ↦ hasDerivWithinAt_primitive_Ici hg_cont hr
  have hFG : F t ≤ G t := by
    refine image_le_of_deriv_right_le_deriv_boundary hF_cont hF_deriv ?_ hG_cont hG_deriv ?_ ht
    · simp [F, G, I]
    · intro r hr
      have hr' : r ∈ Icc a b := Ico_subset_Icc_self hr
      have hmul : β r * (u r - I r) ≤ β r * α r :=
        mul_le_mul_of_nonneg_left (by linarith [hle r hr']) (hβ₀ r hr')
      linarith [mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-B r)).le]
  have hI_le : I t ≤ ∫ s in a..t, α s * β s * Real.exp (∫ τ in s..t, β τ) := by
    have hmul := mul_le_mul_of_nonneg_left hFG (Real.exp_pos (B t)).le
    have hlhs : Real.exp (B t) * F t = I t := by
      simp only [F, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hlhs, ← intervalIntegral.integral_const_mul] at hmul
    refine hmul.trans_eq (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le ht.1] at hs
    have hsub := intervalIntegral.integral_interval_sub_left
      ((hβ.mono (uIcc_subset_Icc (left_mem_Icc.2 hab) ht)).intervalIntegrable (μ := volume))
      ((hβ.mono
        (uIcc_subset_Icc (left_mem_Icc.2 hab) ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable
        (μ := volume))
    rw [← hsub, sub_eq_add_neg, Real.exp_add]
    ring
  linarith [hle t ht]

private lemma integral_mul_exp_integral_eq_exp_sub_one {β : ℝ → ℝ} {a b t : ℝ}
    (hβ : ContinuousOn β (Icc a b)) (ht : t ∈ Icc a b) :
    (∫ s in a..t, β s * Real.exp (∫ τ in s..t, β τ)) =
      Real.exp (∫ s in a..t, β s) - 1 := by
  rcases ht.1.eq_or_lt with rfl | hat
  · simp
  let B : ℝ → ℝ := fun r ↦ ∫ τ in a..r, β τ
  have hab : a ≤ b := ht.1.trans ht.2
  have hB_cont : ContinuousOn B (Icc a b) :=
    uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hβ.integrableOn_Icc)
  have hsub_Icc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  let P : ℝ → ℝ := fun s ↦ -Real.exp (B t - B s)
  have hP_cont : ContinuousOn P (Icc a t) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := B t)).sub (hB_cont.mono hsub_Icc))).neg
  have hP_deriv : ∀ s ∈ Ioo a t, HasDerivAt P (β s * Real.exp (B t - B s)) s := by
    intro s hs
    have hs_mem : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hs_oo : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hint : IntervalIntegrable β volume a s :=
      (hβ.mono (uIcc_subset_Icc (left_mem_Icc.2 hab) hs_mem)).intervalIntegrable
    have hβoo : ContinuousOn β (Ioo a b) := hβ.mono Ioo_subset_Icc_self
    have hdB : HasDerivAt B (β s) s :=
      intervalIntegral.integral_hasDerivAt_right hint
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hβoo s hs_oo)
        (hβoo.continuousAt (Ioo_mem_nhds hs_oo.1 hs_oo.2))
    exact (((hdB.const_sub (B t)).exp).neg).congr_deriv (by ring)
  have hint_rhs : IntervalIntegrable (fun s ↦ β s * Real.exp (B t - B s)) volume a t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hat.le]; exact (hβ.mono hsub_Icc).mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const (c := B t)).sub (hB_cont.mono hsub_Icc))))
  have hcongr : (∫ s in a..t, β s * Real.exp (∫ τ in s..t, β τ)) =
      ∫ s in a..t, β s * Real.exp (B t - B s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hat.le] at hs
      have hsub := intervalIntegral.integral_interval_sub_left
        ((hβ.mono (uIcc_subset_Icc (left_mem_Icc.2 hab) ht)).intervalIntegrable (μ := volume))
        ((hβ.mono
          (uIcc_subset_Icc (left_mem_Icc.2 hab) ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable
          (μ := volume))
      rw [hsub]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le hP_cont hP_deriv hint_rhs]
  simp only [P, B, sub_self, Real.exp_zero, intervalIntegral.integral_same, sub_zero]
  ring

/-- **Monotone-forcing variable-rate Bellman–Grönwall inequality.**
If `u`, `α`, and `β` are continuous on `[a, b]`, `α` is nondecreasing on `[a, b]`,
`β ≥ 0` on `[a, b]`, and `u t ≤ α t + ∫ s in a..t, β s * u s` for all `t ∈ [a, b]`, then
`u t ≤ α t * Real.exp (∫ s in a..t, β s)` for all `t ∈ [a, b]`. -/
theorem le_mul_exp_integral_of_le_add_integral_mul {u α β : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hα : ContinuousOn α (Icc a b))
    (hαm : MonotoneOn α (Icc a b)) (hβ : ContinuousOn β (Icc a b))
    (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hle : ∀ t ∈ Icc a b, u t ≤ α t + ∫ s in a..t, β s * u s) :
    ∀ t ∈ Icc a b, u t ≤ α t * Real.exp (∫ s in a..t, β s) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hvoc := le_add_integral_exp_of_le_add_integral_mul hu hα hβ hβ₀ hle t ht
  let B : ℝ → ℝ := fun r ↦ ∫ τ in a..r, β τ
  have hB_cont : ContinuousOn B (Icc a b) :=
    uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hβ.integrableOn_Icc)
  have hsub_Icc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hdiff_cont : ContinuousOn (fun s ↦ B t - B s) (Icc a t) :=
    (continuousOn_const (c := B t)).sub (hB_cont.mono hsub_Icc)
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (∫ τ in s..t, β τ)) (Icc a t) :=
    (Real.continuous_exp.comp_continuousOn hdiff_cont).congr fun s hs ↦ by
      have hsub := intervalIntegral.integral_interval_sub_left
        ((hβ.mono (uIcc_subset_Icc (left_mem_Icc.2 hab) ht)).intervalIntegrable (μ := volume))
        ((hβ.mono
          (uIcc_subset_Icc (left_mem_Icc.2 hab) ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable
          (μ := volume))
      exact congrArg Real.exp hsub.symm
  have hint_lhs :
      IntervalIntegrable (fun s ↦ α s * β s * Real.exp (∫ τ in s..t, β τ)) volume a t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht.1]; exact ((hα.mono hsub_Icc).mul (hβ.mono hsub_Icc)).mul hexp_cont)
  have hint_rhs :
      IntervalIntegrable (fun s ↦ α t * (β s * Real.exp (∫ τ in s..t, β τ))) volume a t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht.1]
      exact (continuousOn_const (c := α t)).mul ((hβ.mono hsub_Icc).mul hexp_cont))
  have hmono_int :
      (∫ s in a..t, α s * β s * Real.exp (∫ τ in s..t, β τ)) ≤
        ∫ s in a..t, α t * (β s * Real.exp (∫ τ in s..t, β τ)) := by
    refine intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun s hs ↦ ?_
    have hs_mem : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    have hαle : α s ≤ α t := hαm hs_mem ht hs.2
    have hnonneg : 0 ≤ β s * Real.exp (∫ τ in s..t, β τ) :=
      mul_nonneg (hβ₀ s hs_mem) (Real.exp_pos _).le
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hαle hnonneg
  rw [intervalIntegral.integral_const_mul,
    integral_mul_exp_integral_eq_exp_sub_one hβ ht] at hmono_int
  linarith

/-- **Constant-forcing variable-rate Bellman–Grönwall inequality.**
If `u` and `β` are continuous on `[a, b]`, `β ≥ 0` on `[a, b]`, and
`u t ≤ c + ∫ s in a..t, β s * u s` for all `t ∈ [a, b]`, then
`u t ≤ c * Real.exp (∫ s in a..t, β s)` for all `t ∈ [a, b]`. This extends
`TauCeti.le_mul_exp_of_le_add_mul_integral` from constant rates `K ≥ 0` to continuous
time-varying rates `β(t) ≥ 0`. -/
theorem le_mul_exp_integral_of_le_const_add_integral_mul {u β : ℝ → ℝ} {a b c : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hβ : ContinuousOn β (Icc a b))
    (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hle : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, β s * u s) :
    ∀ t ∈ Icc a b, u t ≤ c * Real.exp (∫ s in a..t, β s) :=
  le_mul_exp_integral_of_le_add_integral_mul (α := fun _ ↦ c) hu continuousOn_const
    monotoneOn_const hβ hβ₀ hle

private lemma norm_sub_le_add_integral_of_hasDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {w w' : ℝ → E} {g : ℝ → ℝ} {a b δ : ℝ}
    (hw : ContinuousOn w (Icc a b))
    (hw' : ∀ t ∈ Ico a b, HasDerivWithinAt w (w' t) (Ici t) t)
    (hg : ContinuousOn g (Icc a b))
    (hbound : ∀ t ∈ Ico a b, ‖w' t‖ ≤ g t)
    (ha : ‖w a‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖w t‖ ≤ δ + ∫ s in a..t, g s := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let B : ℝ → ℝ := fun r ↦ δ + ∫ s in a..r, g s
  have hB_cont : ContinuousOn B (Icc a b) :=
    (continuousOn_const (c := δ)).add
      (uIcc_of_le hab ▸
        intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hg.integrableOn_Icc))
  have hB_deriv : ∀ r ∈ Ico a b, HasDerivWithinAt B (g r) (Ici r) r :=
    fun r hr ↦ (hasDerivWithinAt_primitive_Ici hg hr).const_add δ
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' hw hw' ?_ hB_cont hB_deriv hbound ht
  simpa only [B, intervalIntegral.integral_same, add_zero] using ha

/-- **Normed-space trajectory distance bound under time-varying Lipschitz rate (set-restricted).**
If `x` and `y` are continuous trajectories on `[a, b]` staying in `s t` on `[a, b)` with right
derivatives `v t (x t)` and `v t (y t)`, where `v t` has nonnegative continuous Lipschitz rate
`β t` on `s t`, and `dist (x a) (y a) ≤ δ`, then
`dist (x t) (y t) ≤ δ * Real.exp (∫ s in a..t, β s)` for all `t ∈ [a, b]`. -/
theorem dist_le_mul_exp_integral_of_trajectories_of_mem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {s : ℝ → Set E}
    {x y : ℝ → E} {β : ℝ → ℝ} {a b δ : ℝ}
    (hβ : ContinuousOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hv : ∀ t ∈ Ico a b, ∀ p ∈ s t, ∀ q ∈ s t, ‖v t p - v t q‖ ≤ β t * ‖p - q‖)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxs : ∀ t ∈ Ico a b, x t ∈ s t) (hy : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (v t (y t)) (Ici t) t)
    (hys : ∀ t ∈ Ico a b, y t ∈ s t)
    (ha : dist (x a) (y a) ≤ δ) :
    ∀ t ∈ Icc a b, dist (x t) (y t) ≤ δ * Real.exp (∫ τ in a..t, β τ) := by
  simp only [dist_eq_norm] at ha ⊢
  have hw_cont : ContinuousOn (fun t ↦ x t - y t) (Icc a b) := hx.sub hy
  have hu_cont : ContinuousOn (fun t ↦ ‖x t - y t‖) (Icc a b) := hw_cont.norm
  have hint_ineq : ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ δ + ∫ τ in a..t, β τ * ‖x τ - y τ‖ :=
    norm_sub_le_add_integral_of_hasDerivWithinAt hw_cont
      (fun t ht ↦ (hx' t ht).sub (hy' t ht)) (hβ.mul hu_cont)
      (fun t ht ↦ hv t ht (x t) (hxs t ht) (y t) (hys t ht)) ha
  exact le_mul_exp_integral_of_le_const_add_integral_mul hu_cont hβ hβ₀ hint_ineq

/-- **Normed-space trajectory distance inequality under global time-varying Lipschitz rate.**
Global-space specialization of `ODE.dist_le_mul_exp_integral_of_trajectories_of_mem` when
`‖v t p - v t q‖ ≤ β t * ‖p - q‖` holds for all `p, q : E` and `t ∈ [a, b)`. -/
theorem dist_le_mul_exp_integral_of_trajectories {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {x y : ℝ → E}
    {β : ℝ → ℝ} {a b δ : ℝ}
    (hβ : ContinuousOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hv : ∀ t ∈ Ico a b, ∀ p q : E, ‖v t p - v t q‖ ≤ β t * ‖p - q‖)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (v t (y t)) (Ici t) t)
    (ha : dist (x a) (y a) ≤ δ) :
    ∀ t ∈ Icc a b, dist (x t) (y t) ≤ δ * Real.exp (∫ τ in a..t, β τ) :=
  dist_le_mul_exp_integral_of_trajectories_of_mem (s := fun _ ↦ univ) hβ hβ₀
    (fun t ht p _ q _ ↦ hv t ht p q) hx hx' (fun _ _ ↦ mem_univ _) hy hy'
    (fun _ _ ↦ mem_univ _) ha

end BellmanGronwall

/-! ### Bihari–LaSalle nonlinear integral inequality -/

section BihariLaSalle

/-- The **Bihari reciprocal primitive** `Ω(r) = ∫ σ in r₀..r, (ω σ)⁻¹` associated with a modulus
function `ω : ℝ → ℝ` and a positive reference point `r₀`. -/
noncomputable def bihariPrimitive (ω : ℝ → ℝ) (r₀ r : ℝ) : ℝ :=
  ∫ σ in r₀..r, (ω σ)⁻¹

/-- Explicit defining formula for `ODE.bihariPrimitive`. -/
theorem bihariPrimitive_def (ω : ℝ → ℝ) (r₀ r : ℝ) :
    bihariPrimitive ω r₀ r = ∫ σ in r₀..r, (ω σ)⁻¹ := rfl

/-- Evaluation of `ODE.bihariPrimitive` at its reference point `r₀`. -/
@[simp, grind =]
theorem bihariPrimitive_self (ω : ℝ → ℝ) (r₀ : ℝ) : bihariPrimitive ω r₀ r₀ = 0 :=
  intervalIntegral.integral_same

private lemma intervalIntegrable_inv_of_continuousOn_Ioi {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Ioi 0)) (hpos : ∀ σ > 0, 0 < ω σ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    IntervalIntegrable (fun σ ↦ (ω σ)⁻¹) volume r₁ r₂ := by
  have hsub : uIcc r₁ r₂ ⊆ Ioi 0 := fun σ hσ ↦ (lt_min hr₁ hr₂).trans_le hσ.1
  exact ((hω.mono hsub).inv₀ fun σ hσ ↦ (hpos σ (hsub hσ)).ne').intervalIntegrable

/-- Additivity of `ODE.bihariPrimitive` across adjacent positive endpoints `r₀, r₁, r₂ > 0`. -/
theorem bihariPrimitive_add_adjacent {ω : ℝ → ℝ} {r₀ r₁ r₂ : ℝ}
    (hω : ContinuousOn ω (Ioi 0)) (hpos : ∀ σ > 0, 0 < ω σ)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    bihariPrimitive ω r₀ r₁ + bihariPrimitive ω r₁ r₂ = bihariPrimitive ω r₀ r₂ :=
  intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_of_continuousOn_Ioi hω hpos hr₀ hr₁)
    (intervalIntegrable_inv_of_continuousOn_Ioi hω hpos hr₁ hr₂)

/-- Antiderivative law for `ODE.bihariPrimitive`: at every `r > 0`, `bihariPrimitive ω r₀` has
derivative `(ω r)⁻¹` when `r₀ > 0` and `ω` is continuous and strictly positive on `(0, ∞)`. -/
theorem hasDerivAt_bihariPrimitive {ω : ℝ → ℝ} {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hω : ContinuousOn ω (Ioi 0))
    (hpos : ∀ σ > 0, 0 < ω σ) :
    HasDerivAt (bihariPrimitive ω r₀) (ω r)⁻¹ r := by
  have hinv : ContinuousOn (fun σ ↦ (ω σ)⁻¹) (Ioi 0) :=
    hω.inv₀ fun σ hσ ↦ (hpos σ hσ).ne'
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_inv_of_continuousOn_Ioi hω hpos hr₀ hr)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hinv r hr)
    (hinv.continuousAt (Ioi_mem_nhds hr))

/-- Strict monotonicity of `ODE.bihariPrimitive ω r₀` on `(0, ∞)` when `r₀ > 0` and `ω` is
continuous and strictly positive on `(0, ∞)`. -/
theorem strictMonoOn_bihariPrimitive {ω : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hω : ContinuousOn ω (Ioi 0)) (hpos : ∀ σ > 0, 0 < ω σ) :
    StrictMonoOn (bihariPrimitive ω r₀) (Ioi 0) := by
  intro x hx y hy hxy
  have hdiff : bihariPrimitive ω r₀ y - bihariPrimitive ω r₀ x = ∫ σ in x..y, (ω σ)⁻¹ := by
    linarith [bihariPrimitive_add_adjacent hω hpos hr₀ hx hy, bihariPrimitive_def ω x y]
  have hpos_int : 0 < ∫ σ in x..y, (ω σ)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_inv_of_continuousOn_Ioi hω hpos hx hy)
      (fun σ hσ ↦ inv_pos.mpr (hpos σ (hx.trans hσ.1))) hxy
  linarith

/-- **Bihari–LaSalle nonlinear integral inequality (envelope form).**
Let `u, β : ℝ → ℝ` be continuous and nonnegative on `[a, b]`, let `c > 0` and `r₀ > 0`, and let
`ω : ℝ → ℝ` be continuous and nondecreasing on `[0, ∞)` with `ω r > 0` for all `r > 0`. If
`u t ≤ c + ∫ s in a..t, β s * ω (u s)` for all `t ∈ [a, b]`, then for every `t ∈ [a, b]`:
1. `c ≤ c + ∫ s in a..t, β s * ω (u s)` (in particular it is strictly positive), and
2. `bihariPrimitive ω r₀ (c + ∫ s in a..t, β s * ω (u s))` is bounded above by
   `bihariPrimitive ω r₀ c + ∫ s in a..t, β s`. -/
theorem bihari_lasalle_add_integral {u β ω : ℝ → ℝ} {a b c r₀ : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu₀ : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hβ : ContinuousOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hc : 0 < c) (hr₀ : 0 < r₀)
    (hωc : ContinuousOn ω (Ici 0)) (hωm : MonotoneOn ω (Ici 0))
    (hωp : ∀ r > 0, 0 < ω r)
    (hle : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, β s * ω (u s)) :
    ∀ t ∈ Icc a b,
      c ≤ c + ∫ s in a..t, β s * ω (u s) ∧
        bihariPrimitive ω r₀ (c + ∫ s in a..t, β s * ω (u s)) ≤
          bihariPrimitive ω r₀ c + ∫ s in a..t, β s := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hω0 : 0 ≤ ω 0 :=
    ge_of_tendsto ((hωc 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hωp r hr).le)
  have hωu_nonneg : ∀ s ∈ Icc a b, 0 ≤ ω (u s) := fun s hs ↦
    hω0.trans (hωm self_mem_Ici (hu₀ s hs) (hu₀ s hs))
  have hβω₀ : ∀ s ∈ Icc a b, 0 ≤ β s * ω (u s) := fun s hs ↦
    mul_nonneg (hβ₀ s hs) (hωu_nonneg s hs)
  have hβωc : ContinuousOn (fun s ↦ β s * ω (u s)) (Icc a b) :=
    hβ.mul (hωc.comp hu fun s hs ↦ hu₀ s hs)
  let V : ℝ → ℝ := fun r ↦ c + ∫ s in a..r, β s * ω (u s)
  have hV_ge : ∀ r ∈ Icc a b, c ≤ V r := fun r hr ↦
    le_add_of_nonneg_right <|
      intervalIntegral.integral_nonneg hr.1 fun s hs ↦ hβω₀ s ⟨hs.1, hs.2.trans hr.2⟩
  refine ⟨hV_ge t ht, ?_⟩
  have hV_pos : ∀ r ∈ Icc a b, 0 < V r := fun r hr ↦ hc.trans_le (hV_ge r hr)
  have hωI : ContinuousOn ω (Ioi 0) := hωc.mono Ioi_subset_Ici_self
  have hV_cont : ContinuousOn V (Icc a b) :=
    (continuousOn_const (c := c)).add
      (uIcc_of_le hab ▸
        intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hβωc.integrableOn_Icc))
  let Φ : ℝ → ℝ := fun r ↦ bihariPrimitive ω r₀ (V r)
  let Ψ : ℝ → ℝ := fun r ↦ bihariPrimitive ω r₀ c + ∫ s in a..r, β s
  have hΦc : ContinuousOn Φ (Icc a b) := fun r hr ↦
    (hasDerivAt_bihariPrimitive hr₀ (hV_pos r hr) hωI
      hωp).continuousAt.comp_continuousWithinAt (hV_cont r hr)
  have hΨc : ContinuousOn Ψ (Icc a b) :=
    (continuousOn_const (c := bihariPrimitive ω r₀ c)).add
      (uIcc_of_le hab ▸
        intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hβ.integrableOn_Icc))
  have hΦd : ∀ r ∈ Ico a b,
      HasDerivWithinAt Φ ((ω (V r))⁻¹ * (β r * ω (u r))) (Ici r) r := by
    intro r hr
    have hr' : r ∈ Icc a b := Ico_subset_Icc_self hr
    have hdV : HasDerivWithinAt V (β r * ω (u r)) (Ici r) r :=
      (hasDerivWithinAt_primitive_Ici hβωc hr).const_add c
    exact (hasDerivAt_bihariPrimitive hr₀ (hV_pos r hr') hωI hωp).comp_hasDerivWithinAt r hdV
  have hΨd : ∀ r ∈ Ico a b, HasDerivWithinAt Ψ (β r) (Ici r) r :=
    fun r hr ↦ (hasDerivWithinAt_primitive_Ici hβ hr).const_add (bihariPrimitive ω r₀ c)
  refine image_le_of_deriv_right_le_deriv_boundary hΦc hΦd ?_ hΨc hΨd ?_ ht
  · simp [Φ, Ψ, V]
  · intro r hr
    have hr' : r ∈ Icc a b := Ico_subset_Icc_self hr
    have hratio : (ω (V r))⁻¹ * ω (u r) ≤ 1 :=
      (inv_mul_le_iff₀ (hωp (V r) (hV_pos r hr'))).mpr
        ((hωm (hu₀ r hr') (hV_pos r hr').le (hle r hr')).trans_eq (mul_one _).symm)
    linarith [mul_le_mul_of_nonneg_left hratio (hβ₀ r hr')]

/-- **Bihari–LaSalle nonlinear integral inequality (pointwise form at positive values).**
Under the hypotheses of `ODE.bihari_lasalle_add_integral`, whenever `t ∈ [a, b]` satisfies
`0 < u t`, one has `bihariPrimitive ω r₀ (u t) ≤ bihariPrimitive ω r₀ c + ∫ s in a..t, β s`. -/
theorem bihari_lasalle {u β ω : ℝ → ℝ} {a b c r₀ : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu₀ : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hβ : ContinuousOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hc : 0 < c) (hr₀ : 0 < r₀)
    (hωc : ContinuousOn ω (Ici 0)) (hωm : MonotoneOn ω (Ici 0))
    (hωp : ∀ r > 0, 0 < ω r)
    (hle : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, β s * ω (u s))
    {t : ℝ} (ht : t ∈ Icc a b) (hut : 0 < u t) :
    bihariPrimitive ω r₀ (u t) ≤ bihariPrimitive ω r₀ c + ∫ s in a..t, β s := by
  obtain ⟨hcV, hV_bound⟩ :=
    bihari_lasalle_add_integral hu hu₀ hβ hβ₀ hc hr₀ hωc hωm hωp hle t ht
  have hωI : ContinuousOn ω (Ioi 0) := hωc.mono Ioi_subset_Ici_self
  have hmono := (strictMonoOn_bihariPrimitive hr₀ hωI hωp).monotoneOn
  exact (hmono hut (hc.trans_le hcV) (hle t ht)).trans hV_bound

end BihariLaSalle

/-! ### Osgood modulus of continuity and Osgood's uniqueness theorem -/

section Osgood

/-- An **Osgood modulus of continuity** is a function `ω : ℝ → ℝ` that is continuous and
nondecreasing on `[0, ∞)`, vanishes at `0`, is strictly positive on `(0, ∞)`, and has a divergent
reciprocal integral `∫ r in ε..δ, (ω r)⁻¹ → +∞` as `ε → 0⁺` for every `δ > 0`. -/
def IsOsgoodModulus (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ω 0 = 0 ∧ (∀ r > 0, 0 < ω r) ∧
    ∀ δ > 0, Tendsto (fun ε ↦ ∫ r in ε..δ, (ω r)⁻¹) (𝓝[>] 0) atTop

/-- Explicit defining formula for `ODE.IsOsgoodModulus`. -/
theorem isOsgoodModulus_def (ω : ℝ → ℝ) :
    IsOsgoodModulus ω = (ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ω 0 = 0 ∧
      (∀ r > 0, 0 < ω r) ∧ ∀ δ > 0, Tendsto (fun ε ↦ ∫ r in ε..δ, (ω r)⁻¹) (𝓝[>] 0) atTop) := rfl

/-- Characterization of `ODE.IsOsgoodModulus` via its defining regularity, monotonicity,
vanishing, positivity, and reciprocal divergence conditions. -/
@[grind =]
theorem isOsgoodModulus_iff {ω : ℝ → ℝ} :
    IsOsgoodModulus ω ↔ ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ω 0 = 0 ∧
      (∀ r > 0, 0 < ω r) ∧ ∀ δ > 0, Tendsto (fun ε ↦ ∫ r in ε..δ, (ω r)⁻¹) (𝓝[>] 0) atTop :=
  Iff.rfl

/-- Positive scalar multiples `c * ω r` (`c > 0`) of an Osgood modulus are Osgood moduli. -/
theorem IsOsgoodModulus.const_mul {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω) {c : ℝ} (hc : 0 < c) :
    IsOsgoodModulus (fun r ↦ c * ω r) := by
  rcases hω with ⟨hcont, hmono, h0, hpos, hdiv⟩
  refine ⟨continuousOn_const.mul hcont, ?_, by simp [h0], ?_, ?_⟩
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (hmono hx hy hxy) hc.le
  · intro r hr
    exact mul_pos hc (hpos r hr)
  · intro δ hδ
    have hlim : Tendsto (fun ε ↦ c⁻¹ * ∫ r in ε..δ, (ω r)⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr hc) (hdiv δ hδ)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ (mul_inv c (ω r)).symm

/-- **Comparison test for Osgood moduli.**
If `ω₁` is continuous and nondecreasing on `[0, ∞)` with `ω₁ 0 = 0` and `ω₁ r > 0` on `(0, ∞)`,
and `ω₁ r ≤ ω₂ r` on `(0, η]` (`η > 0`) for an Osgood modulus `ω₂`, then `ω₁` is an Osgood
modulus. -/
theorem IsOsgoodModulus.of_le_on_Ioi {ω₁ ω₂ : ℝ → ℝ}
    (hcont : ContinuousOn ω₁ (Ici 0)) (hmono : MonotoneOn ω₁ (Ici 0))
    (h0 : ω₁ 0 = 0) (hpos : ∀ r > 0, 0 < ω₁ r)
    (hω₂ : IsOsgoodModulus ω₂) {η : ℝ} (hη : 0 < η)
    (hle : ∀ r ∈ Ioc 0 η, ω₁ r ≤ ω₂ r) :
    IsOsgoodModulus ω₁ := by
  refine ⟨hcont, hmono, h0, hpos, ?_⟩
  rcases hω₂ with ⟨hcont₂, _, _, hpos₂, hdiv₂⟩
  have hcont₁I : ContinuousOn ω₁ (Ioi 0) := hcont.mono Ioi_subset_Ici_self
  have hcont₂I : ContinuousOn ω₂ (Ioi 0) := hcont₂.mono Ioi_subset_Ici_self
  intro δ hδ
  let δ₀ : ℝ := min δ η
  have hδ₀ : 0 < δ₀ := lt_min hδ hη
  have hshift : Tendsto (fun ε ↦ (∫ r in ε..δ₀, (ω₂ r)⁻¹) + ∫ r in δ₀..δ, (ω₁ r)⁻¹)
      (𝓝[>] 0) atTop :=
    (hdiv₂ δ₀ hδ₀).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hshift
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
  have h_adj := bihariPrimitive_add_adjacent hcont₁I hpos hε.1 hδ₀ hδ
  simp only [bihariPrimitive_def] at h_adj
  have hmono_int : (∫ r in ε..δ₀, (ω₂ r)⁻¹) ≤ ∫ r in ε..δ₀, (ω₁ r)⁻¹ := by
    refine intervalIntegral.integral_mono_on hε.2.le
      (intervalIntegrable_inv_of_continuousOn_Ioi hcont₂I hpos₂ hε.1 hδ₀)
      (intervalIntegrable_inv_of_continuousOn_Ioi hcont₁I hpos hε.1 hδ₀) fun r hr ↦ ?_
    have hr_pos : 0 < r := hε.1.trans_le hr.1
    exact inv_anti₀ (hpos r hr_pos) (hle r ⟨hr_pos, hr.2.trans (min_le_right δ η)⟩)
  linarith

/-- **Osgood zero-integral lemma.**
If `ω` is an Osgood modulus, `φ, β : ℝ → ℝ` are continuous and nonnegative on `[a, b]`, and
`φ t ≤ ∫ s in a..t, β s * ω (φ s)` for all `t ∈ [a, b]`, then `φ t = 0` for all `t ∈ [a, b]`. -/
theorem eq_zero_of_le_integral_mul_osgood {φ β ω : ℝ → ℝ} {a b : ℝ}
    (hω : IsOsgoodModulus ω)
    (hφ : ContinuousOn φ (Icc a b)) (hφ₀ : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (hβ : ContinuousOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hle : ∀ t ∈ Icc a b, φ t ≤ ∫ s in a..t, β s * ω (φ s)) :
    ∀ t ∈ Icc a b, φ t = 0 := by
  rcases hω with ⟨hωc, hωm, _, hωp, hωd⟩
  intro t₁ ht₁
  by_contra hne
  have hφp : 0 < φ t₁ := lt_of_le_of_ne (hφ₀ t₁ ht₁) (Ne.symm hne)
  let δ : ℝ := φ t₁ + 1
  have hδp : 0 < δ := by linarith
  have hsub : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc_right ht₁.2
  have hbound_ev : ∀ᶠ ε in 𝓝[>] 0,
      ∫ r in ε..δ, (ω r)⁻¹ ≤ (∫ r in φ t₁..δ, (ω r)⁻¹) + ∫ s in a..t₁, β s := by
    filter_upwards [Ioo_mem_nhdsGT hφp] with ε hε
    have hleε : ∀ t ∈ Icc a t₁, φ t ≤ ε + ∫ s in a..t, β s * ω (φ s) := fun t ht ↦ by
      linarith [hle t (hsub ht), hε.1]
    have hbihari := bihari_lasalle (hφ.mono hsub) (fun t ht ↦ hφ₀ t (hsub ht))
      (hβ.mono hsub) (fun t ht ↦ hβ₀ t (hsub ht)) hε.1 hδp hωc hωm hωp hleε
      ⟨ht₁.1, le_rfl⟩ hφp
    simp only [bihariPrimitive_def] at hbihari
    linarith [intervalIntegral.integral_symm (μ := volume) (f := fun σ ↦ (ω σ)⁻¹) (φ t₁) δ,
      intervalIntegral.integral_symm (μ := volume) (f := fun σ ↦ (ω σ)⁻¹) ε δ]
  obtain ⟨ε, hεb, hεg⟩ :=
    (hbound_ev.and ((hωd δ hδp).eventually_gt_atTop
      ((∫ r in φ t₁..δ, (ω r)⁻¹) + ∫ s in a..t₁, β s))).exists
  linarith

/-- **Osgood's ODE Uniqueness Theorem (time-dependent domain form).**
Let `E` be a real normed vector space, `ω` an Osgood modulus, and `β : ℝ → ℝ` continuous and
nonnegative on `[a, b]`. Suppose `v : ℝ → E → E` satisfies the Osgood bound
`‖v t x - v t y‖ ≤ β t * ω ‖x - y‖` for all `t ∈ [a, b)` and `x, y ∈ s t`. If two continuous
curves `x, y : ℝ → E` on `[a, b]` stay in `s t` and have right derivatives `v t (x t)` and
`v t (y t)` on `[a, b)` with `x a = y a`, then `EqOn x y (Icc a b)`. -/
theorem solution_unique_of_osgood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {s : ℝ → Set E} {x y : ℝ → E} {β ω : ℝ → ℝ} {a b : ℝ}
    (hω : IsOsgoodModulus ω)
    (hβ : ContinuousOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hv : ∀ t ∈ Ico a b, ∀ p ∈ s t, ∀ q ∈ s t, ‖v t p - v t q‖ ≤ β t * ω ‖p - q‖)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxs : ∀ t ∈ Ico a b, x t ∈ s t) (hy : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (v t (y t)) (Ici t) t)
    (hys : ∀ t ∈ Ico a b, y t ∈ s t)
    (ha : x a = y a) :
    EqOn x y (Icc a b) := by
  let φ : ℝ → ℝ := fun t ↦ ‖x t - y t‖
  have hw_cont : ContinuousOn (fun t ↦ x t - y t) (Icc a b) := hx.sub hy
  have hφc : ContinuousOn φ (Icc a b) := hw_cont.norm
  have hφ₀ : ∀ t ∈ Icc a b, 0 ≤ φ t := fun _ _ ↦ norm_nonneg _
  have hωc : ContinuousOn ω (Ici 0) := hω.1
  have hg_cont : ContinuousOn (fun t ↦ β t * ω (φ t)) (Icc a b) :=
    hβ.mul (hωc.comp hφc fun t ht ↦ hφ₀ t ht)
  have hint_le : ∀ t ∈ Icc a b, φ t ≤ ∫ τ in a..t, β τ * ω (φ τ) := by
    intro t ht
    have h0 := norm_sub_le_add_integral_of_hasDerivWithinAt (δ := 0) hw_cont
      (fun τ hτ ↦ (hx' τ hτ).sub (hy' τ hτ)) hg_cont
      (fun τ hτ ↦ hv τ hτ (x τ) (hxs τ hτ) (y τ) (hys τ hτ))
      (by simp [ha]) t ht
    simpa only [zero_add] using h0
  intro t ht
  have hzero := eq_zero_of_le_integral_mul_osgood hω hφc hφ₀ hβ hβ₀ hint_le t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Osgood's ODE Uniqueness Theorem (global spatial form on `[a, b]`).** -/
theorem solution_unique_of_osgood_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {x y : ℝ → E} {β ω : ℝ → ℝ} {a b : ℝ}
    (hω : IsOsgoodModulus ω)
    (hβ : ContinuousOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hv : ∀ t ∈ Ico a b, ∀ p q : E, ‖v t p - v t q‖ ≤ β t * ω ‖p - q‖)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (v t (y t)) (Ici t) t)
    (ha : x a = y a) :
    EqOn x y (Icc a b) :=
  solution_unique_of_osgood (s := fun _ ↦ univ) hω hβ hβ₀
    (fun t ht p _ q _ ↦ hv t ht p q) hx hx' (fun _ _ ↦ mem_univ _) hy hy'
    (fun _ _ ↦ mem_univ _) ha

/-- **Osgood's ODE Uniqueness Theorem on a forward ray `[a, ∞)`.**
If `β` is continuous and nonnegative on `[a, ∞)` and `x, y : ℝ → E` are forward solutions on
`[a, ∞)` agreeing at `a` under an Osgood modulus `ω`, then `EqOn x y (Ici a)`. -/
theorem solution_unique_of_osgood_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {s : ℝ → Set E} {x y : ℝ → E} {β ω : ℝ → ℝ} {a : ℝ}
    (hω : IsOsgoodModulus ω)
    (hβ : ContinuousOn β (Ici a)) (hβ₀ : ∀ t ∈ Ici a, 0 ≤ β t)
    (hv : ∀ t ∈ Ici a, ∀ p ∈ s t, ∀ q ∈ s t, ‖v t p - v t q‖ ≤ β t * ω ‖p - q‖)
    (hx : ContinuousOn x (Ici a)) (hx' : ∀ t ∈ Ici a, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxs : ∀ t ∈ Ici a, x t ∈ s t) (hy : ContinuousOn y (Ici a))
    (hy' : ∀ t ∈ Ici a, HasDerivWithinAt y (v t (y t)) (Ici t) t) (hys : ∀ t ∈ Ici a, y t ∈ s t)
    (ha : x a = y a) :
    EqOn x y (Ici a) := by
  intro t ht
  exact solution_unique_of_osgood (a := a) (b := t) hω
    (hβ.mono Icc_subset_Ici_self) (fun τ hτ ↦ hβ₀ τ hτ.1)
    (fun τ hτ p hp q hq ↦ hv τ hτ.1 p hp q hq)
    (hx.mono Icc_subset_Ici_self) (fun τ hτ ↦ hx' τ hτ.1) (fun τ hτ ↦ hxs τ hτ.1)
    (hy.mono Icc_subset_Ici_self) (fun τ hτ ↦ hy' τ hτ.1) (fun τ hτ ↦ hys τ hτ.1)
    ha ⟨ht, le_rfl⟩

/-- **Osgood's ODE Uniqueness Theorem on a half-open interval `[a, b)`.**
If `β` is continuous and nonnegative on `[a, b)` and `x, y : ℝ → E` are right-differentiable
solutions on `[a, b)` agreeing at `a` under an Osgood modulus `ω`, then `EqOn x y (Ico a b)`.
Unlike the compact-interval version, `β`, `x`, and `y` need not extend continuously to `b`. -/
theorem solution_unique_of_osgood_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {s : ℝ → Set E} {x y : ℝ → E} {β ω : ℝ → ℝ} {a b : ℝ}
    (hω : IsOsgoodModulus ω)
    (hβ : ContinuousOn β (Ico a b)) (hβ₀ : ∀ t ∈ Ico a b, 0 ≤ β t)
    (hv : ∀ t ∈ Ico a b, ∀ p ∈ s t, ∀ q ∈ s t, ‖v t p - v t q‖ ≤ β t * ω ‖p - q‖)
    (hx : ContinuousOn x (Ico a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxs : ∀ t ∈ Ico a b, x t ∈ s t) (hy : ContinuousOn y (Ico a b))
    (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (v t (y t)) (Ici t) t) (hys : ∀ t ∈ Ico a b, y t ∈ s t)
    (ha : x a = y a) :
    EqOn x y (Ico a b) := by
  intro t ht
  have hsub : Icc a t ⊆ Ico a b := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  exact solution_unique_of_osgood (a := a) (b := t) hω
    (hβ.mono hsub) (fun τ hτ ↦ hβ₀ τ (hsub hτ))
    (fun τ hτ p hp q hq ↦ hv τ (hsub <| Ico_subset_Icc_self hτ) p hp q hq)
    (hx.mono hsub) (fun τ hτ ↦ hx' τ (hsub <| Ico_subset_Icc_self hτ))
    (fun τ hτ ↦ hxs τ (hsub <| Ico_subset_Icc_self hτ))
    (hy.mono hsub) (fun τ hτ ↦ hy' τ (hsub <| Ico_subset_Icc_self hτ))
    (fun τ hτ ↦ hys τ (hsub <| Ico_subset_Icc_self hτ))
    ha ⟨ht.1, le_rfl⟩

/-- **Two-sided Osgood ODE Uniqueness Theorem on an open interval `(a, b)`.**
If `ω` is an Osgood modulus, `β : ℝ → ℝ` is continuous and nonnegative on `(a, b)`, `v : ℝ → E → E`
satisfies `‖v t p - v t q‖ ≤ β t * ω ‖p - q‖` on `s t` for `t ∈ (a, b)`, and `x, y : ℝ → E` stay in
`s t` and satisfy `HasDerivAt x (v t (x t)) t` and `HasDerivAt y (v t (y t)) t` for all `t ∈ (a, b)`
with `x t₀ = y t₀` at some `t₀ ∈ (a, b)`, then `EqOn x y (Ioo a b)`. -/
theorem solution_unique_of_osgood_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {s : ℝ → Set E} {x y : ℝ → E} {β ω : ℝ → ℝ} {a b t₀ : ℝ}
    (hω : IsOsgoodModulus ω) (ht₀ : t₀ ∈ Ioo a b)
    (hβ : ContinuousOn β (Ioo a b)) (hβ₀ : ∀ t ∈ Ioo a b, 0 ≤ β t)
    (hv : ∀ t ∈ Ioo a b, ∀ p ∈ s t, ∀ q ∈ s t, ‖v t p - v t q‖ ≤ β t * ω ‖p - q‖)
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t) (hxs : ∀ t ∈ Ioo a b, x t ∈ s t)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (v t (y t)) t) (hys : ∀ t ∈ Ioo a b, y t ∈ s t)
    (hinit : x t₀ = y t₀) :
    EqOn x y (Ioo a b) := by
  intro t ht
  rcases le_total t₀ t with hle | hle
  · have hsub : Icc t₀ t ⊆ Ioo a b := fun τ hτ ↦ ⟨ht₀.1.trans_le hτ.1, hτ.2.trans_lt ht.2⟩
    exact solution_unique_of_osgood (a := t₀) (b := t) hω
      (hβ.mono hsub) (fun τ hτ ↦ hβ₀ τ (hsub hτ))
      (fun τ hτ p hp q hq ↦ hv τ (hsub <| Ico_subset_Icc_self hτ) p hp q hq)
      (fun τ hτ ↦ (hx τ (hsub hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hx τ (hsub <| Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hxs τ (hsub <| Ico_subset_Icc_self hτ))
      (fun τ hτ ↦ (hy τ (hsub hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hy τ (hsub <| Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hys τ (hsub <| Ico_subset_Icc_self hτ))
      hinit ⟨hle, le_rfl⟩
  · have hsub : ∀ τ ∈ Icc (-t₀) (-t), -τ ∈ Ioo a b := fun τ hτ ↦
      ⟨by linarith [ht.1, hτ.2], by linarith [hτ.1, ht₀.2]⟩
    have hrev_x : ∀ τ ∈ Icc (-t₀) (-t), HasDerivAt (fun r ↦ x (-r)) (-v (-τ) (x (-τ))) τ :=
      fun τ hτ ↦ by simpa [Function.comp_def] using (hx (-τ) (hsub τ hτ)).scomp τ (hasDerivAt_neg τ)
    have hrev_y : ∀ τ ∈ Icc (-t₀) (-t), HasDerivAt (fun r ↦ y (-r)) (-v (-τ) (y (-τ))) τ :=
      fun τ hτ ↦ by simpa [Function.comp_def] using (hy (-τ) (hsub τ hτ)).scomp τ (hasDerivAt_neg τ)
    have heq := solution_unique_of_osgood (v := fun r p ↦ -v (-r) p) (s := fun r ↦ s (-r))
      (x := fun r ↦ x (-r)) (y := fun r ↦ y (-r)) (β := fun r ↦ β (-r))
      (a := -t₀) (b := -t) hω
      (hβ.comp continuous_neg.continuousOn hsub) (fun τ hτ ↦ hβ₀ (-τ) (hsub τ hτ))
      (fun τ hτ p hp q hq ↦ by
        simpa only [neg_sub_neg, norm_sub_rev] using
          hv (-τ) (hsub τ <| Ico_subset_Icc_self hτ) q hq p hp)
      (fun τ hτ ↦ (hrev_x τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hrev_x τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hxs (-τ) (hsub τ <| Ico_subset_Icc_self hτ))
      (fun τ hτ ↦ (hrev_y τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hrev_y τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hys (-τ) (hsub τ <| Ico_subset_Icc_self hτ))
      (by simp [hinit]) ⟨neg_le_neg hle, le_rfl⟩
    simpa only [neg_neg] using heq

/-- **Global two-sided Osgood ODE Uniqueness Theorem on `ℝ`.**
If `ω` is an Osgood modulus, `β : ℝ → ℝ` is continuous and nonnegative on `ℝ`, `v : ℝ → E → E`
satisfies `‖v t p - v t q‖ ≤ β t * ω ‖p - q‖` globally, and `x, y : ℝ → E` satisfy
`HasDerivAt x (v t (x t)) t` and `HasDerivAt y (v t (y t)) t` for all `t : ℝ` with `x t₀ = y t₀`,
then `x = y`. -/
theorem solution_unique_of_osgood_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ℝ → E → E} {x y : ℝ → E} {β ω : ℝ → ℝ} {t₀ : ℝ}
    (hω : IsOsgoodModulus ω)
    (hβ : Continuous β) (hβ₀ : ∀ t, 0 ≤ β t)
    (hv : ∀ t p q, ‖v t p - v t q‖ ≤ β t * ω ‖p - q‖)
    (hx : ∀ t, HasDerivAt x (v t (x t)) t) (hy : ∀ t, HasDerivAt y (v t (y t)) t)
    (ht₀ : x t₀ = y t₀) :
    x = y := by
  funext t
  exact solution_unique_of_osgood_Ioo (s := fun _ ↦ univ) (a := min t₀ t - 1) (b := max t₀ t + 1)
    hω ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
    hβ.continuousOn (fun τ _ ↦ hβ₀ τ) (fun τ _ p _ q _ ↦ hv τ p q)
    (fun τ _ ↦ hx τ) (fun _ _ ↦ mem_univ _) (fun τ _ ↦ hy τ) (fun _ _ ↦ mem_univ _) ht₀
    ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩

end Osgood

/-! ### Domain-authentic positive and negative witnesses -/

section Witnesses

/-- **Positive witness (linear Lipschitz modulus).**
For every `L > 0`, the linear modulus `r ↦ L * max r 0` is an Osgood modulus of continuity. -/
theorem isOsgoodModulus_mul_max_zero {L : ℝ} (hL : 0 < L) :
    IsOsgoodModulus (fun r ↦ L * max r 0) := by
  refine ⟨by fun_prop, ?_, by simp, ?_, ?_⟩
  · intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left (max_le_max_right 0 hxy) hL.le
  · intro r hr
    dsimp only
    rw [max_eq_left hr.le]
    exact mul_pos hL hr
  · intro δ hδ
    have hneg : Tendsto (fun ε ↦ -Real.log ε) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hlim : Tendsto (fun ε ↦ L⁻¹ * (Real.log δ - Real.log ε)) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr hL)
        (by simpa only [sub_eq_add_neg] using tendsto_const_nhds.add_atTop hneg)
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hcongr : (∫ r in ε..δ, (L * max r 0)⁻¹) = ∫ r in ε..δ, L⁻¹ * r⁻¹ :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hε.2.le] at hr
        rw [max_eq_left (hε.1.le.trans hr.1), mul_inv]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_of_pos hε.1 hδ,
      Real.log_div hδ.ne' hε.1.ne']

/-- **Negative witness (Hölder-`1/2` modulus).**
The continuous nondecreasing modulus `r ↦ 2 * Real.sqrt (max r 0)` is *not* an Osgood modulus,
because `∫ r in 0..1, (2 * Real.sqrt r)⁻¹ = 1 < ∞`. -/
theorem not_isOsgoodModulus_two_mul_sqrt_max :
    ¬ IsOsgoodModulus (fun r ↦ 2 * Real.sqrt (max r 0)) := by
  intro h
  have hdiv := h.2.2.2.2 1 one_pos
  have hconv : Tendsto (fun ε ↦ ∫ r in ε..(1 : ℝ), (2 * Real.sqrt (max r 0))⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    have hcont_sub : Continuous (fun ε : ℝ ↦ 1 - Real.sqrt ε) := by fun_prop
    have hlim : Tendsto (fun ε : ℝ ↦ 1 - Real.sqrt ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hcont_sub.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    have hderiv : ∀ r ∈ Ioo ε 1, HasDerivAt (fun x ↦ Real.sqrt x) ((2 * Real.sqrt r)⁻¹) r := by
      intro r hr
      simpa [one_div] using Real.hasDerivAt_sqrt (hε.1.trans hr.1).ne'
    have hint : IntervalIntegrable (fun r ↦ (2 * Real.sqrt r)⁻¹) volume ε 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hε.2.le]; exact (continuousOn_const.mul
          Real.continuous_sqrt.continuousOn).inv₀ fun r hr ↦
            mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hε.1.trans_le hr.1)).ne')
    have hcongr : (∫ r in ε..(1 : ℝ), (2 * Real.sqrt (max r 0))⁻¹) =
        ∫ r in ε..(1 : ℝ), (2 * Real.sqrt r)⁻¹ :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hε.2.le] at hr
        rw [max_eq_left (hε.1.le.trans hr.1)]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
      Real.continuous_sqrt.continuousOn hderiv hint, Real.sqrt_one]
  exact not_tendsto_nhds_of_tendsto_atTop hdiv 1 hconv

/-- **Sharpness of Osgood's uniqueness criterion (Peano branching counterexample).**
For the non-Osgood modulus `ω₁/₂(r) = 2 * Real.sqrt (max r 0)`, the scalar initial value problem
`x'(t) = 2 * Real.sqrt (max (x t) 0)` on `[0, 1]` with `x 0 = 0` admits two distinct solutions
`x₀(t) = 0` and `x₁(t) = t ^ 2` satisfying `x₀ 1 ≠ x₁ 1`. -/
theorem exists_ne_solutions_two_mul_sqrt_max :
    ∃ x₀ x₁ : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x₀ (2 * Real.sqrt (max (x₀ t) 0)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x₁ (2 * Real.sqrt (max (x₁ t) 0)) (Icc 0 1) t) ∧
      x₀ 0 = 0 ∧ x₁ 0 = 0 ∧ x₀ 1 ≠ x₁ 1 := by
  refine ⟨fun _ ↦ 0, fun t ↦ t ^ 2, ?_, ?_, rfl, by norm_num, by norm_num⟩
  · intro t _
    simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)
  · intro t ht
    rw [max_eq_left (sq_nonneg t), Real.sqrt_sq ht.1]
    exact ((hasDerivAt_pow 2 t).congr_deriv (by ring)).hasDerivWithinAt

end Witnesses

end ODE
