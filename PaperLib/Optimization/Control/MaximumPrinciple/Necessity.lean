module

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Pontryagin Adjoint Variational Identity and Convex-Control Necessary Conditions

This module develops first-order necessary optimality conditions for continuous-time optimal
control with linear time-varying state dynamics `x' = A t x + B t u` in real Hilbert spaces along
piecewise-`C¹` trajectories:

- Exact backward adjoint variational identity eliminating trajectory variations `y` in favor of
  control variations `δu` (`Dynamics.adjoint_variational_identity` and its Hilbert-control
  specialization `Dynamics.adjoint_variational_identity_hilbert`).
- Integral first-order Pontryagin necessary condition under convex control perturbations
  `u_ε = (1 - ε) • u_star + ε • u`
  (`Dynamics.integral_variational_inequality_of_convex_perturbation` and
  `Dynamics.integral_variational_inequality_of_convex_perturbation_hilbert`).
- Pointwise Pontryagin necessary condition at interior continuity points under localized
  needle-convex perturbations
  (`Dynamics.pointwise_variational_inequality_of_localized_perturbation` and
  `Dynamics.pointwise_variational_inequality_of_localized_perturbation_hilbert`).

## Main declarations

- `Dynamics.adjoint_variational_identity`, `Dynamics.adjoint_variational_identity_hilbert`:
  backward adjoint variational identity pairing state/terminal gradients against control variations.
- `Dynamics.integral_variational_inequality_of_convex_perturbation`,
  `Dynamics.integral_variational_inequality_of_convex_perturbation_hilbert`: integral first-order
  Pontryagin variational inequality under convex control perturbations.
- `Dynamics.pointwise_variational_inequality_of_localized_perturbation`,
  `Dynamics.pointwise_variational_inequality_of_localized_perturbation_hilbert`: pointwise
  Pontryagin variational inequality at interior continuity points under localized needle-convex
  perturbations.

## References

* Pierre Mendy, Babacar M. Ndiaye, Diaraf Seck, Idrissa Ly, *The Wade Formula and the oil price
  fluctuation: An Optimal Control Theory approach*, arXiv:2211.13714 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set

namespace Dynamics

/-! ### Pontryagin adjoint variational identity and convex-control necessary conditions -/

section Necessity

private lemma intervalIntegrable_inner_continuousOn_left {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ} (hab : a ≤ b)
    {p v : ℝ → H} (hp : ContinuousOn p (Icc a b)) (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun t ↦ inner ℝ (p t) (v t)) volume a b := by
  simpa only [inner_zero_left, add_zero] using
    intervalIntegral.intervalIntegrable_inner_add_of_continuousOn hab (x := fun _ ↦ 0)
      (w := fun _ ↦ 0) continuousOn_const hp hv intervalIntegrable_const

/-- **Pontryagin exact adjoint variational identity.** Let `A : ℝ → (H →L[ℝ] H)` be continuous on
`[a, b]` (`a ≤ b`) on a complete real Hilbert space `H`, let `g_x : ℝ → H` be continuous on
`[a, b]`, and let `p : ℝ → H` solve the backward adjoint equation
`HasDerivAt p (-((A t).adjoint (p t)) - g_x t) t` on `[a, b]` with terminal value `p b = g_f`.
For every variation `y : ℝ → H` continuous on `[a, b]` with `y a = 0` and derivative
`A t (y t) + B t (δu t)` off a finite set `F_y` (where `t ↦ B t (δu t)` is interval-integrable on
`a..b`), `(∫ t in a..b, inner ℝ (g_x t) (y t)) + inner ℝ g_f (y b) =
∫ t in a..b, inner ℝ (p t) (B t (δu t))`. -/
theorem adjoint_variational_identity
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a b : ℝ} (hab : a ≤ b)
    {A : ℝ → (H →L[ℝ] H)} {B : ℝ → (U →L[ℝ] H)}
    (hA_cont : ContinuousOn A (Icc a b))
    {g_x p y : ℝ → H} {g_f : H} {δu : ℝ → U} {F_y : Finset ℝ}
    (hgx_cont : ContinuousOn g_x (Icc a b))
    (hp_deriv : ∀ t ∈ Icc a b, HasDerivAt p (-((A t).adjoint (p t)) - g_x t) t)
    (hp_term : p b = g_f)
    (hy_init : y a = 0)
    (hy_cont : ContinuousOn y (Icc a b))
    (hBδu_int : IntervalIntegrable (fun t ↦ B t (δu t)) volume a b)
    (hy_deriv : ∀ t ∈ Ioo a b \ (F_y : Set ℝ), HasDerivAt y (A t (y t) + B t (δu t)) t) :
    (∫ t in a..b, inner ℝ (g_x t) (y t)) + inner ℝ g_f (y b) =
      ∫ t in a..b, inner ℝ (p t) (B t (δu t)) := by
  have hp_cont : ContinuousOn p (Icc a b) :=
    fun t ht ↦ (hp_deriv t ht).continuousAt.continuousWithinAt
  have hAadj_cont : ContinuousOn (fun t ↦ (A t).adjoint (p t)) (Icc a b) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA_cont).clm_apply hp_cont
  have hp'_int : IntervalIntegrable (fun t ↦ -((A t).adjoint (p t)) - g_x t) volume a b :=
    (hAadj_cont.neg.sub hgx_cont).intervalIntegrable_of_Icc hab
  have hAy_int : IntervalIntegrable (fun t ↦ A t (y t)) volume a b :=
    (hA_cont.clm_apply hy_cont).intervalIntegrable_of_Icc hab
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    hab hy_cont hp_cont (hAy_int.add hBδu_int) hp'_int hy_deriv
    (fun t ht ↦ hp_deriv t (Ioo_subset_Icc_self ht.1))
  rw [hp_term, hy_init, inner_zero_right, sub_zero] at hibp
  have hpoint (t : ℝ) :
      inner ℝ (p t) (A t (y t) + B t (δu t)) + inner ℝ (-((A t).adjoint (p t)) - g_x t) (y t) =
        inner ℝ (p t) (B t (δu t)) - inner ℝ (g_x t) (y t) := by
    rw [inner_add_right, inner_sub_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
    ring
  simp_rw [hpoint] at hibp
  have hint_pB : IntervalIntegrable (fun t ↦ inner ℝ (p t) (B t (δu t))) volume a b :=
    intervalIntegrable_inner_continuousOn_left hab hp_cont hBδu_int
  have hint_gx : IntervalIntegrable (fun t ↦ inner ℝ (g_x t) (y t)) volume a b :=
    (hgx_cont.inner hy_cont).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_sub hint_pB hint_gx] at hibp
  linarith

/-- Hilbert-control specialization of `Dynamics.adjoint_variational_identity` writing the control
pairing via `(B t).adjoint (p t)` when `U` is a complete real inner product space. -/
theorem adjoint_variational_identity_hilbert
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {a b : ℝ} (hab : a ≤ b)
    {A : ℝ → (H →L[ℝ] H)} {B : ℝ → (U →L[ℝ] H)}
    (hA_cont : ContinuousOn A (Icc a b))
    {g_x p y : ℝ → H} {g_f : H} {u_star u : ℝ → U} {F_y : Finset ℝ}
    (hgx_cont : ContinuousOn g_x (Icc a b))
    (hp_deriv : ∀ t ∈ Icc a b, HasDerivAt p (-((A t).adjoint (p t)) - g_x t) t)
    (hp_term : p b = g_f)
    (hy_init : y a = 0)
    (hy_cont : ContinuousOn y (Icc a b))
    (hBδu_int : IntervalIntegrable (fun t ↦ B t (u t - u_star t)) volume a b)
    (hy_deriv : ∀ t ∈ Ioo a b \ (F_y : Set ℝ),
      HasDerivAt y (A t (y t) + B t (u t - u_star t)) t) :
    (∫ t in a..b, inner ℝ (g_x t) (y t)) + inner ℝ g_f (y b) =
      ∫ t in a..b, inner ℝ ((B t).adjoint (p t)) (u t - u_star t) := by
  rw [adjoint_variational_identity hab hA_cont hgx_cont hp_deriv hp_term hy_init hy_cont
    hBδu_int hy_deriv]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left]

/-- Helper deducing `y = ε⁻¹ • (x_ε - x_star)` variational dynamics for linear control perturbations
`u_star t + ε • δu t`. -/
private lemma normalized_variation_adjoint_identity
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a b ε : ℝ} (hab : a ≤ b) (hε : ε ≠ 0) {x₀ : H}
    {A : ℝ → (H →L[ℝ] H)} {B : ℝ → (U →L[ℝ] H)}
    (hA_cont : ContinuousOn A (Icc a b))
    {x_star x_ε : ℝ → H} {u_star δu : ℝ → U} {F_star F_ε : Finset ℝ}
    (hx_star_a : x_star a = x₀) (hx_star_cont : ContinuousOn x_star (Icc a b))
    (hf_star_int : IntervalIntegrable (fun t ↦ A t (x_star t) + B t (u_star t)) volume a b)
    (hdx_star : ∀ t ∈ Ioo a b \ (F_star : Set ℝ),
      HasDerivAt x_star (A t (x_star t) + B t (u_star t)) t)
    (hx_ε_a : x_ε a = x₀) (hx_ε_cont : ContinuousOn x_ε (Icc a b))
    (hf_ε_int : IntervalIntegrable
      (fun t ↦ A t (x_ε t) + B t (u_star t + ε • δu t)) volume a b)
    (hdx_ε : ∀ t ∈ Ioo a b \ (F_ε : Set ℝ),
      HasDerivAt x_ε (A t (x_ε t) + B t (u_star t + ε • δu t)) t)
    {g_x p : ℝ → H} {g_f : H}
    (hgx_cont : ContinuousOn g_x (Icc a b))
    (hp_deriv : ∀ t ∈ Icc a b, HasDerivAt p (-((A t).adjoint (p t)) - g_x t) t)
    (hp_term : p b = g_f) :
    IntervalIntegrable (fun t ↦ B t (δu t)) volume a b ∧
      (∫ t in a..b, inner ℝ (g_x t) (ε⁻¹ • (x_ε t - x_star t))) +
        inner ℝ g_f (ε⁻¹ • (x_ε b - x_star b)) =
      ∫ t in a..b, inner ℝ (p t) (B t (δu t)) := by
  classical
  let y : ℝ → H := fun t ↦ ε⁻¹ • (x_ε t - x_star t)
  have hy_init : y a = 0 := by simp [y, hx_ε_a, hx_star_a]
  have hy_cont : ContinuousOn y (Icc a b) := (hx_ε_cont.sub hx_star_cont).const_smul ε⁻¹
  have hlin_diff (t : ℝ) :
      ε⁻¹ • ((A t (x_ε t) + B t (u_star t + ε • δu t)) - (A t (x_star t) + B t (u_star t))) =
        A t (y t) + B t (δu t) := by
    have hB_rw : B t (u_star t + ε • δu t) - B t (u_star t) = ε • B t (δu t) := by
      rw [map_add, map_smul, add_sub_cancel_left]
    have hsplit : (A t (x_ε t) + B t (u_star t + ε • δu t)) - (A t (x_star t) + B t (u_star t)) =
        (A t (x_ε t) - A t (x_star t)) + (B t (u_star t + ε • δu t) - B t (u_star t)) := by abel
    rw [hsplit, ← map_sub (A t), hB_rw, smul_add, ← map_smul (A t), inv_smul_smul₀ hε]
  have hAy_int : IntervalIntegrable (fun t ↦ A t (y t)) volume a b :=
    (hA_cont.clm_apply hy_cont).intervalIntegrable_of_Icc hab
  have htot_int : IntervalIntegrable (fun t ↦ A t (y t) + B t (δu t)) volume a b :=
    ((hf_ε_int.sub hf_star_int).smul ε⁻¹).congr fun t _ ↦ hlin_diff t
  have hBδu_int : IntervalIntegrable (fun t ↦ B t (δu t)) volume a b := by
    simpa only [add_sub_cancel_left] using htot_int.sub hAy_int
  have hy_deriv : ∀ t ∈ Ioo a b \ ((F_ε ∪ F_star : Finset ℝ) : Set ℝ),
      HasDerivAt y (A t (y t) + B t (δu t)) t := fun t ht ↦ by
    rw [← hlin_diff t]
    exact HasDerivAt.const_smul ε⁻¹
      ((hdx_ε t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left F_star h))⟩).sub
        (hdx_star t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F_ε h))⟩))
  exact ⟨hBδu_int, adjoint_variational_identity hab hA_cont hgx_cont hp_deriv hp_term
    hy_init hy_cont hBδu_int hy_deriv⟩

/-- **First-order integral Pontryagin necessary condition** for linear-state dynamics under convex
control perturbations `u_ε t = (1 - ε) • u_star t + ε • u` (`u ∈ Ω`, `Ω` convex). Given an optimal
process `(x_star, u_star)` whose Bolza cost directional derivative along the normalized trajectory
variation `y_u = ε⁻¹ • (x_ε - x_star)` is nonnegative, substituting the backward adjoint equation
eliminates `y_u` and yields
`0 ≤ ∫ t in a..b, (du_L t (u - u_star t) + inner ℝ (p t) (B t (u - u_star t)))` for every `u ∈ Ω`.
-/
theorem integral_variational_inequality_of_convex_perturbation
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Ω : Set U} (hΩ : Convex ℝ Ω)
    {a b : ℝ} (hab : a ≤ b) {x₀ : H}
    {A : ℝ → (H →L[ℝ] H)} {B : ℝ → (U →L[ℝ] H)}
    (hA_cont : ContinuousOn A (Icc a b))
    {L : ℝ → H → U → ℝ}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess (fun t x u ↦ A t x + B t u) L Ω a b x₀ x_star u_star)
    {g_x p : ℝ → H} {g_f : H}
    (hgx_cont : ContinuousOn g_x (Icc a b))
    (hp_deriv : ∀ t ∈ Icc a b, HasDerivAt p (-((A t).adjoint (p t)) - g_x t) t)
    (hp_term : p b = g_f)
    {du_L : ℝ → (U →L[ℝ] ℝ)}
    (hpert : ∀ u ∈ Ω,
      (∀ t ∈ Icc a b, ∀ ε ∈ Ioo (0 : ℝ) 1, (1 - ε) • u_star t + ε • u ∈ Ω) →
      ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ (x_ε : ℝ → H) (F_ε : Finset ℝ),
        x_ε a = x₀ ∧ ContinuousOn x_ε (Icc a b) ∧
        IntervalIntegrable (fun t ↦ A t (x_ε t) + B t ((1 - ε) • u_star t + ε • u)) volume a b ∧
        (∀ t ∈ Ioo a b \ (F_ε : Set ℝ),
          HasDerivAt x_ε (A t (x_ε t) + B t ((1 - ε) • u_star t + ε • u)) t) ∧
        IntervalIntegrable (fun t ↦ du_L t (u - u_star t)) volume a b ∧
        0 ≤ (∫ t in a..b, (inner ℝ (g_x t) (ε⁻¹ • (x_ε t - x_star t)) +
              du_L t (u - u_star t))) +
            inner ℝ g_f (ε⁻¹ • (x_ε b - x_star b))) :
    ∀ u ∈ Ω,
      0 ≤ ∫ t in a..b, (du_L t (u - u_star t) + inner ℝ (p t) (B t (u - u_star t))) := by
  obtain ⟨hx_star_a, hx_star_cont, hu_star_mem, hf_star_int, -, F_star, hdx_star⟩ :=
    isPiecewiseAdmissibleProcess_iff.mp hadm_star
  intro u hu
  have hconv_mem : ∀ t ∈ Icc a b, ∀ ε ∈ Ioo (0 : ℝ) 1, (1 - ε) • u_star t + ε • u ∈ Ω :=
    fun t ht ε hε ↦ hΩ (hu_star_mem t ht) hu (sub_nonneg.mpr hε.2.le) hε.1.le (sub_add_cancel 1 ε)
  obtain ⟨ε, hε, x_ε, F_ε, hx_ε_a, hx_ε_cont, hf_ε_int, hdx_ε, hdu_int, hdir_nonneg⟩ :=
    hpert u hu hconv_mem
  have hconv_eq (t : ℝ) : (1 - ε) • u_star t + ε • u = u_star t + ε • (u - u_star t) := by module
  simp_rw [hconv_eq] at hf_ε_int hdx_ε
  obtain ⟨hBδu_int, hadj_id⟩ := normalized_variation_adjoint_identity hab hε.1.ne' hA_cont
    hx_star_a hx_star_cont hf_star_int hdx_star hx_ε_a hx_ε_cont hf_ε_int hdx_ε
    hgx_cont hp_deriv hp_term
  have hp_cont : ContinuousOn p (Icc a b) :=
    fun t ht ↦ (hp_deriv t ht).continuousAt.continuousWithinAt
  have hint_gx : IntervalIntegrable
      (fun t ↦ inner ℝ (g_x t) (ε⁻¹ • (x_ε t - x_star t))) volume a b :=
    (hgx_cont.inner ((hx_ε_cont.sub hx_star_cont).const_smul ε⁻¹)).intervalIntegrable_of_Icc hab
  have hint_pB : IntervalIntegrable (fun t ↦ inner ℝ (p t) (B t (u - u_star t))) volume a b :=
    intervalIntegrable_inner_continuousOn_left hab hp_cont hBδu_int
  rw [intervalIntegral.integral_add hint_gx hdu_int] at hdir_nonneg
  rw [intervalIntegral.integral_add hdu_int hint_pB]
  linarith

/-- Hilbert-control specialization of
`Dynamics.integral_variational_inequality_of_convex_perturbation`
expressing the integral necessary condition with `inner ℝ ((B t).adjoint (p t)) (u - u_star t)`. -/
theorem integral_variational_inequality_of_convex_perturbation_hilbert
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {Ω : Set U} (hΩ : Convex ℝ Ω)
    {a b : ℝ} (hab : a ≤ b) {x₀ : H}
    {A : ℝ → (H →L[ℝ] H)} {B : ℝ → (U →L[ℝ] H)}
    (hA_cont : ContinuousOn A (Icc a b))
    {L : ℝ → H → U → ℝ}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess (fun t x u ↦ A t x + B t u) L Ω a b x₀ x_star u_star)
    {g_x p : ℝ → H} {g_f : H}
    (hgx_cont : ContinuousOn g_x (Icc a b))
    (hp_deriv : ∀ t ∈ Icc a b, HasDerivAt p (-((A t).adjoint (p t)) - g_x t) t)
    (hp_term : p b = g_f)
    {du_L : ℝ → (U →L[ℝ] ℝ)}
    (hpert : ∀ u ∈ Ω,
      (∀ t ∈ Icc a b, ∀ ε ∈ Ioo (0 : ℝ) 1, (1 - ε) • u_star t + ε • u ∈ Ω) →
      ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ (x_ε : ℝ → H) (F_ε : Finset ℝ),
        x_ε a = x₀ ∧ ContinuousOn x_ε (Icc a b) ∧
        IntervalIntegrable (fun t ↦ A t (x_ε t) + B t ((1 - ε) • u_star t + ε • u)) volume a b ∧
        (∀ t ∈ Ioo a b \ (F_ε : Set ℝ),
          HasDerivAt x_ε (A t (x_ε t) + B t ((1 - ε) • u_star t + ε • u)) t) ∧
        IntervalIntegrable (fun t ↦ du_L t (u - u_star t)) volume a b ∧
        0 ≤ (∫ t in a..b, (inner ℝ (g_x t) (ε⁻¹ • (x_ε t - x_star t)) +
              du_L t (u - u_star t))) +
            inner ℝ g_f (ε⁻¹ • (x_ε b - x_star b))) :
    ∀ u ∈ Ω,
      0 ≤ ∫ t in a..b,
        (du_L t (u - u_star t) + inner ℝ ((B t).adjoint (p t)) (u - u_star t)) := by
  intro u hu
  have h := integral_variational_inequality_of_convex_perturbation hΩ hab hA_cont hadm_star
    hgx_cont hp_deriv hp_term hpert u hu
  rwa [intervalIntegral.integral_congr fun t _ ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left]] at h

/-- **Pointwise Pontryagin variational inequality at interior continuity points.** Suppose `p`
solves the backward adjoint equation on `[a, b]` (`a ≤ b`), `t₀ ∈ Ioo a b`, `u ∈ Ω` (`Ω` convex),
and localized needle-convex perturbations
`t ↦ u_star t + ε • (Icc (t₀ - δ) (t₀ + δ)).indicator (fun s ↦ u - u_star s) t` (which remain
`Ω`-valued by convexity of `Ω`) satisfy the first-order directional derivative nonnegativity on
`[t₀ - δ, t₀ + δ] ⊆ Ioo a b`. If
`t ↦ du_L t (u - u_star t) + inner ℝ (p t) (B t (u - u_star t))` is continuous at `t₀`, then
`0 ≤ du_L t₀ (u - u_star t₀) + inner ℝ (p t₀) (B t₀ (u - u_star t₀))`. -/
theorem pointwise_variational_inequality_of_localized_perturbation
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Ω : Set U} (hΩ : Convex ℝ Ω)
    {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Ioo a b) {x₀ : H}
    {A : ℝ → (H →L[ℝ] H)} {B : ℝ → (U →L[ℝ] H)}
    (hA_cont : ContinuousOn A (Icc a b))
    {L : ℝ → H → U → ℝ}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess (fun t x v ↦ A t x + B t v) L Ω a b x₀ x_star u_star)
    {g_x p : ℝ → H} {g_f : H}
    (hgx_cont : ContinuousOn g_x (Icc a b))
    (hp_deriv : ∀ t ∈ Icc a b, HasDerivAt p (-((A t).adjoint (p t)) - g_x t) t)
    (hp_term : p b = g_f)
    {du_L : ℝ → (U →L[ℝ] ℝ)} {u : U} (hu : u ∈ Ω)
    (hcont_t₀ : ContinuousAt
      (fun t ↦ du_L t (u - u_star t) + inner ℝ (p t) (B t (u - u_star t))) t₀)
    (hneedle : ∀ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo a b →
      (∀ t ∈ Icc a b, ∀ ε ∈ Ioo (0 : ℝ) 1,
        u_star t + ε • (Icc (t₀ - δ) (t₀ + δ)).indicator (fun s ↦ u - u_star s) t ∈ Ω) →
      ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ (x_ε : ℝ → H) (F_ε : Finset ℝ),
        x_ε a = x₀ ∧ ContinuousOn x_ε (Icc a b) ∧
        IntervalIntegrable (fun t ↦ A t (x_ε t) + B t (u_star t +
          ε • (Icc (t₀ - δ) (t₀ + δ)).indicator (fun s ↦ u - u_star s) t)) volume a b ∧
        (∀ t ∈ Ioo a b \ (F_ε : Set ℝ),
          HasDerivAt x_ε (A t (x_ε t) + B t (u_star t +
            ε • (Icc (t₀ - δ) (t₀ + δ)).indicator (fun s ↦ u - u_star s) t)) t) ∧
        IntervalIntegrable (fun t ↦ du_L t (u - u_star t)) volume (t₀ - δ) (t₀ + δ) ∧
        0 ≤ (∫ t in a..b, inner ℝ (g_x t) (ε⁻¹ • (x_ε t - x_star t))) +
            (∫ t in (t₀ - δ)..(t₀ + δ), du_L t (u - u_star t)) +
            inner ℝ g_f (ε⁻¹ • (x_ε b - x_star b))) :
    0 ≤ du_L t₀ (u - u_star t₀) + inner ℝ (p t₀) (B t₀ (u - u_star t₀)) := by
  classical
  obtain ⟨hx_star_a, hx_star_cont, hu_star_mem, hf_star_int, -, F_star, hdx_star⟩ :=
    isPiecewiseAdmissibleProcess_iff.mp hadm_star
  let ψ : ℝ → ℝ := fun t ↦ du_L t (u - u_star t) + inner ℝ (p t) (B t (u - u_star t))
  change 0 ≤ ψ t₀
  by_contra hneg
  push Not at hneg
  have hhalf : ψ t₀ < ψ t₀ / 2 := by linarith
  have hev : ∀ᶠ t in nhds t₀, ψ t < ψ t₀ / 2 := hcont_t₀.eventually (gt_mem_nhds hhalf)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and (isOpen_Ioo.mem_nhds ht₀))
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hsub_ball : Icc (t₀ - δ) (t₀ + δ) ⊆ Metric.ball t₀ r := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [δ] at ht; linarith [ht.1, hr], by dsimp [δ] at ht; linarith [ht.2, hr]⟩
  have hsub_Ioo : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo a b := fun t ht ↦ (hball t (hsub_ball ht)).2
  have hneedle_mem : ∀ t ∈ Icc a b, ∀ ε ∈ Ioo (0 : ℝ) 1,
      u_star t + ε • (Icc (t₀ - δ) (t₀ + δ)).indicator (fun s ↦ u - u_star s) t ∈ Ω := by
    intro t ht ε hε
    by_cases htS : t ∈ Icc (t₀ - δ) (t₀ + δ)
    · rw [indicator_of_mem htS, show u_star t + ε • (u - u_star t) =
        (1 - ε) • u_star t + ε • u by module]
      exact hΩ (hu_star_mem t ht) hu (sub_nonneg.mpr hε.2.le) hε.1.le (sub_add_cancel 1 ε)
    · rw [indicator_of_notMem htS, smul_zero, add_zero]; exact hu_star_mem t ht
  obtain ⟨ε, hε, x_ε, F_ε, hx_ε_a, hx_ε_cont, hf_ε_int, hdx_ε, hdu_int, hdir_nonneg⟩ :=
    hneedle δ hδ hsub_Ioo hneedle_mem
  let S : Set ℝ := Icc (t₀ - δ) (t₀ + δ)
  let δu : ℝ → U := S.indicator (fun s ↦ u - u_star s)
  obtain ⟨hBδu_int, hadj_id⟩ := normalized_variation_adjoint_identity hab hε.1.ne' hA_cont
    hx_star_a hx_star_cont hf_star_int hdx_star hx_ε_a hx_ε_cont hf_ε_int hdx_ε
    hgx_cont hp_deriv hp_term
  have ha_lo : a ≤ t₀ - δ := (hsub_Ioo ⟨le_rfl, by linarith⟩).1.le
  have hlo_hi : t₀ - δ ≤ t₀ + δ := by linarith
  have hhi_b : t₀ + δ ≤ b := (hsub_Ioo ⟨by linarith, le_rfl⟩).2.le
  have hp_cont : ContinuousOn p (Icc a b) :=
    fun t ht ↦ (hp_deriv t ht).continuousAt.continuousWithinAt
  have hint_pB : IntervalIntegrable (fun t ↦ inner ℝ (p t) (B t (δu t))) volume a b :=
    intervalIntegrable_inner_continuousOn_left hab hp_cont hBδu_int
  have hsub1 : uIcc a (t₀ - δ) ⊆ uIcc a b := by
    rw [uIcc_of_le ha_lo, uIcc_of_le hab]; exact Icc_subset_Icc_right (hlo_hi.trans hhi_b)
  have hsub2 : uIcc (t₀ - δ) (t₀ + δ) ⊆ uIcc a b := by
    rw [uIcc_of_le hlo_hi, uIcc_of_le hab]; exact hsub_Ioo.trans Ioo_subset_Icc_self
  have hsub3 : uIcc (t₀ + δ) b ⊆ uIcc a b := by
    rw [uIcc_of_le hhi_b, uIcc_of_le hab]; exact Icc_subset_Icc_left (ha_lo.trans hlo_hi)
  have hsub12 : uIcc a (t₀ + δ) ⊆ uIcc a b := by
    rw [uIcc_of_le (ha_lo.trans hlo_hi), uIcc_of_le hab]; exact Icc_subset_Icc_right hhi_b
  have hsplit_int : ∫ t in a..b, inner ℝ (p t) (B t (δu t)) =
      (∫ t in a..(t₀ - δ), inner ℝ (p t) (B t (δu t))) +
      (∫ t in (t₀ - δ)..(t₀ + δ), inner ℝ (p t) (B t (δu t))) +
      (∫ t in (t₀ + δ)..b, inner ℝ (p t) (B t (δu t))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_pB.mono_set hsub12) (hint_pB.mono_set hsub3),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_pB.mono_set hsub1) (hint_pB.mono_set hsub2)]
  have hzero_left : ∫ t in a..(t₀ - δ), inner ℝ (p t) (B t (δu t)) = 0 := by
    have hcongr : ∫ t in a..(t₀ - δ), inner ℝ (p t) (B t (δu t)) = ∫ _ in a..(t₀ - δ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ t₀ - δ := by simp [ae_iff]
      filter_upwards [hne] with t ht ht_mem
      rw [uIoc_of_le ha_lo] at ht_mem
      have hnotS : t ∉ S := fun hS ↦ not_le_of_gt (ht_mem.2.lt_of_ne ht) hS.1
      simp [δu, indicator_of_notMem hnotS]
    rw [hcongr, intervalIntegral.integral_zero]
  have hzero_right : ∫ t in (t₀ + δ)..b, inner ℝ (p t) (B t (δu t)) = 0 := by
    have hcongr : ∫ t in (t₀ + δ)..b, inner ℝ (p t) (B t (δu t)) = ∫ _ in (t₀ + δ)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht_mem
      rw [uIoc_of_le hhi_b] at ht_mem
      have hnotS : t ∉ S := fun hS ↦ not_le_of_gt ht_mem.1 hS.2
      simp [δu, indicator_of_notMem hnotS]
    rw [hcongr, intervalIntegral.integral_zero]
  have hmid_eq : ∫ t in (t₀ - δ)..(t₀ + δ), inner ℝ (p t) (B t (δu t)) =
      ∫ t in (t₀ - δ)..(t₀ + δ), inner ℝ (p t) (B t (u - u_star t)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hlo_hi] at ht
    simp [δu, S, indicator_of_mem ht]
  have hint_mid_pB : IntervalIntegrable (fun t ↦ inner ℝ (p t) (B t (u - u_star t)))
      volume (t₀ - δ) (t₀ + δ) := by
    refine (hint_pB.mono_set hsub2).congr fun t ht ↦ ?_
    rw [uIoc_of_le hlo_hi] at ht
    simp [δu, S, indicator_of_mem (Ioc_subset_Icc_self ht)]
  have hψ_nonneg : 0 ≤ ∫ t in (t₀ - δ)..(t₀ + δ), ψ t := by
    rw [show ψ = fun t ↦ du_L t (u - u_star t) + inner ℝ (p t) (B t (u - u_star t)) from rfl,
      intervalIntegral.integral_add hdu_int hint_mid_pB]
    have hpB_eq : ∫ t in a..b, inner ℝ (p t) (B t (δu t)) =
        ∫ t in (t₀ - δ)..(t₀ + δ), inner ℝ (p t) (B t (u - u_star t)) := by
      rw [hsplit_int, hzero_left, hzero_right, zero_add, add_zero, hmid_eq]
    linarith [hadj_id, hpB_eq, hdir_nonneg]
  have hle : ∫ t in (t₀ - δ)..(t₀ + δ), ψ t ≤ ∫ t in (t₀ - δ)..(t₀ + δ), (ψ t₀ / 2) :=
    intervalIntegral.integral_mono_on hlo_hi (hdu_int.add hint_mid_pB) intervalIntegrable_const
      fun t ht ↦ (hball t (hsub_ball ht)).1.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith [mul_neg_of_pos_of_neg (by linarith : 0 < t₀ + δ - (t₀ - δ))
    (by linarith : ψ t₀ / 2 < 0)]

/-- Hilbert-control specialization of
`Dynamics.pointwise_variational_inequality_of_localized_perturbation` writing the control term via
`inner ℝ ((B t₀).adjoint (p t₀)) (u - u_star t₀)`. -/
theorem pointwise_variational_inequality_of_localized_perturbation_hilbert
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {Ω : Set U} (hΩ : Convex ℝ Ω)
    {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Ioo a b) {x₀ : H}
    {A : ℝ → (H →L[ℝ] H)} {B : ℝ → (U →L[ℝ] H)}
    (hA_cont : ContinuousOn A (Icc a b))
    {L : ℝ → H → U → ℝ}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess (fun t x v ↦ A t x + B t v) L Ω a b x₀ x_star u_star)
    {g_x p : ℝ → H} {g_f : H}
    (hgx_cont : ContinuousOn g_x (Icc a b))
    (hp_deriv : ∀ t ∈ Icc a b, HasDerivAt p (-((A t).adjoint (p t)) - g_x t) t)
    (hp_term : p b = g_f)
    {du_L : ℝ → (U →L[ℝ] ℝ)} {u : U} (hu : u ∈ Ω)
    (hcont_t₀ : ContinuousAt
      (fun t ↦ du_L t (u - u_star t) + inner ℝ ((B t).adjoint (p t)) (u - u_star t)) t₀)
    (hneedle : ∀ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo a b →
      (∀ t ∈ Icc a b, ∀ ε ∈ Ioo (0 : ℝ) 1,
        u_star t + ε • (Icc (t₀ - δ) (t₀ + δ)).indicator (fun s ↦ u - u_star s) t ∈ Ω) →
      ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ (x_ε : ℝ → H) (F_ε : Finset ℝ),
        x_ε a = x₀ ∧ ContinuousOn x_ε (Icc a b) ∧
        IntervalIntegrable (fun t ↦ A t (x_ε t) + B t (u_star t +
          ε • (Icc (t₀ - δ) (t₀ + δ)).indicator (fun s ↦ u - u_star s) t)) volume a b ∧
        (∀ t ∈ Ioo a b \ (F_ε : Set ℝ),
          HasDerivAt x_ε (A t (x_ε t) + B t (u_star t +
            ε • (Icc (t₀ - δ) (t₀ + δ)).indicator (fun s ↦ u - u_star s) t)) t) ∧
        IntervalIntegrable (fun t ↦ du_L t (u - u_star t)) volume (t₀ - δ) (t₀ + δ) ∧
        0 ≤ (∫ t in a..b, inner ℝ (g_x t) (ε⁻¹ • (x_ε t - x_star t))) +
            (∫ t in (t₀ - δ)..(t₀ + δ), du_L t (u - u_star t)) +
            inner ℝ g_f (ε⁻¹ • (x_ε b - x_star b))) :
    0 ≤ du_L t₀ (u - u_star t₀) + inner ℝ ((B t₀).adjoint (p t₀)) (u - u_star t₀) := by
  rw [ContinuousLinearMap.adjoint_inner_left]
  refine pointwise_variational_inequality_of_localized_perturbation hΩ hab ht₀ hA_cont hadm_star
    hgx_cont hp_deriv hp_term hu ?_ hneedle
  simpa only [ContinuousLinearMap.adjoint_inner_left] using hcont_t₀

end Necessity

end Dynamics
