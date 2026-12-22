/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.FaaDiBruno
public import PaperLib.Analysis.Calculus.IteratedDifferentiable
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Higher-Order Parametric Differentiation Under the Bochner Integral

Inductive higher-order differentiation under the Bochner integral sign (`iteratedDeriv`,
`IteratedDifferentiableAt`, `ContDiffOn`, and `ContDiffAt`) on a real open interval
`Set.Ioo a b` under dominated derivative bounds.

## Main declarations

* `MeasureTheory.integrable_of_iterated_param_deriv`,
  `MeasureTheory.integrable_of_iterated_param_deriv_of_integrable_at`:
  propagates Bochner integrability across `Set.Ioo a b` for all derivative orders `k ≤ n`.
* `MeasureTheory.hasDerivAt_integral_of_iterated_param_deriv`,
  `MeasureTheory.iteratedDeriv_integral_eq`,
  `MeasureTheory.iteratedDeriv_setIntegral_eq`:
  identifies `iteratedDeriv k (fun u ↦ ∫ x, F 0 u x ∂μ) t` with `∫ x, F k t x ∂μ` on
  `Set.Ioo a b`.
* `MeasureTheory.iteratedDifferentiableAt_integral_of_dominated`,
  `MeasureTheory.continuousAt_integral_of_dominated`,
  `MeasureTheory.contDiffOn_integral_of_dominated`,
  `MeasureTheory.contDiffAt_integral_of_dominated`,
  `MeasureTheory.contDiffAt_integral_of_dominated_nhds`,
  `MeasureTheory.contDiffOn_infty_integral_of_dominated`,
  `MeasureTheory.contDiffAt_infty_integral_of_dominated`:
  pointwise `IteratedDifferentiableAt` and local `ContDiffOn` / `ContDiffAt` regularity of
  parametric Bochner and set integrals.
* `MeasureTheory.iteratedDeriv_integral_comp_eq_faaDiBruno`:
  higher-order parametric differentiation for composite integrands `h (g s x) * w x`
  via Faà di Bruno's formula.
* `MeasureTheory.iteratedDeriv_integral_exp_neg_mul_weight`,
  `MeasureTheory.contDiffAt_integral_exp_neg_mul_weight`,
  `MeasureTheory.iteratedDeriv_integral_sum_exp_neg_mul_weight`,
  `MeasureTheory.contDiffAt_integral_sum_exp_neg_mul_weight`:
  Laplace-type exponential-mixture specializations for `Real.exp (-s * φ x) * w x` and finite
  sums `∑ j, Real.exp (-s * ψ j x) * w x`.
* Concrete examples and counterexamples on `ℝ`
  (`MeasureTheory.integral_pow_mul_exp_neg_mul_exp_neg_Ioi` and
  `MeasureTheory.not_differentiableWithinAt_integral_exp_neg_mul_inv_one_add_sq_zero`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Nat

namespace MeasureTheory

section OpenIntervalSmoothness

/-- Characterization of `C^n` regularity on an open real set `s` in terms of `ContinuousOn` of
`iteratedDeriv n f` and `DifferentiableOn` of `iteratedDeriv k f` for `k < n`. -/
theorem contDiffOn_nat_iff_continuousOn_iteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : ℝ → E} {s : Set ℝ} (hs : IsOpen s) :
    ContDiffOn ℝ n f s ↔
      ContinuousOn (iteratedDeriv n f) s ∧
        ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) s := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs.uniqueDiffOn]
  have hcont_iff :
      (∀ m ≤ n, ContinuousOn (iteratedDerivWithin m f s) s) ↔
        ∀ m ≤ n, ContinuousOn (iteratedDeriv m f) s := by
    refine forall₂_congr fun m _ ↦ ?_
    exact continuousOn_congr fun t ht ↦ iteratedDerivWithin_of_isOpen hs ht
  have hdiff_iff :
      (∀ m < n, DifferentiableOn ℝ (iteratedDerivWithin m f s) s) ↔
        ∀ m < n, DifferentiableOn ℝ (iteratedDeriv m f) s := by
    refine forall₂_congr fun m _ ↦ ?_
    exact differentiableOn_congr fun t ht ↦ iteratedDerivWithin_of_isOpen hs ht
  rw [hcont_iff, hdiff_iff]
  refine ⟨fun ⟨hc, hd⟩ ↦ ⟨hc n le_rfl, hd⟩, fun ⟨hcn, hd⟩ ↦ ⟨fun m hm ↦ ?_, hd⟩⟩
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact hcn
  · exact (hd m hlt).continuousOn

end OpenIntervalSmoothness

section InductiveParametricDeriv

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Propagates Bochner integrability across `Set.Ioo a b` for all derivative orders `k ≤ n` from
`AEStronglyMeasurable` and integrable uniform bounds on `Set.Ioo a b`. -/
theorem integrable_of_iterated_param_deriv
    {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k ≤ n, Integrable (bound k) μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x) :
    ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, Integrable (F k t) μ :=
  fun k hk t ht ↦
    (hbound_int k hk).mono' (hmeas k hk t ht) ((hbound k hk).mono fun _ hx ↦ hx t ht)

private lemma exists_bound_zero_of_integrable_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs₀ : s₀ ∈ Set.Ioo a b)
    {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hint₀ : Integrable (F 0 s₀) μ)
    (hbound_int : ∀ k, 1 ≤ k → k ≤ n → Integrable (bound k) μ)
    (hbound : ∀ k, 1 ≤ k → k ≤ n → ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x) :
    ∃ bound' : ℕ → α → ℝ, (∀ k ≤ n, Integrable (bound' k) μ) ∧
      (∀ k ≤ n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound' k x) := by
  refine ⟨fun k x ↦ if k = 0 then ‖F 0 s₀ x‖ + (b - a) * ‖bound 1 x‖ else bound k x,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · cases k with
    | zero =>
      simp only [↓reduceIte]
      exact hint₀.norm.add ((hbound_int 1 le_rfl hn).norm.const_mul (b - a))
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact hbound_int (m + 1) (Nat.succ_pos m) hk
  · cases k with
    | zero =>
      simp only [↓reduceIte]
      filter_upwards [hdiff 0 hn, hbound 1 le_rfl hn] with x hx_diff hx_bd t ht
      have hhas : ∀ u ∈ Set.Ioo a b, HasDerivWithinAt (F 0 · x) (F 1 u x) (Set.Ioo a b) u :=
        fun u hu ↦ (hx_diff u hu).hasDerivWithinAt
      have hbd : ∀ u ∈ Set.Ioo a b, ‖F 1 u x‖ ≤ ‖bound 1 x‖ :=
        fun u hu ↦ (hx_bd u hu).trans (le_abs_self _)
      have hmv := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le hhas hbd hs₀ ht
      have hdist : ‖t - s₀‖ ≤ b - a := by
        rw [Real.norm_eq_abs, abs_sub_le_iff]
        rcases ht with ⟨hat, htb⟩
        rcases hs₀ with ⟨has, hsb⟩
        constructor <;> linarith
      calc
        ‖F 0 t x‖ ≤ ‖F 0 s₀ x‖ + ‖F 0 t x - F 0 s₀ x‖ := norm_le_insert' (F 0 t x) (F 0 s₀ x)
        _ ≤ ‖F 0 s₀ x‖ + ‖bound 1 x‖ * ‖t - s₀‖ := add_le_add_right hmv ‖F 0 s₀ x‖
        _ ≤ ‖F 0 s₀ x‖ + ‖bound 1 x‖ * (b - a) := by
          gcongr
        _ = ‖F 0 s₀ x‖ + (b - a) * ‖bound 1 x‖ := by ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact hbound (m + 1) (Nat.succ_pos m) hk

/-- Propagates Bochner integrability across `Set.Ioo a b` for `1 ≤ n` from integrability of
`F 0 s₀` at a single basepoint `s₀ ∈ Set.Ioo a b` and uniform bounds on higher derivatives
`1 ≤ k ≤ n`. -/
theorem integrable_of_iterated_param_deriv_of_integrable_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs₀ : s₀ ∈ Set.Ioo a b)
    {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hint₀ : Integrable (F 0 s₀) μ)
    (hbound_int : ∀ k, 1 ≤ k → k ≤ n → Integrable (bound k) μ)
    (hbound : ∀ k, 1 ≤ k → k ≤ n → ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x) :
    ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, Integrable (F k t) μ := by
  obtain ⟨bound', hbd_int', hbd'⟩ :=
    exists_bound_zero_of_integrable_at hn hs₀ hdiff hint₀ hbound_int hbound
  exact integrable_of_iterated_param_deriv hmeas hbd_int' hbd'

/-- Differentiates `u ↦ ∫ x, F k u x ∂μ` under the integral sign at any `t ∈ Set.Ioo a b` for
`k < n`. -/
theorem hasDerivAt_integral_of_iterated_param_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k ≤ n, Integrable (bound k) μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    {k : ℕ} (hk : k < n) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun u ↦ ∫ x, F k u x ∂μ) (∫ x, F (k + 1) t x ∂μ) t := by
  have hnhds : Set.Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hF_meas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (F k u) μ :=
    eventually_of_mem hnhds fun u hu ↦ hmeas k hk.le u hu
  have hF_int : Integrable (F k t) μ :=
    integrable_of_iterated_param_deriv hmeas hbound_int hbound k hk.le t ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds hF_meas hF_int
    (hmeas (k + 1) hk t ht) (hbound (k + 1) hk) (hbound_int (k + 1) hk) (hdiff k hk)).2

/-- Expresses the `k`-th iterated derivative `iteratedDeriv k (fun u ↦ ∫ x, F 0 u x ∂μ) t` at
any `t ∈ Set.Ioo a b` (`k ≤ n`) as `∫ x, F k t x ∂μ`. -/
theorem iteratedDeriv_integral_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k ≤ n, Integrable (bound k) μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    {k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    iteratedDeriv k (fun u ↦ ∫ x, F 0 u x ∂μ) t = ∫ x, F k t x ∂μ := by
  induction k generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun u ↦ ∫ x, F 0 u x ∂μ) =ᶠ[𝓝 t] fun u ↦ ∫ x, F m u x ∂μ :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ ih (Nat.le_of_succ_le hk) hu
    have hderiv :=
      hasDerivAt_integral_of_iterated_param_deriv hdiff hmeas hbound_int hbound hk ht
    exact (hderiv.congr_of_eventuallyEq hev).deriv

private lemma differentiableAt_iteratedDeriv_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k ≤ n, Integrable (bound k) μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    {k : ℕ} (hk : k < n) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    DifferentiableAt ℝ (iteratedDeriv k (fun u ↦ ∫ x, F 0 u x ∂μ)) t := by
  have hev : iteratedDeriv k (fun u ↦ ∫ x, F 0 u x ∂μ) =ᶠ[𝓝 t] fun u ↦ ∫ x, F k u x ∂μ :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦
      iteratedDeriv_integral_eq hdiff hmeas hbound_int hbound hk.le hu
  exact ((hasDerivAt_integral_of_iterated_param_deriv hdiff hmeas hbound_int hbound hk
    ht).congr_of_eventuallyEq hev).differentiableAt

/-- Establishes pointwise `n`-th order differentiability `IteratedDifferentiableAt ℝ n` of
`u ↦ ∫ x, F 0 u x ∂μ` at every point `t ∈ Set.Ioo a b`. -/
theorem iteratedDifferentiableAt_integral_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k ≤ n, Integrable (bound k) μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    IteratedDifferentiableAt ℝ n (fun u ↦ ∫ x, F 0 u x ∂μ) t := by
  rw [iteratedDifferentiableAt_iff_iteratedDeriv]
  refine ⟨fun k hk ↦ eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ ?_,
    fun k hk ↦ differentiableAt_iteratedDeriv_integral hdiff hmeas hbound_int hbound hk ht⟩
  exact differentiableAt_iteratedDeriv_integral hdiff hmeas hbound_int hbound (by omega) hu

/-- Continuity of `u ↦ ∫ x, F n u x ∂μ` at `t₀ ∈ Set.Ioo a b` when `F n · x` is continuous at
`t₀` for `μ`-a.e. `x` and dominated on `Set.Ioo a b`. -/
theorem continuousAt_integral_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k ≤ n, Integrable (bound k) μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hcont : ∀ᵐ x ∂μ, ContinuousAt (fun u ↦ F n u x) t₀) :
    ContinuousAt (fun u ↦ ∫ x, F n u x ∂μ) t₀ := by
  have hnhds : Set.Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  refine MeasureTheory.continuousAt_of_dominated (bound := bound n) ?_ ?_ (hbound_int n le_rfl)
    hcont
  · exact eventually_of_mem hnhds fun u hu ↦ hmeas n le_rfl u hu
  · exact eventually_of_mem hnhds fun u hu ↦ (hbound n le_rfl).mono fun _ hx ↦ hx u hu

/-- Local `C^n` regularity `ContDiffOn ℝ n` on `Set.Ioo a b` for `u ↦ ∫ x, F 0 u x ∂μ` when
`F n · x` is continuous on `Set.Ioo a b` for `μ`-a.e. `x`. -/
theorem contDiffOn_integral_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k ≤ n, Integrable (bound k) μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    (hcont : ∀ t ∈ Set.Ioo a b, ∀ᵐ x ∂μ, ContinuousAt (fun u ↦ F n u x) t) :
    ContDiffOn ℝ n (fun u ↦ ∫ x, F 0 u x ∂μ) (Set.Ioo a b) := by
  rw [contDiffOn_nat_iff_continuousOn_iteratedDeriv isOpen_Ioo]
  refine ⟨fun t ht ↦ ContinuousAt.continuousWithinAt ?_,
    fun k hk t ht ↦ (differentiableAt_iteratedDeriv_integral hdiff hmeas hbound_int hbound hk
      ht).differentiableWithinAt⟩
  have hev : iteratedDeriv n (fun u ↦ ∫ x, F 0 u x ∂μ) =ᶠ[𝓝 t] fun u ↦ ∫ x, F n u x ∂μ :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦
      iteratedDeriv_integral_eq hdiff hmeas hbound_int hbound le_rfl hu
  exact (continuousAt_integral_of_dominated hmeas hbound_int hbound ht
    (hcont t ht)).congr_of_eventuallyEq hev

/-- Pointwise `C^n` regularity `ContDiffAt ℝ n` at `t₀ ∈ Set.Ioo a b` for `u ↦ ∫ x, F 0 u x ∂μ`
when `F n · x` is continuous on `Set.Ioo a b` for `μ`-a.e. `x`. -/
theorem contDiffAt_integral_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k ≤ n, Integrable (bound k) μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hcont : ∀ t ∈ Set.Ioo a b, ∀ᵐ x ∂μ, ContinuousAt (fun u ↦ F n u x) t) :
    ContDiffAt ℝ n (fun u ↦ ∫ x, F 0 u x ∂μ) t₀ :=
  (contDiffOn_integral_of_dominated hdiff hmeas hbound_int hbound hcont).contDiffAt
    (isOpen_Ioo.mem_nhds ht₀)

/-- Pointwise `C^n` regularity `ContDiffAt ℝ n` at `t₀ ∈ Set.Ioo a b` when `F n · x` is
continuous on some neighborhood of `t₀`. -/
theorem contDiffAt_integral_of_dominated_nhds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k ≤ n, Integrable (bound k) μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hcont : ∃ u ∈ 𝓝 t₀, ∀ t ∈ u, ∀ᵐ x ∂μ, ContinuousAt (fun v ↦ F n v x) t) :
    ContDiffAt ℝ n (fun u ↦ ∫ x, F 0 u x ∂μ) t₀ := by
  rcases hcont with ⟨u, hu, hcont_u⟩
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hu (isOpen_Ioo.mem_nhds ht₀))
  rw [Real.ball_eq_Ioo] at hr_sub
  have ht₀' : t₀ ∈ Set.Ioo (t₀ - r) (t₀ + r) :=
    ⟨sub_lt_self t₀ hr_pos, lt_add_of_pos_right t₀ hr_pos⟩
  refine contDiffAt_integral_of_dominated
    (fun k hk ↦ (hdiff k hk).mono fun x hx t ht ↦ hx t (hr_sub ht).2)
    (fun k hk t ht ↦ hmeas k hk t (hr_sub ht).2)
    hbound_int
    (fun k hk ↦ (hbound k hk).mono fun x hx t ht ↦ hx t (hr_sub ht).2)
    ht₀'
    (fun t ht ↦ hcont_u t (hr_sub ht).1)

/-- Smoothness `ContDiffOn ℝ ∞` on `Set.Ioo a b` when dominated derivative hypotheses hold for
every order `k : ℕ`. -/
theorem contDiffOn_infty_integral_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k : ℕ, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k : ℕ, Integrable (bound k) μ)
    (hbound : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x) :
    ContDiffOn ℝ ∞ (fun u ↦ ∫ x, F 0 u x ∂μ) (Set.Ioo a b) := by
  rw [contDiffOn_infty]
  intro n
  refine contDiffOn_integral_of_dominated (fun k _ ↦ hdiff k) (fun k _ ↦ hmeas k)
    (fun k _ ↦ hbound_int k) (fun k _ ↦ hbound k) fun t ht ↦ ?_
  exact (hdiff n).mono fun x hx ↦ (hx t ht).continuousAt

/-- Pointwise smoothness `ContDiffAt ℝ ∞` at `t₀ ∈ Set.Ioo a b` when dominated derivative
hypotheses hold for every order `k : ℕ`. -/
theorem contDiffAt_infty_integral_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k : ℕ, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hbound_int : ∀ k : ℕ, Integrable (bound k) μ)
    (hbound : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    (ht₀ : t₀ ∈ Set.Ioo a b) :
    ContDiffAt ℝ ∞ (fun u ↦ ∫ x, F 0 u x ∂μ) t₀ :=
  (contDiffOn_infty_integral_of_dominated hdiff hmeas hbound_int hbound).contDiffAt
    (isOpen_Ioo.mem_nhds ht₀)

/-- Basepoint-`s₀` version of `iteratedDeriv_integral_eq` for `1 ≤ n`. -/
theorem iteratedDeriv_integral_eq_of_integrable_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs₀ : s₀ ∈ Set.Ioo a b)
    {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hint₀ : Integrable (F 0 s₀) μ)
    (hbound_int : ∀ k, 1 ≤ k → k ≤ n → Integrable (bound k) μ)
    (hbound : ∀ k, 1 ≤ k → k ≤ n → ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    {k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    iteratedDeriv k (fun u ↦ ∫ x, F 0 u x ∂μ) t = ∫ x, F k t x ∂μ := by
  obtain ⟨bound', hbd_int', hbd'⟩ :=
    exists_bound_zero_of_integrable_at hn hs₀ hdiff hint₀ hbound_int hbound
  exact iteratedDeriv_integral_eq hdiff hmeas hbd_int' hbd' hk ht

/-- Basepoint-`s₀` version of `contDiffAt_integral_of_dominated` for `1 ≤ n`. -/
theorem contDiffAt_integral_of_dominated_of_integrable_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s₀ t₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs₀ : s₀ ∈ Set.Ioo a b)
    {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) μ)
    (hint₀ : Integrable (F 0 s₀) μ)
    (hbound_int : ∀ k, 1 ≤ k → k ≤ n → Integrable (bound k) μ)
    (hbound : ∀ k, 1 ≤ k → k ≤ n → ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hcont : ∀ t ∈ Set.Ioo a b, ∀ᵐ x ∂μ, ContinuousAt (fun u ↦ F n u x) t) :
    ContDiffAt ℝ n (fun u ↦ ∫ x, F 0 u x ∂μ) t₀ := by
  obtain ⟨bound', hbd_int', hbd'⟩ :=
    exists_bound_zero_of_integrable_at hn hs₀ hdiff hint₀ hbound_int hbound
  exact contDiffAt_integral_of_dominated hdiff hmeas hbd_int' hbd' ht₀ hcont

/-- Set-integral specialization of `iteratedDeriv_integral_eq`. -/
theorem iteratedDeriv_setIntegral_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set α} {a b : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂(μ.restrict s), ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) (μ.restrict s))
    (hbound_int : ∀ k ≤ n, IntegrableOn (bound k) s μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂(μ.restrict s), ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    {k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    iteratedDeriv k (fun u ↦ ∫ x in s, F 0 u x ∂μ) t = ∫ x in s, F k t x ∂μ :=
  iteratedDeriv_integral_eq hdiff hmeas hbound_int hbound hk ht

/-- Set-integral specialization of `contDiffAt_integral_of_dominated`. -/
theorem contDiffAt_setIntegral_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set α} {a b t₀ : ℝ} {n : ℕ} {F : ℕ → ℝ → α → E} {bound : ℕ → α → ℝ}
    (hdiff : ∀ k < n, ∀ᵐ x ∂(μ.restrict s), ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t)
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b, AEStronglyMeasurable (F k t) (μ.restrict s))
    (hbound_int : ∀ k ≤ n, IntegrableOn (bound k) s μ)
    (hbound : ∀ k ≤ n, ∀ᵐ x ∂(μ.restrict s), ∀ t ∈ Set.Ioo a b, ‖F k t x‖ ≤ bound k x)
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hcont : ∀ t ∈ Set.Ioo a b, ∀ᵐ x ∂(μ.restrict s), ContinuousAt (fun u ↦ F n u x) t) :
    ContDiffAt ℝ n (fun u ↦ ∫ x in s, F 0 u x ∂μ) t₀ :=
  contDiffAt_integral_of_dominated hdiff hmeas hbound_int hbound ht₀ hcont

end InductiveParametricDeriv

section CompositeFaaDiBruno

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Higher-order parametric differentiation under the integral sign for composite integrands
`u ↦ ∫ x, h (g u x) * w x ∂μ`, expanding the `k`-th derivative via Faà di Bruno's formula and
deriving uniform domination from `Analysis.norm_iteratedDeriv_comp_le`. -/
theorem iteratedDeriv_integral_comp_eq_faaDiBruno
    {a b s₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs₀ : s₀ ∈ Set.Ioo a b)
    {h : ℝ → ℝ} {g : ℝ → α → ℝ} {w M_h M_g : α → ℝ}
    (hh : ContDiff ℝ (n + 1 : ℕ) h)
    (hg : ∀ᵐ x ∂μ, ContDiff ℝ (n + 1 : ℕ) (fun u ↦ g u x))
    (hmeas : ∀ k ≤ n, ∀ t ∈ Set.Ioo a b,
      AEStronglyMeasurable (fun x ↦ iteratedDeriv k (fun u ↦ h (g u x)) t * w x) μ)
    (hint₀ : Integrable (fun x ↦ h (g s₀ x) * w x) μ)
    (hM_int : ∀ k, 1 ≤ k → k ≤ n →
      Integrable (fun x ↦ ‖w x‖ * ∑ ℓ ∈ Analysis.faaDiBrunoPartitions k,
        (Analysis.faaDiBrunoCoeff k ℓ : ℝ) * M_h x * M_g x ^ Analysis.faaDiBrunoOrder k ℓ) μ)
    (hM_h : ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ∀ j, 1 ≤ j → j ≤ n →
      ‖iteratedDeriv j h (g t x)‖ ≤ M_h x)
    (hM_g : ∀ᵐ x ∂μ, ∀ t ∈ Set.Ioo a b, ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedDeriv i (fun u ↦ g u x) t‖ ≤ M_g x)
    {k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    iteratedDeriv k (fun u ↦ ∫ x, h (g u x) * w x ∂μ) t =
      ∫ x, (∑ ℓ ∈ Analysis.faaDiBrunoPartitions k,
        (Analysis.faaDiBrunoCoeff k ℓ : ℝ) *
          iteratedDeriv (Analysis.faaDiBrunoOrder k ℓ) h (g t x) *
          ∏ y ∈ (Finset.Icc 1 k).attach,
            iteratedDeriv y.val (fun u ↦ g u x) t ^
              ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩) * w x ∂μ := by
  let F : ℕ → ℝ → α → ℝ := fun k u x ↦ iteratedDeriv k (fun v ↦ h (g v x)) u * w x
  let bound : ℕ → α → ℝ := fun k x ↦ ‖w x‖ * ∑ ℓ ∈ Analysis.faaDiBrunoPartitions k,
    (Analysis.faaDiBrunoCoeff k ℓ : ℝ) * M_h x * M_g x ^ Analysis.faaDiBrunoOrder k ℓ
  have hdiff : ∀ m < n, ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo a b,
      HasDerivAt (fun v ↦ F m v x) (F (m + 1) u x) u := by
    intro m hm
    filter_upwards [hg] with x hgx u _
    have hcomp : ContDiff ℝ (n + 1 : ℕ) (fun v ↦ h (g v x)) := hh.comp hgx
    have hdiff_m : Differentiable ℝ (iteratedDeriv m (fun v ↦ h (g v x))) :=
      hcomp.differentiable_iteratedDeriv m (by exact_mod_cast (by omega : m < n + 1))
    have hhas : HasDerivAt (iteratedDeriv m (fun v ↦ h (g v x)))
        (iteratedDeriv (m + 1) (fun v ↦ h (g v x)) u) u := by
      rw [iteratedDeriv_succ]
      exact (hdiff_m u).hasDerivAt
    exact hhas.mul_const (w x)
  have hbd : ∀ m, 1 ≤ m → m ≤ n → ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo a b, ‖F m u x‖ ≤ bound m x := by
    intro m hm1 hmn
    filter_upwards [hg, hM_h, hM_g] with x hgx hx_h hx_g u hu
    have hh_m : ContDiff ℝ m h := hh.of_le (by exact_mod_cast (by omega : m ≤ n + 1))
    have hg_m : ContDiff ℝ m (fun v ↦ g v x) :=
      hgx.of_le (by exact_mod_cast (by omega : m ≤ n + 1))
    have hcomp_bd := Analysis.norm_iteratedDeriv_comp_le hm1 hh_m hg_m u
      (fun j hj1 hjm ↦ hx_h u hu j hj1 (hjm.trans hmn))
      (fun i hi1 him ↦ hx_g u hu i hi1 (him.trans hmn))
    dsimp [F, bound]
    dsimp only [Function.comp_def] at hcomp_bd
    rw [Real.norm_eq_abs] at hcomp_bd
    rw [abs_mul, mul_comm _ |w x|]
    exact mul_le_mul_of_nonneg_left hcomp_bd (abs_nonneg _)
  have hint₀' : Integrable (F 0 s₀) μ := by
    simpa [F] using hint₀
  have hmain :=
    iteratedDeriv_integral_eq_of_integrable_at hn hs₀ hdiff hmeas hint₀' hM_int hbd hk ht
  simp only [F, iteratedDeriv_zero] at hmain
  rw [hmain]
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hgx
  have hh_k : ContDiff ℝ k h := hh.of_le (by exact_mod_cast (by omega : k ≤ n + 1))
  have hg_k : ContDiff ℝ k (fun v ↦ g v x) := hgx.of_le (by exact_mod_cast (by omega : k ≤ n + 1))
  congr 1
  exact Analysis.iteratedDeriv_comp_eq_faaDiBruno hh_k hg_k t

end CompositeFaaDiBruno

section ExponentialMixture

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma hasDerivAt_neg_pow_mul_exp (phase : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (-phase) ^ k * Real.exp (-u * phase))
      ((-phase) ^ (k + 1) * Real.exp (-s * phase)) s := by
  have hlin : HasDerivAt (fun u : ℝ ↦ -u * phase) (-phase) s := by
    simpa using (hasDerivAt_id s).neg.mul_const phase
  refine (hlin.exp.const_mul ((-phase) ^ k)).congr_deriv ?_
  rw [pow_succ]
  ring

private lemma norm_neg_pow_mul_exp_mul_le {a b s phase wx : ℝ} {k n : ℕ}
    (hphase : 0 ≤ phase) (hk : k ≤ n) (hs : s ∈ Set.Ioo a b) :
    ‖(-phase) ^ k * Real.exp (-s * phase) * wx‖ ≤
      ‖wx‖ * (1 + |phase|) ^ n * Real.exp (-a * phase) := by
  have hexp_le : Real.exp (-s * phase) ≤ Real.exp (-a * phase) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hs.1]) hphase)
  have hpow_le : |phase| ^ k ≤ (1 + |phase|) ^ n := by
    have h1 : |phase| ≤ 1 + |phase| := le_add_of_nonneg_left zero_le_one
    have h2 : 1 ≤ 1 + |phase| := le_add_of_nonneg_right (abs_nonneg phase)
    exact (pow_le_pow_left₀ (abs_nonneg phase) h1 k).trans (pow_le_pow_right₀ h2 hk)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    ‖phase‖ ^ k * Real.exp (-s * phase) * ‖wx‖
        = ‖wx‖ * (|phase| ^ k * Real.exp (-s * phase)) := by
          rw [Real.norm_eq_abs]
          ring
    _ ≤ ‖wx‖ * ((1 + |phase|) ^ n * Real.exp (-a * phase)) := by
          gcongr
    _ = ‖wx‖ * (1 + |phase|) ^ n * Real.exp (-a * phase) := by ring

/-- Higher-order differentiation under the integral sign for Laplace-type exponential mixtures
`u ↦ ∫ x, Real.exp (-u * rate x) * weight x ∂μ` on `Set.Ioo a b`. -/
theorem iteratedDeriv_integral_exp_neg_mul_weight
    {a b : ℝ} {n : ℕ} (rate weight : α → ℝ)
    (hrate_meas : AEStronglyMeasurable rate μ) (hweight_meas : AEStronglyMeasurable weight μ)
    (hrate_nonneg : ∀ᵐ x ∂μ, 0 ≤ rate x)
    (hint : Integrable (fun x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)) μ)
    {k : ℕ} (hk : k ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    iteratedDeriv k (fun u ↦ ∫ x, Real.exp (-u * rate x) * weight x ∂μ) s =
      (-1 : ℝ) ^ k * ∫ x, rate x ^ k * Real.exp (-s * rate x) * weight x ∂μ := by
  let F : ℕ → ℝ → α → ℝ := fun m u x ↦ (-rate x) ^ m * Real.exp (-u * rate x) * weight x
  let bound : ℕ → α → ℝ := fun _ x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)
  have hdiff : ∀ m < n, ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo a b,
      HasDerivAt (fun v ↦ F m v x) (F (m + 1) u x) u :=
    fun m _ ↦ ae_of_all μ fun x u _ ↦
      (hasDerivAt_neg_pow_mul_exp (rate x) m u).mul_const (weight x)
  have hmeas : ∀ m ≤ n, ∀ u ∈ Set.Ioo a b, AEStronglyMeasurable (F m u) μ := by
    intro m _ u _
    have hexp : AEStronglyMeasurable (fun x ↦ Real.exp (-u * rate x)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable (hrate_meas.const_mul (-u))
    exact ((hrate_meas.neg.pow m).mul hexp).mul hweight_meas
  have hbd : ∀ m ≤ n, ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo a b, ‖F m u x‖ ≤ bound m x :=
    fun m hm ↦ hrate_nonneg.mono fun x hx u hu ↦ norm_neg_pow_mul_exp_mul_le hx hm hu
  have hmain := iteratedDeriv_integral_eq hdiff hmeas (fun _ _ ↦ hint) hbd hk hs
  have hzero : (fun u ↦ ∫ x, F 0 u x ∂μ) = fun u ↦ ∫ x, Real.exp (-u * rate x) * weight x ∂μ := by
    ext u
    simp [F]
  rw [hzero] at hmain
  rw [hmain, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp [F]
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

/-- Local `C^n` regularity `ContDiffOn ℝ n` on `Set.Ioo a b` for Laplace-type exponential mixtures
`u ↦ ∫ x, Real.exp (-u * rate x) * weight x ∂μ`. -/
theorem contDiffOn_integral_exp_neg_mul_weight
    {a b : ℝ} {n : ℕ} (rate weight : α → ℝ)
    (hrate_meas : AEStronglyMeasurable rate μ) (hweight_meas : AEStronglyMeasurable weight μ)
    (hrate_nonneg : ∀ᵐ x ∂μ, 0 ≤ rate x)
    (hint : Integrable (fun x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)) μ) :
    ContDiffOn ℝ n (fun u ↦ ∫ x, Real.exp (-u * rate x) * weight x ∂μ) (Set.Ioo a b) := by
  let F : ℕ → ℝ → α → ℝ := fun m u x ↦ (-rate x) ^ m * Real.exp (-u * rate x) * weight x
  let bound : ℕ → α → ℝ := fun _ x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)
  have hdiff : ∀ m < n, ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo a b,
      HasDerivAt (fun v ↦ F m v x) (F (m + 1) u x) u :=
    fun m _ ↦ ae_of_all μ fun x u _ ↦
      (hasDerivAt_neg_pow_mul_exp (rate x) m u).mul_const (weight x)
  have hmeas : ∀ m ≤ n, ∀ u ∈ Set.Ioo a b, AEStronglyMeasurable (F m u) μ := by
    intro m _ u _
    have hexp : AEStronglyMeasurable (fun x ↦ Real.exp (-u * rate x)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable (hrate_meas.const_mul (-u))
    exact ((hrate_meas.neg.pow m).mul hexp).mul hweight_meas
  have hbd : ∀ m ≤ n, ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo a b, ‖F m u x‖ ≤ bound m x :=
    fun m hm ↦ hrate_nonneg.mono fun x hx u hu ↦ norm_neg_pow_mul_exp_mul_le hx hm hu
  have hcont : ∀ t ∈ Set.Ioo a b, ∀ᵐ x ∂μ, ContinuousAt (fun u ↦ F n u x) t :=
    fun t _ ↦ ae_of_all μ fun x ↦
      (hasDerivAt_neg_pow_mul_exp (rate x) n t).continuousAt.mul_const (weight x)
  have hmain := contDiffOn_integral_of_dominated hdiff hmeas (fun _ _ ↦ hint) hbd hcont
  simpa [F] using hmain

/-- Pointwise `C^n` regularity `ContDiffAt ℝ n` at `s ∈ Set.Ioo a b` for Laplace-type exponential
mixtures `u ↦ ∫ x, Real.exp (-u * rate x) * weight x ∂μ`. -/
theorem contDiffAt_integral_exp_neg_mul_weight
    {a b : ℝ} {n : ℕ} (rate weight : α → ℝ)
    (hrate_meas : AEStronglyMeasurable rate μ) (hweight_meas : AEStronglyMeasurable weight μ)
    (hrate_nonneg : ∀ᵐ x ∂μ, 0 ≤ rate x)
    (hint : Integrable (fun x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)) μ)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    ContDiffAt ℝ n (fun u ↦ ∫ x, Real.exp (-u * rate x) * weight x ∂μ) s :=
  (contDiffOn_integral_exp_neg_mul_weight rate weight hrate_meas hweight_meas hrate_nonneg
    hint).contDiffAt (isOpen_Ioo.mem_nhds hs)

/-- Set-integral specialization of `iteratedDeriv_integral_exp_neg_mul_weight`. -/
theorem iteratedDeriv_setIntegral_exp_neg_mul_weight
    {A : Set α} {a b : ℝ} {n : ℕ} (rate weight : α → ℝ)
    (hrate_meas : AEStronglyMeasurable rate (μ.restrict A))
    (hweight_meas : AEStronglyMeasurable weight (μ.restrict A))
    (hrate_nonneg : ∀ᵐ x ∂(μ.restrict A), 0 ≤ rate x)
    (hint : IntegrableOn (fun x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)) A μ)
    {k : ℕ} (hk : k ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    iteratedDeriv k (fun u ↦ ∫ x in A, Real.exp (-u * rate x) * weight x ∂μ) s =
      (-1 : ℝ) ^ k * ∫ x in A, rate x ^ k * Real.exp (-s * rate x) * weight x ∂μ :=
  iteratedDeriv_integral_exp_neg_mul_weight rate weight hrate_meas hweight_meas hrate_nonneg
    hint hk hs

/-- Set-integral specialization of `contDiffAt_integral_exp_neg_mul_weight`. -/
theorem contDiffAt_setIntegral_exp_neg_mul_weight
    {A : Set α} {a b : ℝ} {n : ℕ} (rate weight : α → ℝ)
    (hrate_meas : AEStronglyMeasurable rate (μ.restrict A))
    (hweight_meas : AEStronglyMeasurable weight (μ.restrict A))
    (hrate_nonneg : ∀ᵐ x ∂(μ.restrict A), 0 ≤ rate x)
    (hint : IntegrableOn (fun x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)) A μ)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    ContDiffAt ℝ n (fun u ↦ ∫ x in A, Real.exp (-u * rate x) * weight x ∂μ) s :=
  contDiffAt_integral_exp_neg_mul_weight rate weight hrate_meas hweight_meas hrate_nonneg hint hs

private lemma integrable_exp_neg_mul_weight_of_mem_Ioo
    {a b u : ℝ} {n : ℕ} (rate weight : α → ℝ)
    (hrate_meas : AEStronglyMeasurable rate μ) (hweight_meas : AEStronglyMeasurable weight μ)
    (hrate_nonneg : ∀ᵐ x ∂μ, 0 ≤ rate x)
    (hint : Integrable (fun x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)) μ)
    (hu : u ∈ Set.Ioo a b) :
    Integrable (fun x ↦ Real.exp (-u * rate x) * weight x) μ := by
  have hexp : AEStronglyMeasurable (fun x ↦ Real.exp (-u * rate x)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hrate_meas.const_mul (-u))
  refine hint.mono' (hexp.mul hweight_meas) ?_
  filter_upwards [hrate_nonneg] with x hx
  simpa using norm_neg_pow_mul_exp_mul_le (k := 0) hx (Nat.zero_le n) hu

private lemma integrable_pow_mul_exp_neg_mul_weight_of_mem_Ioo
    {a b s : ℝ} {k n : ℕ} (rate weight : α → ℝ)
    (hrate_meas : AEStronglyMeasurable rate μ) (hweight_meas : AEStronglyMeasurable weight μ)
    (hrate_nonneg : ∀ᵐ x ∂μ, 0 ≤ rate x)
    (hint : Integrable (fun x ↦ ‖weight x‖ * (1 + |rate x|) ^ n * Real.exp (-a * rate x)) μ)
    (hk : k ≤ n) (hs : s ∈ Set.Ioo a b) :
    Integrable (fun x ↦ rate x ^ k * Real.exp (-s * rate x) * weight x) μ := by
  have hexp : AEStronglyMeasurable (fun x ↦ Real.exp (-s * rate x)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hrate_meas.const_mul (-s))
  refine hint.mono' (((hrate_meas.pow k).mul hexp).mul hweight_meas) ?_
  filter_upwards [hrate_nonneg] with x hx
  have hbd := norm_neg_pow_mul_exp_mul_le (wx := weight x) hx hk hs
  simpa [norm_mul, norm_pow] using hbd

/-- Higher-order differentiation under the integral sign for finite sums of exponential mixtures
`u ↦ ∫ x, (∑ j, Real.exp (-u * ψ j x) * weight x) ∂μ`. -/
theorem iteratedDeriv_integral_sum_exp_neg_mul_weight
    {ι : Type*} [Fintype ι]
    {a b : ℝ} {n : ℕ} {ψ : ι → α → ℝ} {weight : α → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (hweight_meas : AEStronglyMeasurable weight μ)
    (hψ_nonneg : ∀ j, ∀ᵐ x ∂μ, 0 ≤ ψ j x)
    (hint : ∀ j, Integrable (fun x ↦ ‖weight x‖ * (1 + |ψ j x|) ^ n * Real.exp (-a * ψ j x)) μ)
    {k : ℕ} (hk : k ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    iteratedDeriv k (fun u ↦ ∫ x, (∑ j, Real.exp (-u * ψ j x) * weight x) ∂μ) s =
      (-1 : ℝ) ^ k * ∫ x, (∑ j, ψ j x ^ k * Real.exp (-s * ψ j x) * weight x) ∂μ := by
  have hev :
      (fun u ↦ ∫ x, (∑ j, Real.exp (-u * ψ j x) * weight x) ∂μ) =ᶠ[𝓝 s]
        fun u ↦ ∑ j, ∫ x, Real.exp (-u * ψ j x) * weight x ∂μ := by
    refine eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ ?_
    exact integral_finsetSum Finset.univ fun j _ ↦
      integrable_exp_neg_mul_weight_of_mem_Ioo (ψ j) weight (hψ_meas j) hweight_meas
        (hψ_nonneg j) (hint j) hu
  rw [hev.iteratedDeriv_eq k]
  rw [iteratedDeriv_fun_sum fun j _ ↦
    (contDiffAt_integral_exp_neg_mul_weight (ψ j) weight (hψ_meas j) hweight_meas
      (hψ_nonneg j) (hint j) hs).of_le (mod_cast hk)]
  simp_rw [fun j ↦ iteratedDeriv_integral_exp_neg_mul_weight (ψ j) weight (hψ_meas j) hweight_meas
    (hψ_nonneg j) (hint j) hk hs]
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ]
  intro j _
  exact integrable_pow_mul_exp_neg_mul_weight_of_mem_Ioo (ψ j) weight (hψ_meas j) hweight_meas
    (hψ_nonneg j) (hint j) hk hs

/-- Pointwise `C^n` regularity `ContDiffAt ℝ n` at `s ∈ Set.Ioo a b` for finite sums of
exponential mixtures `u ↦ ∫ x, (∑ j, Real.exp (-u * ψ j x) * weight x) ∂μ`. -/
theorem contDiffAt_integral_sum_exp_neg_mul_weight
    {ι : Type*} [Fintype ι]
    {a b : ℝ} {n : ℕ} {ψ : ι → α → ℝ} {weight : α → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) μ) (hweight_meas : AEStronglyMeasurable weight μ)
    (hψ_nonneg : ∀ j, ∀ᵐ x ∂μ, 0 ≤ ψ j x)
    (hint : ∀ j, Integrable (fun x ↦ ‖weight x‖ * (1 + |ψ j x|) ^ n * Real.exp (-a * ψ j x)) μ)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    ContDiffAt ℝ n (fun u ↦ ∫ x, (∑ j, Real.exp (-u * ψ j x) * weight x) ∂μ) s := by
  have hev :
      (fun u ↦ ∫ x, (∑ j, Real.exp (-u * ψ j x) * weight x) ∂μ) =ᶠ[𝓝 s]
        fun u ↦ ∑ j, ∫ x, Real.exp (-u * ψ j x) * weight x ∂μ := by
    refine eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ ?_
    exact integral_finsetSum Finset.univ fun j _ ↦
      integrable_exp_neg_mul_weight_of_mem_Ioo (ψ j) weight (hψ_meas j) hweight_meas
        (hψ_nonneg j) (hint j) hu
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact ContDiffAt.sum fun j _ ↦
    contDiffAt_integral_exp_neg_mul_weight (ψ j) weight (hψ_meas j) hweight_meas
      (hψ_nonneg j) (hint j) hs

end ExponentialMixture

section Witnesses

private lemma one_add_pow_mul_exp_neg_integrableOn {a : ℝ} (ha : -1 < a) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ ‖Real.exp (-x)‖ * (1 + |x|) ^ n * Real.exp (-a * x))
      (Set.Ioi 0) volume := by
  have hpos : 0 < a + 1 := by linarith
  let δ : ℝ := (a + 1) / 2
  have hδ : 0 < δ := half_pos hpos
  let C : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (j ! : ℝ) * δ⁻¹ ^ j
  refine (integrableOn_exp_mul_Ioi (a := -δ) (by linarith) 0).const_mul C |>.mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  have hnonneg : 0 ≤ ‖Real.exp (-x)‖ * (1 + |x|) ^ n * Real.exp (-a * x) := by positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_nonneg hx0]
  have hpoly : (1 + x) ^ n * Real.exp (-δ * x) ≤ C := by
    rw [add_comm 1 x, add_pow x 1 n]
    simp only [one_pow, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hexp_taylor : (δ * x) ^ j / (j ! : ℝ) ≤ Real.exp (δ * x) := by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hδ.le hx0) (j + 1)
      exact (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (mul_nonneg hδ.le hx0) i)
        (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans hsum
    have hxj : x ^ j * Real.exp (-δ * x) ≤ (j ! : ℝ) * δ⁻¹ ^ j := by
      have hjpos : (0 : ℝ) < (j ! : ℝ) := by positivity
      have hmul : (δ * x) ^ j ≤ Real.exp (δ * x) * (j ! : ℝ) :=
        (div_le_iff₀ hjpos).mp hexp_taylor
      rw [mul_pow] at hmul
      have hexp_inv : Real.exp (-δ * x) = (Real.exp (δ * x))⁻¹ := by
        rw [← Real.exp_neg]
        ring_nf
      rw [hexp_inv, mul_inv_le_iff₀ (Real.exp_pos _)]
      calc
        x ^ j = δ⁻¹ ^ j * (δ ^ j * x ^ j) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
        _ ≤ δ⁻¹ ^ j * (Real.exp (δ * x) * (j ! : ℝ)) := by gcongr
        _ = (j ! : ℝ) * δ⁻¹ ^ j * Real.exp (δ * x) := by ring
    calc
      x ^ j * 1 * (n.choose j : ℝ) * Real.exp (-δ * x)
          = (n.choose j : ℝ) * (x ^ j * Real.exp (-δ * x)) := by ring
      _ ≤ (n.choose j : ℝ) * ((j ! : ℝ) * δ⁻¹ ^ j) := by gcongr
      _ = (n.choose j : ℝ) * (j ! : ℝ) * δ⁻¹ ^ j := by ring
  have hexp_split : Real.exp (-x) * Real.exp (-a * x) = Real.exp (-δ * x) * Real.exp (-δ * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [δ]
    ring
  calc
    Real.exp (-x) * (1 + x) ^ n * Real.exp (-a * x)
        = (1 + x) ^ n * (Real.exp (-x) * Real.exp (-a * x)) := by ring
    _ = ((1 + x) ^ n * Real.exp (-δ * x)) * Real.exp (-δ * x) := by rw [hexp_split]; ring
    _ ≤ C * Real.exp (-δ * x) := by gcongr

/-- Positive Laplace transform evaluation on `Set.Ioi (0 : ℝ)`:
`∫ x in Set.Ioi 0, Real.exp (-s * x) * Real.exp (-x) = (s + 1)⁻¹` for `s > -1`. -/
theorem integral_exp_neg_mul_exp_neg_Ioi {s : ℝ} (hs : -1 < s) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * Real.exp (-x)) = (s + 1)⁻¹ := by
  have heq : (fun x : ℝ ↦ Real.exp (-s * x) * Real.exp (-x)) =
      fun x : ℝ ↦ Real.exp (-(s + 1) * x) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_exp_mul_Ioi (a := -(s + 1)) (by linarith) 0]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- Smoothness (`ContDiffAt ℝ n`) of `s ↦ ∫ x in Set.Ioi 0, Real.exp (-s * x) * Real.exp (-x)`
for every `s > -1`. -/
theorem contDiffAt_integral_exp_neg_mul_exp_neg_Ioi (n : ℕ) {s : ℝ} (hs : -1 < s) :
    ContDiffAt ℝ n (fun u : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-u * x) * Real.exp (-x)) s := by
  let a : ℝ := (s - 1) / 2
  have ha : -1 < a := by dsimp [a]; linarith
  have hmem : s ∈ Set.Ioo a (s + 1) := ⟨by dsimp [a]; linarith, lt_add_one s⟩
  exact contDiffAt_setIntegral_exp_neg_mul_weight id (fun x : ℝ ↦ Real.exp (-x))
    aestronglyMeasurable_id (by fun_prop)
    (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦ le_of_lt hx)
    (one_add_pow_mul_exp_neg_integrableOn ha n) hmem

/-- Exact `k`-th derivative of `(u + 1)⁻¹` for `u > -1`. -/
theorem iteratedDeriv_inv_add_one {k : ℕ} {s : ℝ} (hs : -1 < s) :
    iteratedDeriv k (fun u : ℝ ↦ (u + 1)⁻¹) s =
      (-1 : ℝ) ^ k * (k ! : ℝ) * (s + 1) ^ (-(k : ℤ) - 1) := by
  induction k generalizing s with
  | zero =>
    simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun u : ℝ ↦ (u + 1)⁻¹) =ᶠ[𝓝 s]
        fun u : ℝ ↦ (-1 : ℝ) ^ m * (m ! : ℝ) * (u + 1) ^ (-(m : ℤ) - 1) :=
      eventually_of_mem (Ioi_mem_nhds hs) fun u hu ↦ ih hu
    rw [hev.deriv_eq]
    have hadd : HasDerivAt (fun u : ℝ ↦ u + 1) 1 s := by simpa using (hasDerivAt_id s).add_const 1
    have hzpow : HasDerivAt (fun u : ℝ ↦ (u + 1) ^ (-(m : ℤ) - 1))
        (((-(m : ℤ) - 1 : ℤ) : ℝ) * (s + 1) ^ ((-(m : ℤ) - 1) - 1)) s := by
      have hcomp := (hasDerivAt_zpow (-(m : ℤ) - 1) (s + 1) (Or.inl (by linarith))).comp s hadd
      exact hcomp.congr_deriv (mul_one _)
    have hderiv_mul : HasDerivAt
        (fun u : ℝ ↦ (-1 : ℝ) ^ m * (m ! : ℝ) * (u + 1) ^ (-(m : ℤ) - 1))
        ((-1 : ℝ) ^ m * (m ! : ℝ) *
          (((-(m : ℤ) - 1 : ℤ) : ℝ) * (s + 1) ^ ((-(m : ℤ) - 1) - 1))) s :=
      hzpow.const_mul ((-1 : ℝ) ^ m * (m ! : ℝ))
    rw [hderiv_mul.deriv]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hexp : (-(m : ℤ) - 1) - 1 = -((m + 1 : ℕ) : ℤ) - 1 := by omega
    rw [hexp, pow_succ]
    push_cast
    ring

/-- Explicit moment-Laplace evaluation on `Set.Ioi (0 : ℝ)`:
`∫ x in Set.Ioi 0, x ^ k * Real.exp (-s * x) * Real.exp (-x) = k! * (s + 1) ^ (-(k : ℤ) - 1)`
for all `s > -1` and `k : ℕ`. -/
theorem integral_pow_mul_exp_neg_mul_exp_neg_Ioi (k : ℕ) {s : ℝ} (hs : -1 < s) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-s * x) * Real.exp (-x)) =
      (k ! : ℝ) * (s + 1) ^ (-(k : ℤ) - 1) := by
  let a : ℝ := (s - 1) / 2
  have ha : -1 < a := by dsimp [a]; linarith
  have hmem : s ∈ Set.Ioo a (s + 1) := ⟨by dsimp [a]; linarith, lt_add_one s⟩
  have hderiv_eq := iteratedDeriv_setIntegral_exp_neg_mul_weight (A := Set.Ioi 0)
    id (fun x : ℝ ↦ Real.exp (-x))
    aestronglyMeasurable_id (by fun_prop)
    (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦ le_of_lt hx)
    (one_add_pow_mul_exp_neg_integrableOn ha k) le_rfl hmem
  have hev : (fun u : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-u * x) * Real.exp (-x)) =ᶠ[𝓝 s]
      fun u : ℝ ↦ (u + 1)⁻¹ :=
    eventually_of_mem (Ioi_mem_nhds hs) fun u hu ↦ integral_exp_neg_mul_exp_neg_Ioi hu
  dsimp only [id_eq] at hderiv_eq
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_inv_add_one hs] at hderiv_eq
  have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact mul_left_cancel₀ hsign (hderiv_eq.symm.trans (by ring))

/-- Negative counterexample (part 1): at `s = 0`, the formal derivative
`x ↦ -x * Real.exp (-0 * x) * (1 + x ^ 2)⁻¹` fails to be integrable on `Set.Ioi (0 : ℝ)`. -/
theorem not_integrableOn_deriv_exp_neg_mul_inv_one_add_sq_zero :
    ¬ IntegrableOn (fun x : ℝ ↦ (-x) * Real.exp (-(0 : ℝ) * x) * (1 + x ^ 2)⁻¹)
      (Set.Ioi 0) volume := by
  intro hint
  have hint1 : IntegrableOn (fun x : ℝ ↦ (-x) * Real.exp (-(0 : ℝ) * x) * (1 + x ^ 2)⁻¹)
      (Set.Ioi 1) volume :=
    hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hnot_rpow : ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi 1) volume :=
    not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1 : ℝ))
  apply hnot_rpow
  refine (hint1.const_mul (-2 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg_one]
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  have h1x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
  have hle : x⁻¹ ≤ 2 * x * (1 + x ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity)]
    calc
      x⁻¹ * (1 + x ^ 2) ≤ x⁻¹ * (2 * x ^ 2) := by gcongr
      _ = 2 * x := by field_simp [hx0.ne']
  calc
    x⁻¹ ≤ 2 * x * (1 + x ^ 2)⁻¹ := hle
    _ = (-2 : ℝ) * ((-x) * (1 + x ^ 2)⁻¹) := by ring

/-- Negative counterexample (part 2): no integrable function on `Set.Ioi (0 : ℝ)` can dominate
`x ↦ ‖(-x) * Real.exp (-s * x) * (1 + x ^ 2)⁻¹‖` uniformly for `s ∈ Set.Ioo 0 b` (`b > 0`). -/
theorem not_dominated_deriv_exp_neg_mul_inv_one_add_sq {b : ℝ} (hb : 0 < b) (bound : ℝ → ℝ)
    (hbd : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      ∀ s ∈ Set.Ioo 0 b, ‖(-x) * Real.exp (-s * x) * (1 + x ^ 2)⁻¹‖ ≤ bound x) :
    ¬ IntegrableOn bound (Set.Ioi 0) volume := by
  intro hint
  apply not_integrableOn_deriv_exp_neg_mul_inv_one_add_sq_zero
  refine hint.mono' (by fun_prop) ?_
  filter_upwards [hbd] with x hx
  let seq : ℕ → ℝ := fun m ↦ b / ((m : ℝ) + 2)
  have hseq_mem : ∀ m : ℕ, seq m ∈ Set.Ioo 0 b := by
    intro m
    refine ⟨div_pos hb (by positivity), ?_⟩
    exact div_lt_self hb (by linarith)
  have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : ℝ)) := by
    have htop : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [seq] using (tendsto_const_nhds (x := b)).div_atTop htop
  have hcont : Continuous fun s : ℝ ↦ ‖(-x) * Real.exp (-s * x) * (1 + x ^ 2)⁻¹‖ := by
    fun_prop
  exact le_of_tendsto (hcont.continuousAt.tendsto.comp hseq_tendsto)
    (Eventually.of_forall fun m ↦ hx (seq m) (hseq_mem m))

/-- Negative counterexample (part 3): the parametric integral
`s ↦ ∫ x in Set.Ioi 0, Real.exp (-s * x) * (1 + x ^ 2)⁻¹` fails to be differentiable at `s = 0`
even within `Set.Ici 0` (and hence also fails `DifferentiableAt ℝ _ 0`). -/
theorem not_differentiableWithinAt_integral_exp_neg_mul_inv_one_add_sq_zero :
    ¬ DifferentiableWithinAt ℝ
      (fun s : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * (1 + x ^ 2)⁻¹)
      (Set.Ici 0) 0 := by
  let I : ℝ → ℝ := fun s ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * (1 + x ^ 2)⁻¹
  intro hdiff
  have hL : Tendsto (slope I 0) (𝓝[Set.Ici 0 \ {0}] 0)
      (𝓝 (derivWithin I (Set.Ici 0) 0)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt
  let L : ℝ := derivWithin I (Set.Ici 0) 0
  have hmem_nhds : Metric.ball L 1 ∈ 𝓝 L := Metric.ball_mem_nhds L zero_lt_one
  have hev := hL.eventually hmem_nhds
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  have hI0_int : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (Set.Ioi 0) volume :=
    integrable_inv_one_add_sq.integrableOn
  have hM_exists : ∃ M : ℝ, 1 ≤ M ∧ δ⁻¹ < M ∧ (|L| + 1) * 4 + 1 < Real.log M := by
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp Real.tendsto_log_atTop) ((|L| + 1) * 4 + 2)
    refine ⟨max M (max 1 (δ⁻¹ + 1)), le_trans (le_max_left 1 _) (le_max_right M _),
      lt_of_lt_of_le (lt_add_one δ⁻¹) (le_trans (le_max_right 1 _) (le_max_right M _)), ?_⟩
    have hM_le : M ≤ max M (max 1 (δ⁻¹ + 1)) := le_max_left _ _
    linarith [hM _ hM_le]
  rcases hM_exists with ⟨M, hM1, hMδ, hMlog⟩
  let s : ℝ := M⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (by linarith)
  have hs_lt_δ : s < δ := inv_lt_of_inv_lt₀ hδ_pos hMδ
  have hs_mem_diff : s ∈ (Set.Ici 0 \ {0}) ∩ Metric.ball (0 : ℝ) δ := by
    refine ⟨⟨hs_pos.le, hs_pos.ne'⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs_pos.le]
    exact hs_lt_δ
  have hslope_bd : |slope I 0 s| ≤ |L| + 1 := by
    have hball : slope I 0 s ∈ Metric.ball L 1 := hδ hs_mem_diff.2 hs_mem_diff.1
    rw [Metric.mem_ball, Real.dist_eq] at hball
    have htri := abs_sub_abs_le_abs_sub (slope I 0 s) L
    linarith
  have hIs_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * (1 + x ^ 2)⁻¹)
      (Set.Ioi 0) volume := by
    refine hI0_int.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hnonneg : 0 ≤ Real.exp (-s * x) * (1 + x ^ 2)⁻¹ := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hexp1 : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.le])
    exact mul_le_of_le_one_left (by positivity) hexp1
  have hdiff_int : IntegrableOn (fun x : ℝ ↦ (1 - Real.exp (-s * x)) * (1 + x ^ 2)⁻¹)
      (Set.Ioi 0) volume := by
    have heq : (fun x : ℝ ↦ (1 - Real.exp (-s * x)) * (1 + x ^ 2)⁻¹) =
        fun x : ℝ ↦ (1 + x ^ 2)⁻¹ - Real.exp (-s * x) * (1 + x ^ 2)⁻¹ := by
      ext x; ring
    rw [heq]
    exact hI0_int.sub hIs_int
  have hsub_eq : I 0 - I s =
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-s * x)) * (1 + x ^ 2)⁻¹ := by
    dsimp [I]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
    rw [← integral_sub hI0_int hIs_int]
    refine integral_congr_ae (ae_of_all (volume.restrict (Set.Ioi 0)) fun x ↦ ?_)
    ring
  have hIcc_sub : Set.Icc 1 M ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  have hmono_set :
      (∫ x in Set.Icc 1 M, (1 - Real.exp (-s * x)) * (1 + x ^ 2)⁻¹) ≤
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-s * x)) * (1 + x ^ 2)⁻¹ := by
    refine setIntegral_mono_set hdiff_int ?_
      (Filter.Eventually.of_forall fun _ hx ↦ hIcc_sub hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hexp1 : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.le])
    exact mul_nonneg (sub_nonneg.mpr hexp1) (by positivity)
  have hIcc_lower :
      (s / 4) * Real.log M ≤ ∫ x in Set.Icc 1 M, (1 - Real.exp (-s * x)) * (1 + x ^ 2)⁻¹ := by
    have hlog : (s / 4) * Real.log M = ∫ x in Set.Icc 1 M, (s / 4) * x⁻¹ := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hM1, integral_inv_of_pos zero_lt_one (by linarith),
        div_one]
    rw [hlog]
    refine setIntegral_mono_on ?_ (hdiff_int.mono_set hIcc_sub) measurableSet_Icc fun x hx ↦ ?_
    · have hcont_inv : ContinuousOn (fun x : ℝ ↦ (s / 4) * x⁻¹) (Set.Icc 1 M) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun x (hx : x ∈ Set.Icc 1 M) ↦
          (lt_of_lt_of_le zero_lt_one hx.1).ne')
      exact hcont_inv.integrableOn_Icc
    · have hx1 : 1 ≤ x := hx.1
      have hxM : x ≤ M := hx.2
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hsx0 : 0 ≤ s * x := mul_nonneg hs_pos.le hx0.le
      have hsx1 : s * x ≤ 1 := by
        calc
          s * x ≤ M⁻¹ * M := by gcongr
          _ = 1 := inv_mul_cancel₀ (by linarith)
      have hexp_inv : Real.exp (-s * x) ≤ (1 + s * x)⁻¹ := by
        have hneg : -s * x = -(s * x) := by ring
        rw [hneg, Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (s * x)])
      have h1exp : (s * x) / 2 ≤ 1 - Real.exp (-s * x) := by
        calc
          (s * x) / 2 ≤ (s * x) / (1 + s * x) := by
            gcongr
            linarith
          _ = 1 - (1 + s * x)⁻¹ := by
            field_simp
            ring
          _ ≤ 1 - Real.exp (-s * x) := by linarith
      have hsq : (2 * x ^ 2)⁻¹ ≤ (1 + x ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      have h1exp_nn : 0 ≤ 1 - Real.exp (-s * x) := le_trans (by positivity) h1exp
      calc
        (s / 4) * x⁻¹ = ((s * x) / 2) * (2 * x ^ 2)⁻¹ := by
          field_simp [hx0.ne']
          ring
        _ ≤ (1 - Real.exp (-s * x)) * (1 + x ^ 2)⁻¹ :=
          mul_le_mul h1exp hsq (by positivity) h1exp_nn
  have hlower : Real.log M / 4 ≤ |slope I 0 s| := by
    rw [slope_def_field, sub_zero]
    have hpos_sub : 0 ≤ (I 0 - I s) / s := by
      have hlog_nn : 0 ≤ (s / 4) * Real.log M :=
        mul_nonneg (by positivity) (Real.log_nonneg hM1)
      have h0le : 0 ≤ I 0 - I s :=
        hlog_nn.trans (hIcc_lower.trans (hmono_set.trans_eq hsub_eq.symm))
      exact div_nonneg h0le hs_pos.le
    calc
      Real.log M / 4 = ((s / 4) * Real.log M) / s := by
        field_simp [hs_pos.ne']
      _ ≤ (I 0 - I s) / s := by
        gcongr
        exact hIcc_lower.trans (hmono_set.trans_eq hsub_eq.symm)
      _ = -(I s - I 0) / s := by ring
      _ ≤ |-(I s - I 0) / s| := le_abs_self _
      _ = |(I s - I 0) / s| := by rw [neg_div, abs_neg]
  linarith

end Witnesses

end MeasureTheory
