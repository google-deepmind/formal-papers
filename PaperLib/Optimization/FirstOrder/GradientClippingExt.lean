/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.Positivity

/-!
# Normalized Gradient Steps and Heavy-Tailed Clipping Bounds

Coordinate-free descent estimates for normalized gradient steps (Cutkosky--Mehta 2020;
Zhao et al. 2021), Hilbert-space second-moment minimization at the expectation, and heavy-tailed
gradient clipping bias and variance bounds (Liu et al. 2023, Lemma 5) via the Euclidean closed-ball
projection `TauCeti.projClosedBall`.

## Main declarations

* `Optimization.normalizedDir`, `Optimization.normalizedDir_def`,
  `Optimization.normalizedDir_zero`, `Optimization.normalizedDir_neg`,
  `Optimization.norm_normalizedDir_of_ne_zero`, `Optimization.norm_normalizedDir_le_one`,
  `Optimization.norm_normalizedDir_sq_le_one`, `Optimization.inner_self_normalizedDir`,
  `Optimization.inner_normalizedDir_self`:
  unit-normalized step direction `‖m‖⁻¹ • m` in a real normed or inner product space.
* `Optimization.apply_sub_normalized_step_le`:
  normalized-step smooth descent bound for any `L`-smooth function, valid for all directions
  `m : E` including `m = 0`.
* `Optimization.integral_norm_sub_sq_eq`, `Optimization.integral_norm_sub_expectation_sq_le`:
  Hilbert bias--variance decomposition and second-moment minimization at the expectation.
* `Optimization.norm_integral_projClosedBall_sub_le`,
  `Optimization.norm_integral_projClosedBall_sub_le_two_mul`,
  `Optimization.integral_norm_projClosedBall_sub_sq_le`,
  `Optimization.integral_norm_projClosedBall_sub_expectation_sq_le`,
  `Optimization.integral_norm_projClosedBall_sub_sq_le_ten_mul`,
  `Optimization.integral_norm_projClosedBall_sub_expectation_sq_le_ten_mul`:
  heavy-tailed clipping bias and variance bounds under `p`-th central moment bounds (`1 ≤ p ≤ 2`)
  and centering `2 * ‖v‖ ≤ h`.
* `Optimization.exists_projClosedBall_bias_counterexample_bool`:
  sharpness counterexample on `Bool` showing failure of the bias bound when `2 * ‖v‖ ≤ h` is
  violated even while `‖v‖ ≤ h` holds.

## References

* Tao Sun, Xinwang Liu, Kun Yuan, *Revisiting Gradient Normalization and Clipping for Nonconvex
  SGD under Heavy-Tailed Noise: Necessity, Sufficiency, and Acceleration*, arXiv:2410.16561
  (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric
open scoped ENNReal InnerProductSpace

namespace Optimization

/-! ### Normalized step direction -/

section NormalizedDir

variable {E : Type*} [NormedAddCommGroup E]

section NormedSpace

variable [NormedSpace ℝ E]

/-- Unit-normalized step direction `‖m‖⁻¹ • m` in a real normed space, returning `0` when
`m = 0`. -/
def normalizedDir (m : E) : E :=
  ‖m‖⁻¹ • m

/-- Defining formula for `Optimization.normalizedDir`. -/
theorem normalizedDir_def (m : E) : normalizedDir m = ‖m‖⁻¹ • m := by rfl

/-- The normalized direction of `0` is `0`. -/
@[simp, grind =]
theorem normalizedDir_zero : normalizedDir (0 : E) = 0 := by
  rw [normalizedDir_def, smul_zero]

/-- Negation commutes with `Optimization.normalizedDir`. -/
@[simp, grind =]
theorem normalizedDir_neg (m : E) : normalizedDir (-m) = -normalizedDir m := by
  rw [normalizedDir_def, normalizedDir_def, norm_neg, smul_neg]

/-- Any nonzero vector has unit-norm normalized direction. -/
theorem norm_normalizedDir_of_ne_zero {m : E} (hm : m ≠ 0) : ‖normalizedDir m‖ = 1 := by
  rw [normalizedDir_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hm)

/-- The norm of `normalizedDir m` is always at most `1`. -/
theorem norm_normalizedDir_le_one (m : E) : ‖normalizedDir m‖ ≤ 1 := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact (norm_normalizedDir_of_ne_zero hm).le

/-- The squared norm of `normalizedDir m` is at most `1`. -/
theorem norm_normalizedDir_sq_le_one (m : E) : ‖normalizedDir m‖ ^ 2 ≤ 1 := by
  have h0 : 0 ≤ ‖normalizedDir m‖ := norm_nonneg _
  have h1 : ‖normalizedDir m‖ ≤ 1 := norm_normalizedDir_le_one m
  nlinarith

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E]

/-- Inner product of a vector with its own normalized direction equals its norm. -/
@[simp]
theorem inner_self_normalizedDir (m : E) : ⟪m, normalizedDir m⟫_ℝ = ‖m‖ := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [normalizedDir_def, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm), one_mul]

/-- Inner product of a normalized direction with the original vector equals its norm. -/
@[simp]
theorem inner_normalizedDir_self (m : E) : ⟪normalizedDir m, m⟫_ℝ = ‖m‖ := by
  rw [real_inner_comm, inner_self_normalizedDir]

end InnerProductSpace

end NormalizedDir

/-! ### Normalized-step smooth descent lemma -/

section Descent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalized-step smooth descent inequality: for an `L`-smooth function `f` with gradient `g`,
any iterate `w`, arbitrary direction `m` (including `m = 0`), and stepsize `0 ≤ γ`,
`f (w - γ • normalizedDir m) - f w ≤ -γ * ‖g w‖ + 2 * γ * ‖m - g w‖ + L / 2 * γ ^ 2`. -/
theorem apply_sub_normalized_step_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L f g) (w m : E) {γ : ℝ} (hγ : 0 ≤ γ) :
    f (w - γ • normalizedDir m) - f w ≤ -γ * ‖g w‖ + 2 * γ * ‖m - g w‖ + L / 2 * γ ^ 2 := by
  have hdesc := h.apply_le_add_inner_add_div_norm_sq w (w - γ • normalizedDir m)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hγ] at hdesc
  have hinner : ‖g w‖ - 2 * ‖m - g w‖ ≤ ⟪g w, normalizedDir m⟫_ℝ := by
    have hsplit : ⟪g w, normalizedDir m⟫_ℝ =
        ⟪m, normalizedDir m⟫_ℝ + ⟪g w - m, normalizedDir m⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have hcs : -‖m - g w‖ ≤ ⟪g w - m, normalizedDir m⟫_ℝ := by
      have habs := abs_real_inner_le_norm (g w - m) (normalizedDir m)
      have hmul : ‖g w - m‖ * ‖normalizedDir m‖ ≤ ‖m - g w‖ := by
        rw [norm_sub_rev]
        simpa using mul_le_mul_of_nonneg_left (norm_normalizedDir_le_one m) (norm_nonneg _)
      linarith [(abs_le.1 (habs.trans hmul)).1]
    have htri : ‖g w‖ ≤ ‖m - g w‖ + ‖m‖ := by
      simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (g w - m) m
    rw [hsplit, inner_self_normalizedDir]
    linarith
  have hquad : L / 2 * (γ * ‖normalizedDir m‖) ^ 2 ≤ L / 2 * γ ^ 2 := by
    have hsq : (γ * ‖normalizedDir m‖) ^ 2 ≤ γ ^ 2 := by
      rw [mul_pow]
      nlinarith [norm_normalizedDir_sq_le_one m, sq_nonneg γ]
    exact mul_le_mul_of_nonneg_left hsq (div_nonneg h.nonneg zero_le_two)
  nlinarith

end Descent

/-! ### Hilbert second-moment minimization at the expectation -/

section SecondMoment

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert bias--variance decomposition: for `Y ∈ L²(μ; E)` and any `v : E`,
`∫ ω, ‖Y ω - v‖ ^ 2 ∂μ = ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ + ‖(∫ ω', Y ω' ∂μ) - v‖ ^ 2`. -/
theorem integral_norm_sub_sq_eq {Y : Ω → E} (hY : MemLp Y 2 μ) (v : E) :
    ∫ ω, ‖Y ω - v‖ ^ 2 ∂μ =
      ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ + ‖(∫ ω', Y ω' ∂μ) - v‖ ^ 2 := by
  let m : E := ∫ ω', Y ω' ∂μ
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  have hYm : MemLp (fun ω ↦ Y ω - m) 2 μ := hY.sub (memLp_const m)
  have hYm_int : Integrable (fun ω ↦ Y ω - m) μ := hY1.sub (integrable_const m)
  have hYm_sq : Integrable (fun ω ↦ ‖Y ω - m‖ ^ 2) μ := hYm.norm.integrable_sq
  have hc_int : Integrable (fun _ : Ω ↦ ‖m - v‖ ^ 2) μ := integrable_const _
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪Y ω - m, m - v⟫_ℝ) μ := by
    have h1 : Integrable (fun ω ↦ innerSL ℝ (m - v) (Y ω - m)) μ :=
      (innerSL ℝ (m - v)).integrable_comp hYm_int
    have heq : (fun ω ↦ 2 * ⟪Y ω - m, m - v⟫_ℝ) =
        fun ω ↦ 2 * innerSL ℝ (m - v) (Y ω - m) := by
      funext ω
      rw [innerSL_apply_apply, real_inner_comm]
    exact heq ▸ h1.const_mul 2
  have hcross_zero : ∫ ω, 2 * ⟪Y ω - m, m - v⟫_ℝ ∂μ = 0 := by
    have hsub_int : ∫ ω, Y ω - m ∂μ = 0 := by
      rw [integral_sub hY1 (integrable_const m), integral_const]
      simp [m]
    calc
      ∫ ω, 2 * ⟪Y ω - m, m - v⟫_ℝ ∂μ
          = 2 * ∫ ω, ⟪m - v, Y ω - m⟫_ℝ ∂μ := by
            rw [integral_const_mul]
            refine congrArg (2 * ·) (integral_congr_ae (Filter.Eventually.of_forall ?_))
            intro ω
            exact real_inner_comm _ _
      _ = 2 * ⟪m - v, ∫ ω, Y ω - m ∂μ⟫_ℝ := by rw [integral_inner hYm_int (m - v)]
      _ = 0 := by rw [hsub_int, inner_zero_right, mul_zero]
  have hpoint : ∀ ω : Ω,
      ‖Y ω - v‖ ^ 2 = ‖Y ω - m‖ ^ 2 + 2 * ⟪Y ω - m, m - v⟫_ℝ + ‖m - v‖ ^ 2 := by
    intro ω
    have hadd : Y ω - v = (Y ω - m) + (m - v) := (sub_add_sub_cancel (Y ω) m v).symm
    rw [hadd, norm_add_sq_real]
  calc
    ∫ ω, ‖Y ω - v‖ ^ 2 ∂μ
        = ∫ ω, (‖Y ω - m‖ ^ 2 + 2 * ⟪Y ω - m, m - v⟫_ℝ + ‖m - v‖ ^ 2) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = (∫ ω, (‖Y ω - m‖ ^ 2 + 2 * ⟪Y ω - m, m - v⟫_ℝ) ∂μ) +
          ∫ _ : Ω, ‖m - v‖ ^ 2 ∂μ :=
          integral_add (hYm_sq.add hcross_int) hc_int
    _ = (∫ ω, ‖Y ω - m‖ ^ 2 ∂μ + ∫ ω, 2 * ⟪Y ω - m, m - v⟫_ℝ ∂μ) + ‖m - v‖ ^ 2 := by
          rw [integral_add hYm_sq hcross_int, integral_const]
          simp
    _ = ∫ ω, ‖Y ω - m‖ ^ 2 ∂μ + ‖m - v‖ ^ 2 := by rw [hcross_zero, add_zero]

/-- Expectation minimizes expected squared Euclidean error in a Hilbert space: for `Y ∈ L²(μ; E)`
and any `v : E`, `∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ ≤ ∫ ω, ‖Y ω - v‖ ^ 2 ∂μ`. -/
theorem integral_norm_sub_expectation_sq_le {Y : Ω → E} (hY : MemLp Y 2 μ) (v : E) :
    ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ ≤ ∫ ω, ‖Y ω - v‖ ^ 2 ∂μ := by
  linarith [integral_norm_sub_sq_eq hY v, sq_nonneg ‖(∫ ω', Y ω' ∂μ) - v‖]

end SecondMoment

/-! ### Heavy-tailed clipping bias and variance bounds -/

section Clipping

private lemma memLp_projClosedBall {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Ω → E}
    (hg : AEStronglyMeasurable g μ) {h : ℝ} (hh : 0 ≤ h) :
    MemLp (fun ω ↦ TauCeti.projClosedBall (0 : E) h (g ω)) 2 μ := by
  refine MemLp.of_bound
    ((TauCeti.continuous_projClosedBall 0 hh).comp_aestronglyMeasurable hg) h
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa using TauCeti.norm_projClosedBall_sub_le (c := (0 : E)) hh (g ω)

private lemma pointwise_norm_projClosedBall_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p h : ℝ} {v x : E} (hp : 1 ≤ p) (hh : 0 < h) (hv_norm : 2 * ‖v‖ ≤ h) :
    ‖TauCeti.projClosedBall (0 : E) h x - x‖ ≤
      (2 : ℝ) ^ (p - 1) * h ^ (-(p - 1)) * ‖x - v‖ ^ p := by
  by_cases hx : ‖x‖ ≤ h
  · have hproj : TauCeti.projClosedBall (0 : E) h x = x :=
      TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx)
    rw [hproj, sub_self, norm_zero]
    positivity
  · have hlt : h < ‖x‖ := not_le.1 hx
    have hproj : TauCeti.projClosedBall (0 : E) h x = (h / ‖x‖) • x := by
      have hp0 := TauCeti.projClosedBall_of_lt_norm_sub (c := (0 : E)) (by simpa using hlt)
      simpa using hp0
    have hdiff_norm : ‖TauCeti.projClosedBall (0 : E) h x - x‖ = ‖x‖ - h := by
      rw [hproj, show (h / ‖x‖) • x - x = (h / ‖x‖ - 1) • x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonpos (sub_nonpos.2 ((div_le_one (hh.trans hlt)).2 hlt.le)),
        neg_sub, sub_mul, one_mul, div_mul_cancel₀ _ (hh.trans hlt).ne']
    have htri : ‖x‖ ≤ ‖x - v‖ + ‖v‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - v) v
    have hxv_tri : ‖x‖ - h ≤ ‖x - v‖ := by linarith
    have hxv_lb : h / 2 < ‖x - v‖ := by linarith
    have hxv_pos : 0 < ‖x - v‖ := lt_trans (half_pos hh) hxv_lb
    have hratio_ge : 1 ≤ 2 * ‖x - v‖ / h := by
      rw [one_le_div hh]
      linarith
    have hrpow_ge : 1 ≤ (2 * ‖x - v‖ / h) ^ (p - 1) :=
      Real.one_le_rpow hratio_ge (sub_nonneg.2 hp)
    have hrpow_eq : (2 * ‖x - v‖ / h) ^ (p - 1) =
        (2 : ℝ) ^ (p - 1) * h ^ (-(p - 1)) * ‖x - v‖ ^ (p - 1) := by
      rw [Real.div_rpow (by positivity) hh.le, Real.mul_rpow zero_le_two (norm_nonneg _),
        div_eq_mul_inv, ← Real.rpow_neg hh.le]
      ring
    have hcomb : ‖x‖ - h ≤ ‖x - v‖ * (2 * ‖x - v‖ / h) ^ (p - 1) :=
      hxv_tri.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_ge hxv_pos.le)
    have hpow_merge : ‖x - v‖ * ‖x - v‖ ^ (p - 1) = ‖x - v‖ ^ p := by
      calc
        ‖x - v‖ * ‖x - v‖ ^ (p - 1) = ‖x - v‖ ^ (1 : ℝ) * ‖x - v‖ ^ (p - 1) := by
            rw [Real.rpow_one]
        _ = ‖x - v‖ ^ (1 + (p - 1)) := (Real.rpow_add hxv_pos 1 (p - 1)).symm
        _ = ‖x - v‖ ^ p := by rw [add_sub_cancel]
    rw [hdiff_norm]
    calc
      ‖x‖ - h ≤ ‖x - v‖ * (2 * ‖x - v‖ / h) ^ (p - 1) := hcomb
      _ = (2 : ℝ) ^ (p - 1) * h ^ (-(p - 1)) * (‖x - v‖ * ‖x - v‖ ^ (p - 1)) := by
            rw [hrpow_eq]; ring
      _ = (2 : ℝ) ^ (p - 1) * h ^ (-(p - 1)) * ‖x - v‖ ^ p := by rw [hpow_merge]

private lemma pointwise_norm_projClosedBall_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p h : ℝ} {v x : E} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hh : 0 < h)
    (hv_norm : 2 * ‖v‖ ≤ h) :
    ‖TauCeti.projClosedBall (0 : E) h x - v‖ ^ 2 ≤
      (3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) * ‖x - v‖ ^ p := by
  have hv_mem : v ∈ closedBall (0 : E) h := by
    rw [mem_closedBall_iff_norm, sub_zero]
    linarith [norm_nonneg v]
  have h1 : ‖TauCeti.projClosedBall (0 : E) h x - v‖ ≤ ‖x - v‖ :=
    TauCeti.norm_projClosedBall_sub_le_norm_sub (0 : E) h x hv_mem
  have h2 : ‖TauCeti.projClosedBall (0 : E) h x - v‖ ≤ (3 / 2 : ℝ) * h := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (TauCeti.projClosedBall (0 : E) h x) 0 v
    have hb := TauCeti.norm_projClosedBall_sub_le (c := (0 : E)) hh.le x
    have hv0 : ‖(0 : E) - v‖ = ‖v‖ := by rw [zero_sub, norm_neg]
    linarith
  by_cases h0 : ‖TauCeti.projClosedBall (0 : E) h x - v‖ = 0
  · rw [h0, sq, mul_zero]
    positivity
  · have hpos : 0 < ‖TauCeti.projClosedBall (0 : E) h x - v‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hpow2 : ‖TauCeti.projClosedBall (0 : E) h x - v‖ ^ 2 =
        ‖TauCeti.projClosedBall (0 : E) h x - v‖ ^ (2 - p) *
          ‖TauCeti.projClosedBall (0 : E) h x - v‖ ^ p := by
      rw [← Real.rpow_add hpos, sub_add_cancel]
      exact (Real.rpow_two _).symm
    have hleft : ‖TauCeti.projClosedBall (0 : E) h x - v‖ ^ (2 - p) ≤
        (3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) := by
      calc
        ‖TauCeti.projClosedBall (0 : E) h x - v‖ ^ (2 - p)
            ≤ ((3 / 2 : ℝ) * h) ^ (2 - p) :=
              Real.rpow_le_rpow hpos.le h2 (sub_nonneg.2 hp₂)
        _ = (3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) := Real.mul_rpow (by norm_num) hh.le
    have hright : ‖TauCeti.projClosedBall (0 : E) h x - v‖ ^ p ≤ ‖x - v‖ ^ p :=
      Real.rpow_le_rpow hpos.le h1 (by linarith)
    rw [hpow2]
    exact mul_le_mul hleft hright (by positivity) (by positivity)

/-- Heavy-tailed gradient clipping bias bound (Liu et al. 2023, Lemma 5): under a `p`-th central
moment bound (`1 ≤ p`) and centering condition `2 * ‖v‖ ≤ h` around `v = ∫ ω, g ω ∂μ`,
`‖(∫ ω, TauCeti.projClosedBall (0 : E) h (g ω) ∂μ) - v‖ ≤`
`(2 : ℝ) ^ (p - 1) * σ ^ p * h ^ (-(p - 1))`. -/
theorem norm_integral_projClosedBall_sub_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Ω → E} (hg : Integrable g μ)
    {p h σ : ℝ} {v : E} (hp : 1 ≤ p) (hh : 0 < h) (hv : ∫ ω, g ω ∂μ = v)
    (hv_norm : 2 * ‖v‖ ≤ h) (hmom : Integrable (fun ω ↦ ‖g ω - v‖ ^ p) μ)
    (_hσ_nn : 0 ≤ σ) (hσ : ∫ ω, ‖g ω - v‖ ^ p ∂μ ≤ σ ^ p) :
    ‖(∫ ω, TauCeti.projClosedBall (0 : E) h (g ω) ∂μ) - v‖ ≤
      (2 : ℝ) ^ (p - 1) * σ ^ p * h ^ (-(p - 1)) := by
  have hg_proj_int : Integrable (fun ω ↦ TauCeti.projClosedBall (0 : E) h (g ω)) μ :=
    (memLp_projClosedBall hg.aestronglyMeasurable hh.le).integrable one_le_two
  have hsub_eq : (∫ ω, TauCeti.projClosedBall (0 : E) h (g ω) ∂μ) - v =
      ∫ ω, (TauCeti.projClosedBall (0 : E) h (g ω) - g ω) ∂μ := by
    rw [← hv, ← integral_sub hg_proj_int hg]
  have hnorm_le : ‖(∫ ω, TauCeti.projClosedBall (0 : E) h (g ω) ∂μ) - v‖ ≤
      ∫ ω, ‖TauCeti.projClosedBall (0 : E) h (g ω) - g ω‖ ∂μ := by
    rw [hsub_eq]
    exact norm_integral_le_integral_norm _
  have hint_mono : ∫ ω, ‖TauCeti.projClosedBall (0 : E) h (g ω) - g ω‖ ∂μ ≤
      ∫ ω, (2 : ℝ) ^ (p - 1) * h ^ (-(p - 1)) * ‖g ω - v‖ ^ p ∂μ := by
    refine integral_mono (hg_proj_int.sub hg).norm (hmom.const_mul _) fun ω ↦ ?_
    exact pointwise_norm_projClosedBall_sub_le hp hh hv_norm
  have hconst_le : ∫ ω, (2 : ℝ) ^ (p - 1) * h ^ (-(p - 1)) * ‖g ω - v‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (p - 1) * σ ^ p * h ^ (-(p - 1)) := by
    rw [integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hσ
      (by positivity : 0 ≤ (2 : ℝ) ^ (p - 1) * h ^ (-(p - 1)))
    linarith
  exact hnorm_le.trans (hint_mono.trans hconst_le)

/-- Weakened `2 * σ ^ p * h ^ (-(p - 1))` clipping bias bound for `1 ≤ p ≤ 2`. -/
theorem norm_integral_projClosedBall_sub_le_two_mul {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Ω → E} (hg : Integrable g μ)
    {p h σ : ℝ} {v : E} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hh : 0 < h)
    (hv : ∫ ω, g ω ∂μ = v) (hv_norm : 2 * ‖v‖ ≤ h)
    (hmom : Integrable (fun ω ↦ ‖g ω - v‖ ^ p) μ) (hσ_nn : 0 ≤ σ)
    (hσ : ∫ ω, ‖g ω - v‖ ^ p ∂μ ≤ σ ^ p) :
    ‖(∫ ω, TauCeti.projClosedBall (0 : E) h (g ω) ∂μ) - v‖ ≤
      2 * σ ^ p * h ^ (-(p - 1)) := by
  have hbase := norm_integral_projClosedBall_sub_le hg hp₁ hh hv hv_norm hmom hσ_nn hσ
  have h2 : (2 : ℝ) ^ (p - 1) ≤ 2 := by
    calc
      (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hmul : (2 : ℝ) ^ (p - 1) * σ ^ p * h ^ (-(p - 1)) ≤ 2 * σ ^ p * h ^ (-(p - 1)) := by
    have hnonneg : 0 ≤ σ ^ p * h ^ (-(p - 1)) := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h2 hnonneg
  exact hbase.trans hmul

/-- Heavy-tailed clipping second-moment bound around `v` (Liu et al. 2023, Lemma 5): for
`1 ≤ p ≤ 2` and `2 * ‖v‖ ≤ h`,
`∫ ω, ‖TauCeti.projClosedBall (0 : E) h (g ω) - v‖ ^ 2 ∂μ ≤`
`(3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) * σ ^ p`. -/
theorem integral_norm_projClosedBall_sub_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : Ω → E} (hg : AEStronglyMeasurable g μ)
    {p h σ : ℝ} {v : E} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hh : 0 < h)
    (hv_norm : 2 * ‖v‖ ≤ h) (hmom : Integrable (fun ω ↦ ‖g ω - v‖ ^ p) μ)
    (_hσ_nn : 0 ≤ σ) (hσ : ∫ ω, ‖g ω - v‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖TauCeti.projClosedBall (0 : E) h (g ω) - v‖ ^ 2 ∂μ ≤
      (3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) * σ ^ p := by
  have hmem := memLp_projClosedBall hg hh.le
  have hsq_int : Integrable (fun ω ↦ ‖TauCeti.projClosedBall (0 : E) h (g ω) - v‖ ^ 2) μ :=
    (hmem.sub (memLp_const v)).norm.integrable_sq
  have hint_mono : ∫ ω, ‖TauCeti.projClosedBall (0 : E) h (g ω) - v‖ ^ 2 ∂μ ≤
      ∫ ω, (3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) * ‖g ω - v‖ ^ p ∂μ := by
    refine integral_mono hsq_int (hmom.const_mul _) fun ω ↦ ?_
    exact pointwise_norm_projClosedBall_sub_sq_le hp₁ hp₂ hh hv_norm
  have hconst_le : ∫ ω, (3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) * ‖g ω - v‖ ^ p ∂μ ≤
      (3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) * σ ^ p := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hσ (by positivity)
  exact hint_mono.trans hconst_le

/-- Heavy-tailed clipping variance bound around the clipped expectation: for `1 ≤ p ≤ 2` and
`2 * ‖v‖ ≤ h`,
`∫ ω, ‖TauCeti.projClosedBall (0 : E) h (g ω) - ∫ ω', TauCeti.projClosedBall (0 : E) h (g ω')`
`∂μ‖ ^ 2 ∂μ ≤ (3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) * σ ^ p`. -/
theorem integral_norm_projClosedBall_sub_expectation_sq_le {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : Ω → E}
    (hg : AEStronglyMeasurable g μ) {p h σ : ℝ} {v : E} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hh : 0 < h) (hv_norm : 2 * ‖v‖ ≤ h) (hmom : Integrable (fun ω ↦ ‖g ω - v‖ ^ p) μ)
    (hσ_nn : 0 ≤ σ) (hσ : ∫ ω, ‖g ω - v‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖TauCeti.projClosedBall (0 : E) h (g ω) -
        ∫ ω', TauCeti.projClosedBall (0 : E) h (g ω') ∂μ‖ ^ 2 ∂μ ≤
      (3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) * σ ^ p :=
  (integral_norm_sub_expectation_sq_le (memLp_projClosedBall hg hh.le) v).trans
    (integral_norm_projClosedBall_sub_sq_le hg hp₁ hp₂ hh hv_norm hmom hσ_nn hσ)

/-- Weakened `10 * h ^ (2 - p) * σ ^ p` clipping second-moment bound around `v` for `1 ≤ p ≤ 2`. -/
theorem integral_norm_projClosedBall_sub_sq_le_ten_mul {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : Ω → E} (hg : AEStronglyMeasurable g μ)
    {p h σ : ℝ} {v : E} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hh : 0 < h)
    (hv_norm : 2 * ‖v‖ ≤ h) (hmom : Integrable (fun ω ↦ ‖g ω - v‖ ^ p) μ)
    (hσ_nn : 0 ≤ σ) (hσ : ∫ ω, ‖g ω - v‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖TauCeti.projClosedBall (0 : E) h (g ω) - v‖ ^ 2 ∂μ ≤
      10 * h ^ (2 - p) * σ ^ p := by
  have hbase := integral_norm_projClosedBall_sub_sq_le hg hp₁ hp₂ hh hv_norm hmom hσ_nn hσ
  have h32 : (3 / 2 : ℝ) ^ (2 - p) ≤ 10 := by
    calc
      (3 / 2 : ℝ) ^ (2 - p) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 / 2 := Real.rpow_one (3 / 2)
      _ ≤ 10 := by norm_num
  have hmul : (3 / 2 : ℝ) ^ (2 - p) * h ^ (2 - p) * σ ^ p ≤ 10 * h ^ (2 - p) * σ ^ p := by
    have hnonneg : 0 ≤ h ^ (2 - p) * σ ^ p := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h32 hnonneg
  exact hbase.trans hmul

/-- Weakened `10 * h ^ (2 - p) * σ ^ p` clipping variance bound around the clipped expectation for
`1 ≤ p ≤ 2`. -/
theorem integral_norm_projClosedBall_sub_expectation_sq_le_ten_mul {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : Ω → E}
    (hg : AEStronglyMeasurable g μ) {p h σ : ℝ} {v : E} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hh : 0 < h) (hv_norm : 2 * ‖v‖ ≤ h) (hmom : Integrable (fun ω ↦ ‖g ω - v‖ ^ p) μ)
    (hσ_nn : 0 ≤ σ) (hσ : ∫ ω, ‖g ω - v‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖TauCeti.projClosedBall (0 : E) h (g ω) -
        ∫ ω', TauCeti.projClosedBall (0 : E) h (g ω') ∂μ‖ ^ 2 ∂μ ≤
      10 * h ^ (2 - p) * σ ^ p :=
  (integral_norm_sub_expectation_sq_le (memLp_projClosedBall hg hh.le) v).trans
    (integral_norm_projClosedBall_sub_sq_le_ten_mul hg hp₁ hp₂ hh hv_norm hmom hσ_nn hσ)

end Clipping

/-! ### Sharpness of the centering condition -/

section Sharpness

private lemma isProbabilityMeasure_bool_mix {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsProbabilityMeasure (a • Measure.dirac true + b • Measure.dirac false) := by
  refine ⟨?_⟩
  simp [hab]

private lemma integral_bool_mix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (f : Bool → E) :
    ∫ x, f x ∂(a • Measure.dirac true + b • Measure.dirac false) =
      a.toReal • f true + b.toReal • f false := by
  have hint_t : Integrable f (a • Measure.dirac true) :=
    (integrable_dirac (f := f) (a := true) (by simp)).smul_measure ha
  have hint_f : Integrable f (b • Measure.dirac false) :=
    (integrable_dirac (f := f) (a := false) (by simp)).smul_measure hb
  rw [integral_add_measure hint_t hint_f, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]

/-- Sharpness of the centering condition `2 * ‖v‖ ≤ h` in `norm_integral_projClosedBall_sub_le`:
under `0.1 * δ_true + 0.9 * δ_false` on `Bool` with `g true = 11 / 10`, `g false = 79 / 90`,
`v = 9 / 10`, `h = 1`, `p = 2`, and `σ = 1 / 15`, every hypothesis of
`norm_integral_projClosedBall_sub_le` — and even `‖v‖ ≤ h` — holds except `2 * ‖v‖ ≤ h`, yet the
bias bound fails (`2 / 225 < 1 / 100`). -/
theorem exists_projClosedBall_bias_counterexample_bool :
    ∃ (μ : Measure Bool), IsProbabilityMeasure μ ∧ ∃ (g : Bool → ℝ) (p h σ v : ℝ),
      Integrable g μ ∧ 1 ≤ p ∧ p ≤ 2 ∧ 0 < h ∧ ∫ ω, g ω ∂μ = v ∧ ‖v‖ ≤ h ∧
      ¬ (2 * ‖v‖ ≤ h) ∧ Integrable (fun ω ↦ ‖g ω - v‖ ^ p) μ ∧ 0 ≤ σ ∧
      ∫ ω, ‖g ω - v‖ ^ p ∂μ ≤ σ ^ p ∧
      ¬ (‖(∫ ω, TauCeti.projClosedBall (0 : ℝ) h (g ω) ∂μ) - v‖ ≤
        (2 : ℝ) ^ (p - 1) * σ ^ p * h ^ (-(p - 1))) := by
  let a : ℝ≥0∞ := 1 / 10
  let b : ℝ≥0∞ := 9 / 10
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, show (1 : ℝ≥0∞) + 9 = 10 by norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have ha_ne : a ≠ ⊤ := by dsimp [a]; finiteness
  have hb_ne : b ≠ ⊤ := by dsimp [b]; finiteness
  have ha_real : a.toReal = 1 / 10 := by
    dsimp [a]
    simp
  have hb_real : b.toReal = 9 / 10 := by
    dsimp [b]
    simp
  let μ : Measure Bool := a • Measure.dirac true + b • Measure.dirac false
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_bool_mix hab
  let g : Bool → ℝ := fun x ↦ if x then 11 / 10 else 79 / 90
  let σ : ℝ := 1 / 15
  have hg_int : Integrable g μ := Integrable.of_finite
  have hmom_int : Integrable (fun ω ↦ ‖g ω - (9 / 10 : ℝ)‖ ^ (2 : ℝ)) μ := Integrable.of_finite
  have hv : ∫ ω, g ω ∂μ = 9 / 10 := by
    rw [integral_bool_mix ha_ne hb_ne g, ha_real, hb_real]
    simp [g]
    norm_num
  have hproj_t : TauCeti.projClosedBall (0 : ℝ) 1 (11 / 10 : ℝ) = 1 := by
    rw [TauCeti.projClosedBall_of_lt_norm_sub (by norm_num)]
    norm_num
  have hproj_f : TauCeti.projClosedBall (0 : ℝ) 1 (79 / 90 : ℝ) = 79 / 90 :=
    TauCeti.projClosedBall_of_norm_sub_le (by norm_num)
  have hproj_exp : ∫ ω, TauCeti.projClosedBall (0 : ℝ) 1 (g ω) ∂μ = 89 / 100 := by
    rw [integral_bool_mix ha_ne hb_ne, ha_real, hb_real]
    simp [g, hproj_t, hproj_f]
    norm_num
  have hmom_val : ∫ ω, ‖g ω - (9 / 10 : ℝ)‖ ^ (2 : ℝ) ∂μ = σ ^ (2 : ℝ) := by
    rw [integral_bool_mix ha_ne hb_ne, ha_real, hb_real]
    simp [g, σ]
    norm_num
  refine ⟨μ, hprob, g, 2, 1, σ, 9 / 10, hg_int, by norm_num, by norm_num, by norm_num, hv,
    by norm_num, by norm_num, hmom_int, by norm_num, hmom_val.le, ?_⟩
  rw [hproj_exp]
  dsimp [σ]
  norm_num

end Sharpness

end Optimization

end
