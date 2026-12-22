/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

/-!
# Top Horizontal Line Estimate for the Gonek–Landau Explicit Formula

This module proves the uniform horizontal-line bound along `Im s = T'` (`T ≤ T' ≤ T + 1`, zero-free)
for the Gonek–Landau contour integral of `(ζ'/ζ)(s) x^s`, using the local partial-fraction expansion
of `logDeriv riemannZeta` (`RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le`), rectangular
contour shifting of individual pole terms, and Jensen's local zero-count bound.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.exists_gonek_landau_top_line_bound_of_ge`: sharper top-line
  bound `O(x * log(2T') * log log(3x))` for any zero-free height `T' ≥ 10`.
* `PaperLib.ZetaDerivativeMoments.exists_gonek_landau_top_line_bound`: uniform bound
  `‖∫_{1-c}^c (ζ'/ζ)(σ + T' * I) x^(σ + T' * I) dσ‖ ≤ C * x * log(2xT) * log log(3x)`.

## References

* S. M. Gonek, *An explicit formula of Landau and its applications to the theory of the
  zeta-function*, Contemporary Mathematics **143** (1993), 395–413, Lemma 1–2 & Theorem 1.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer-Verlag (1980), Chapter 17.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology Interval

namespace PaperLib.ZetaDerivativeMoments

private lemma rpow_one_add_inv_log_three_mul_le {x : ℝ} (hx : 1 < x) :
    x ^ (1 + 1 / Real.log (3 * x)) ≤ Real.exp 1 * x := by
  have hx_pos : 0 < x := by linarith
  have hlog3x_pos : 0 < Real.log (3 * x) := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ Real.log (3 * x) := Real.log_le_log hx_pos (by linarith)
  rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos]
  have hexp : Real.exp (Real.log x * (1 / Real.log (3 * x))) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ?_
    rw [mul_one_div, div_le_one hlog3x_pos]
    exact hlogx_le
  nlinarith

private lemma integral_two_div_add_le {α : ℝ} (hα : 0 < α) :
    ∫ t in (0 : ℝ)..1, 2 / (α + t) = 2 * Real.log (1 + 1 / α) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ 2 * Real.log (α + u)) (2 / (α + t)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : α + t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ ↦ α + u) 1 t := (hasDerivAt_id t).const_add α
    have h2 := (h1.log hpos).const_mul (2 : ℝ)
    simpa [div_eq_mul_inv] using h2
  have hcont : ContinuousOn (fun u : ℝ ↦ 2 / (α + u)) (Set.uIcc (0 : ℝ) 1) := by
    refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    linarith [hu.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable),
    add_zero, ← mul_sub, ← Real.log_div (by linarith) hα.ne']
  congr 2
  field_simp [hα.ne']

/-- Shifted-rectangle bound on `∫_{1-c}^c x^(σ + T' * I) / (σ + T' * I - ρ) dσ` for any pole
`ρ` in the open critical strip `0 < Re ρ < 1` with `Im ρ ≠ T'`. -/
private lemma norm_integral_cpow_div_sub_le {x T' : ℝ} {ρ : ℂ} (hx : 1 < x)
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) (him : ρ.im ≠ T') :
    let c : ℝ := 1 + 1 / Real.log (3 * x)
    ‖∫ σ in (1 - c)..c,
        (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)‖ ≤
      Real.exp 1 * x * (3 + 4 * (Real.log 2 + Real.log (Real.log (3 * x)))) := by
  have hx_pos : 0 < x := by linarith
  have hlog3x_gt1 : 1 < Real.log (3 * x) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  have hlog3x_pos : 0 < Real.log (3 * x) := zero_lt_one.trans hlog3x_gt1
  set c : ℝ := 1 + 1 / Real.log (3 * x)
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog3x_pos]
  have hc_lt2 : c < 2 := by
    have : 1 / Real.log (3 * x) < 1 := (div_lt_one hlog3x_pos).mpr hlog3x_gt1
    dsimp only [c]; linarith
  have hxc_le : x ^ c ≤ Real.exp 1 * x := rpow_one_add_inv_log_three_mul_le hx
  set g : ℂ → ℂ := fun z ↦ (x : ℂ) ^ z / (z - ρ)
  have hpow_diff : Differentiable ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) :=
    Differentiable.const_cpow differentiable_id (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))
  have hxc_norm : ∀ σ y : ℝ, σ ≤ c → ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp 1 * x := by
    intro σ y hσ
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    exact (Real.rpow_le_rpow_of_exponent_le hx.le hσ).trans hxc_le
  -- Bound a vertical edge `[y₁, y₁ + 1]` at `Re z = σ` with `|σ - ρ.re| ≥ 1/log(3x)`.
  have hvert_bd : ∀ (σ y₁ : ℝ),
      σ ≤ c → 1 / Real.log (3 * x) ≤ |σ - ρ.re| →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ |y₁ + t - ρ.im|) →
      ‖∫ y in y₁..(y₁ + 1), g ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp 1 * x * (2 * (Real.log 2 + Real.log (Real.log (3 * x)))) := by
    intro σ y₁ hσ hα_ge hdist
    set α : ℝ := |σ - ρ.re|
    have hα_pos : 0 < α := lt_of_lt_of_le (div_pos one_pos hlog3x_pos) hα_ge
    have h1_inv_α : 1 + 1 / α ≤ 2 * Real.log (3 * x) := by
      have hinv : 1 / α ≤ Real.log (3 * x) := by
        rw [div_le_iff₀ hα_pos]
        have := (div_le_iff₀ hlog3x_pos).mp hα_ge
        linarith
      linarith
    have hlog_bd : Real.log (1 + 1 / α) ≤ Real.log 2 + Real.log (Real.log (3 * x)) := by
      have h1 := Real.log_le_log (by positivity) h1_inv_α
      rwa [Real.log_mul two_ne_zero hlog3x_pos.ne'] at h1
    have hint_le : ‖∫ y in y₁..(y₁ + 1), g ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        ∫ t in (0 : ℝ)..1, Real.exp 1 * x * (2 / (α + t)) := by
      have hcomp : ∫ y in y₁..(y₁ + 1), g ((σ : ℂ) + (y : ℂ) * I) =
          ∫ t in (0 : ℝ)..1, g ((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I) := by
        simpa [add_comm, add_zero] using
          (intervalIntegral.integral_comp_add_left
            (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) y₁ (a := 0) (b := 1)).symm
      rw [hcomp]
      refine intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := 1) zero_le_one ?_ ?_
      · filter_upwards with t ht
        have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have hre_le : α ≤ ‖((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I) - ρ‖ := by
          have := Complex.abs_re_le_norm (((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I) - ρ)
          simpa [α] using this
        have him_le : t ≤ ‖((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I) - ρ‖ := by
          have h1 := hdist t hmem
          have h2 := Complex.abs_im_le_norm (((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I) - ρ)
          simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
            zero_add, add_zero] at h2
          exact h1.trans h2
        have hden : (α + t) / 2 ≤ ‖((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I) - ρ‖ := by linarith
        have hαt_pos : 0 < α + t := by linarith [ht.1]
        rw [show g ((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I) =
          (x : ℂ) ^ ((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I) /
            (((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I) - ρ) from rfl, norm_div]
        calc ‖(x : ℂ) ^ ((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I)‖ /
              ‖((σ : ℂ) + ((y₁ + t : ℝ) : ℂ) * I) - ρ‖
            ≤ (Real.exp 1 * x) / ((α + t) / 2) :=
              div_le_div₀ (by positivity) (hxc_norm σ (y₁ + t) hσ) (by positivity) hden
          _ = Real.exp 1 * x * (2 / (α + t)) := by field_simp [hαt_pos.ne']
      · refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul (continuousOn_const.div
          (continuousOn_const.add continuousOn_id) fun u hu ↦ ?_)
        rw [Set.uIcc_of_le zero_le_one] at hu; linarith [hu.1]
    calc ‖∫ y in y₁..(y₁ + 1), g ((σ : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ t in (0 : ℝ)..1, Real.exp 1 * x * (2 / (α + t)) := hint_le
      _ = Real.exp 1 * x * ∫ t in (0 : ℝ)..1, 2 / (α + t) :=
          intervalIntegral.integral_const_mul _ _
      _ = Real.exp 1 * x * (2 * Real.log (1 + 1 / α)) := by rw [integral_two_div_add_le hα_pos]
      _ ≤ Real.exp 1 * x * (2 * (Real.log 2 + Real.log (Real.log (3 * x)))) := by gcongr
  -- Horizontal edge at height `y` with `1 ≤ |y - ρ.im|`:
  have hhor_bd : ∀ y : ℝ, 1 ≤ |y - ρ.im| →
      ‖∫ σ in (1 - c)..c, g ((σ : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp 1 * x * 3 := by
    intro y hy
    have hpt : ∀ σ ∈ Set.uIoc (1 - c) c, ‖g ((σ : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp 1 * x := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hden : 1 ≤ ‖((σ : ℂ) + (y : ℂ) * I) - ρ‖ := by
        have h1 := Complex.abs_im_le_norm (((σ : ℂ) + (y : ℂ) * I) - ρ)
        simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero] at h1
        exact hy.trans h1
      rw [show g ((σ : ℂ) + (y : ℂ) * I) =
        (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / (((σ : ℂ) + (y : ℂ) * I) - ρ) from rfl, norm_div]
      exact (div_le_self (norm_nonneg _) hden).trans (hxc_norm σ y hσ.2)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |c - (1 - c)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
  have hc_sep : 1 / Real.log (3 * x) ≤ |c - ρ.re| := by
    rw [abs_of_pos (by linarith)]; dsimp only [c]; linarith
  have h1c_sep : 1 / Real.log (3 * x) ≤ |(1 - c) - ρ.re| := by
    rw [abs_of_neg (by linarith)]; dsimp only [c]; linarith
  -- Now split on `ρ.im < T'` vs `T' < ρ.im` and apply Cauchy-Goursat on a height-1 rectangle.
  rcases lt_or_gt_of_ne him with hlt | hgt
  · -- Shift UP to `T' + 1`.
    set z₀ : ℂ := ((1 - c : ℝ) : ℂ) + (T' : ℂ) * I
    set w₀ : ℂ := (c : ℂ) + ((T' + 1 : ℝ) : ℂ) * I
    have hdiff : DifferentiableOn ℂ g ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) := by
      intro z hz
      rw [Complex.mem_reProdIm] at hz
      have hzim : T' ≤ z.im := by
        have := hz.2
        simp only [z₀, w₀, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero] at this
        rw [Set.uIcc_of_le (by linarith : T' ≤ T' + 1)] at this
        exact this.1
      have hne : z - ρ ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im (sub_eq_zero.mp h0)
        linarith
      exact ((hpow_diff z).div ((differentiableAt_id).sub (differentiableAt_const ρ))
        hne).differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₀ w₀ hdiff
    simp only [z₀, w₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hrect
    have hsolve :
        (∫ σ in (1 - c)..c, g ((σ : ℂ) + (T' : ℂ) * I)) =
          (∫ σ in (1 - c)..c, g ((σ : ℂ) + ((T' + 1 : ℝ) : ℂ) * I)) -
          I * (∫ y in T'..(T' + 1), g ((c : ℂ) + (y : ℂ) * I)) +
          I * (∫ y in T'..(T' + 1), g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) := by
      linear_combination hrect
    have htri : ‖∫ σ in (1 - c)..c, g ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        ‖∫ σ in (1 - c)..c, g ((σ : ℂ) + ((T' + 1 : ℝ) : ℂ) * I)‖ +
        ‖∫ y in T'..(T' + 1), g ((c : ℂ) + (y : ℂ) * I)‖ +
        ‖∫ y in T'..(T' + 1), g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
      rw [hsolve]
      calc ‖_‖ ≤ ‖(∫ σ in (1 - c)..c, g ((σ : ℂ) + ((T' + 1 : ℝ) : ℂ) * I)) -
              I * (∫ y in T'..(T' + 1), g ((c : ℂ) + (y : ℂ) * I))‖ +
            ‖I * (∫ y in T'..(T' + 1), g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
        _ ≤ (‖∫ σ in (1 - c)..c, g ((σ : ℂ) + ((T' + 1 : ℝ) : ℂ) * I)‖ +
              ‖I * (∫ y in T'..(T' + 1), g ((c : ℂ) + (y : ℂ) * I))‖) +
            ‖I * (∫ y in T'..(T' + 1), g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
              gcongr; exact norm_sub_le _ _
        _ = _ := by simp
    have htop := hhor_bd (T' + 1) (by rw [abs_of_pos (by linarith)]; linarith)
    have hdist_up : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ |T' + t - ρ.im| := fun t ht ↦ by
      rw [abs_of_pos (by linarith [ht.1])]; linarith
    have hv1 := hvert_bd c T' le_rfl hc_sep hdist_up
    have hv2 := hvert_bd (1 - c) T' (by linarith) h1c_sep hdist_up
    linarith
  · -- Shift DOWN to `T' - 1`: do vertical reparametrization directly so `y = T' - t`.
    set z₀ : ℂ := ((1 - c : ℝ) : ℂ) + ((T' - 1 : ℝ) : ℂ) * I
    set w₀ : ℂ := (c : ℂ) + (T' : ℂ) * I
    have hdiff : DifferentiableOn ℂ g ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) := by
      intro z hz
      rw [Complex.mem_reProdIm] at hz
      have hzim : z.im ≤ T' := by
        have := hz.2
        simp only [z₀, w₀, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero] at this
        rw [Set.uIcc_of_le (by linarith : T' - 1 ≤ T')] at this
        exact this.2
      have hne : z - ρ ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im (sub_eq_zero.mp h0)
        linarith
      exact ((hpow_diff z).div ((differentiableAt_id).sub (differentiableAt_const ρ))
        hne).differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₀ w₀ hdiff
    simp only [z₀, w₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hrect
    have hsolve :
        (∫ σ in (1 - c)..c, g ((σ : ℂ) + (T' : ℂ) * I)) =
          (∫ σ in (1 - c)..c, g ((σ : ℂ) + ((T' - 1 : ℝ) : ℂ) * I)) +
          I * (∫ y in (T' - 1)..T', g ((c : ℂ) + (y : ℂ) * I)) -
          I * (∫ y in (T' - 1)..T', g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)) := by
      linear_combination -hrect
    have htri : ‖∫ σ in (1 - c)..c, g ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        ‖∫ σ in (1 - c)..c, g ((σ : ℂ) + ((T' - 1 : ℝ) : ℂ) * I)‖ +
        ‖∫ y in (T' - 1)..T', g ((c : ℂ) + (y : ℂ) * I)‖ +
        ‖∫ y in (T' - 1)..T', g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
      rw [hsolve]
      calc ‖_‖ ≤ ‖(∫ σ in (1 - c)..c, g ((σ : ℂ) + ((T' - 1 : ℝ) : ℂ) * I)) +
              I * (∫ y in (T' - 1)..T', g ((c : ℂ) + (y : ℂ) * I))‖ +
            ‖I * (∫ y in (T' - 1)..T', g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_sub_le _ _
        _ ≤ (‖∫ σ in (1 - c)..c, g ((σ : ℂ) + ((T' - 1 : ℝ) : ℂ) * I)‖ +
              ‖I * (∫ y in (T' - 1)..T', g ((c : ℂ) + (y : ℂ) * I))‖) +
            ‖I * (∫ y in (T' - 1)..T', g (((1 - c : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
              gcongr; exact norm_add_le _ _
        _ = _ := by simp
    have hbot := hhor_bd (T' - 1) (by rw [abs_of_neg (by linarith)]; linarith)
    have hv_down : ∀ σ : ℝ, σ ≤ c → 1 / Real.log (3 * x) ≤ |σ - ρ.re| →
        ‖∫ y in (T' - 1)..T', g ((σ : ℂ) + (y : ℂ) * I)‖ ≤
          Real.exp 1 * x * (2 * (Real.log 2 + Real.log (Real.log (3 * x)))) := by
      intro σ hσ hα_ge
      set α : ℝ := |σ - ρ.re|
      have hα_pos : 0 < α := lt_of_lt_of_le (div_pos one_pos hlog3x_pos) hα_ge
      have h1_inv_α : 1 + 1 / α ≤ 2 * Real.log (3 * x) := by
        have hinv : 1 / α ≤ Real.log (3 * x) := by
          rw [div_le_iff₀ hα_pos]
          have := (div_le_iff₀ hlog3x_pos).mp hα_ge
          linarith
        linarith
      have hlog_bd : Real.log (1 + 1 / α) ≤ Real.log 2 + Real.log (Real.log (3 * x)) := by
        have h1 := Real.log_le_log (by positivity) h1_inv_α
        rwa [Real.log_mul two_ne_zero hlog3x_pos.ne'] at h1
      have hcomp : ∫ y in (T' - 1)..T', g ((σ : ℂ) + (y : ℂ) * I) =
          ∫ t in (0 : ℝ)..1, g ((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I) := by
        have h1 := intervalIntegral.integral_comp_sub_left
          (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) T' (a := 0) (b := 1)
        rw [sub_zero] at h1
        exact h1.symm
      have hint_le : ‖∫ y in (T' - 1)..T', g ((σ : ℂ) + (y : ℂ) * I)‖ ≤
          ∫ t in (0 : ℝ)..1, Real.exp 1 * x * (2 / (α + t)) := by
        rw [hcomp]
        refine intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := 1) zero_le_one ?_ ?_
        · filter_upwards with t ht
          have hre_le : α ≤ ‖((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I) - ρ‖ := by
            have := Complex.abs_re_le_norm (((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I) - ρ)
            simpa [α] using this
          have him_le : t ≤ ‖((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I) - ρ‖ := by
            have h2 := Complex.abs_im_le_norm (((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I) - ρ)
            simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
              zero_add] at h2
            rw [abs_of_neg (by linarith [ht.1])] at h2
            linarith
          have hden : (α + t) / 2 ≤ ‖((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I) - ρ‖ := by linarith
          have hαt_pos : 0 < α + t := by linarith [ht.1]
          rw [show g ((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I) =
            (x : ℂ) ^ ((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I) /
              (((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I) - ρ) from rfl, norm_div]
          calc ‖(x : ℂ) ^ ((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I)‖ /
                ‖((σ : ℂ) + ((T' - t : ℝ) : ℂ) * I) - ρ‖
              ≤ (Real.exp 1 * x) / ((α + t) / 2) :=
                div_le_div₀ (by positivity) (hxc_norm σ (T' - t) hσ) (by positivity) hden
            _ = Real.exp 1 * x * (2 / (α + t)) := by field_simp [hαt_pos.ne']
        · refine ContinuousOn.intervalIntegrable ?_
          refine continuousOn_const.mul (continuousOn_const.div
            (continuousOn_const.add continuousOn_id) fun u hu ↦ ?_)
          rw [Set.uIcc_of_le zero_le_one] at hu; linarith [hu.1]
      calc ‖∫ y in (T' - 1)..T', g ((σ : ℂ) + (y : ℂ) * I)‖
          ≤ ∫ t in (0 : ℝ)..1, Real.exp 1 * x * (2 / (α + t)) := hint_le
        _ = Real.exp 1 * x * ∫ t in (0 : ℝ)..1, 2 / (α + t) :=
            intervalIntegral.integral_const_mul _ _
        _ = Real.exp 1 * x * (2 * Real.log (1 + 1 / α)) := by rw [integral_two_div_add_le hα_pos]
        _ ≤ Real.exp 1 * x * (2 * (Real.log 2 + Real.log (Real.log (3 * x)))) := by gcongr
    have hv1 := hv_down c le_rfl hc_sep
    have hv2 := hv_down (1 - c) (by linarith) h1c_sep
    linarith

/-- Uniform top-horizontal-line bound along `Im s = T'` (`10 ≤ T'`, zero-free):
`‖∫_{1-c}^c (ζ'/ζ)(σ + T' * I) x^(σ + T' * I) dσ‖ ≤ C * x * log(2T') * log log(3x)`. -/
theorem exists_gonek_landau_top_line_bound_of_ge :
    ∃ C > 0, ∀ {x T' : ℝ}, 1 < x → 10 ≤ T' →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T') →
      let c : ℝ := 1 + 1 / Real.log (3 * x)
      ‖∫ σ in (1 - c)..c,
          logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I) *
            (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        C * x * Real.log (2 * T') * Real.log (Real.log (3 * x)) := by
  obtain ⟨C₀, hC₀, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₁, hC₁, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  have hll3_pos : 0 < Real.log (Real.log 3) :=
    Real.log_pos (by
      have h : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h)
  set K : ℝ := (3 * Real.exp 1 * (C₀ + 1) + C₁ * Real.exp 1 * (3 + 4 * Real.log 2)) /
      Real.log (Real.log 3) + 4 * C₁ * Real.exp 1
  refine ⟨K, by positivity, fun {x T'} hx1 hT' hnozero ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog3x_gt1 : 1 < Real.log (3 * x) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  have hlog3x_pos : 0 < Real.log (3 * x) := zero_lt_one.trans hlog3x_gt1
  set c : ℝ := 1 + 1 / Real.log (3 * x)
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog3x_pos]
  have hc_lt2 : c < 2 := by
    have : 1 / Real.log (3 * x) < 1 := (div_lt_one hlog3x_pos).mpr hlog3x_gt1
    dsimp only [c]; linarith
  have hxc_le : x ^ c ≤ Real.exp 1 * x := rpow_one_add_inv_log_three_mul_le hx1
  have hll3x_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * x)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))
  have hll3x_pos : 0 < Real.log (Real.log (3 * x)) := hll3_pos.trans_le hll3x_ge
  have h1_le_ll : 1 ≤ Real.log (Real.log (3 * x)) / Real.log (Real.log 3) :=
    (one_le_div hll3_pos).mpr hll3x_ge
  have hlogT'_le : Real.log (|T'| + 2) ≤ Real.log (2 * T') := by
    rw [abs_of_pos (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlogT'_gt1 : 1 < Real.log (|T'| + 2) := by
    rw [abs_of_pos (by linarith)]
    have h : Real.exp 1 < T' + 2 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  set S : Finset ℂ := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (T' : ℂ) * I) 4
  have hρ_props : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ T' := by
    intro ρ hρ
    obtain ⟨hmem, hζ₁⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
    have hdist : ‖ρ - ((2 : ℂ) + (T' : ℂ) * I)‖ ≤ 4 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    have him_ge : 6 ≤ ρ.im := by
      have h1 := Complex.abs_im_le_norm (ρ - ((2 : ℂ) + (T' : ℂ) * I))
      simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add, im_ofNat] at h1
      linarith [(abs_le.mp (h1.trans hdist)).1]
    have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_im] at him_ge; linarith
    have hζ : riemannZeta ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hζ₁
    have hre0 : 0 < ρ.re := by
      by_contra h; push Not at h
      obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h).mp hζ
      have : ρ.im = 0 := by simp [hn]
      linarith
    have hre1 : ρ.re < 1 := by
      by_contra h; push Not at h
      exact riemannZeta_ne_zero_of_one_le_re h hζ
    exact ⟨hre0, hre1, hnozero ρ hζ⟩
  set R : ℂ → ℂ := fun s ↦ logDeriv riemannZeta s -
    ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)
  have hR_bd : ∀ σ ∈ Set.Icc (1 - c) c,
      ‖R ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ (C₀ + 1) * Real.log (|T'| + 2) := by
    intro σ hσ
    set s : ℂ := (σ : ℂ) + (T' : ℂ) * I
    have hs_ball : s ∈ closedBall ((2 : ℂ) + (T' : ℂ) * I) 3 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : s - ((2 : ℂ) + (T' : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) := by
        dsimp only [s]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hσ.2])]
      linarith [hσ.1]
    have hs1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp [s] at this; linarith
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hnozero s h0 (by simp [s])
    have h1 := hpf T' s hs_ball hs1 hζs
    have hinv : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have hge : 1 ≤ ‖s - 1‖ := by
        have := Complex.abs_im_le_norm (s - 1)
        simp only [s, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero, one_im, sub_zero] at this
        rw [abs_of_pos (by linarith : 0 < T')] at this
        linarith
      exact inv_le_one_of_one_le₀ hge
    have hR_eq : R s = (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) - (s - 1)⁻¹ := by
      dsimp only [R]; ring
    rw [hR_eq]
    calc ‖_‖ ≤ ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
            ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ + ‖(s - 1)⁻¹‖ := norm_sub_le _ _
      _ ≤ C₀ * Real.log (|T'| + 2) + 1 := by linarith
      _ ≤ C₀ * Real.log (|T'| + 2) + Real.log (|T'| + 2) := by linarith
      _ = (C₀ + 1) * Real.log (|T'| + 2) := by ring
  -- Split `logDeriv ζ * x^s = R * x^s + ∑_{ρ ∈ S} m_ρ * (x^s / (s - ρ))`.
  have hpow_cont : Continuous (fun σ : ℝ ↦ (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)) :=
    (Differentiable.const_cpow differentiable_id
      (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).continuous.comp (by fun_prop)
  have hterm_int : ∀ ρ ∈ S, IntervalIntegrable
      (fun σ : ℝ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)))
      volume (1 - c) c := by
    intro ρ hρ
    have him := (hρ_props ρ hρ).2.2
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (hpow_cont.continuousOn.div
      ((Continuous.continuousOn (by fun_prop)).sub continuousOn_const) fun σ _ h0 ↦ ?_)
    have := congrArg Complex.im (sub_eq_zero.mp h0)
    simp at this
    exact him this.symm
  have hlog_cont : ContinuousOn
      (fun σ : ℝ ↦ logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)) (Set.uIcc (1 - c) c) := by
    intro σ _
    set s : ℂ := (σ : ℂ) + (T' : ℂ) * I
    have hs1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp [s] at this; linarith
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hnozero s h0 (by simp [s])
    have han : AnalyticAt ℂ (logDeriv riemannZeta) s := by
      have hfun : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z :=
        funext fun z ↦ logDeriv_apply riemannZeta z
      rw [hfun]
      exact (analyticOn_riemannZeta s hs1).deriv.div (analyticOn_riemannZeta s hs1) hζs
    have hcont_lin : Continuous (fun u : ℝ ↦ (u : ℂ) + (T' : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hca : ContinuousAt (fun u : ℝ ↦ logDeriv riemannZeta ((u : ℂ) + (T' : ℂ) * I)) σ :=
      ContinuousAt.comp (g := logDeriv riemannZeta) (f := fun u : ℝ ↦ (u : ℂ) + (T' : ℂ) * I)
        han.continuousAt hcont_lin.continuousAt
    exact hca.continuousWithinAt
  have hR_int : IntervalIntegrable
      (fun σ : ℝ ↦ R ((σ : ℂ) + (T' : ℂ) * I) * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I))
      volume (1 - c) c := by
    have heq : (fun σ : ℝ ↦ R ((σ : ℂ) + (T' : ℂ) * I) * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)) =
        fun σ : ℝ ↦ logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I) *
            (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) -
          ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)) := by
      ext σ; dsimp only [R]; rw [sub_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun ρ _ ↦ by ring
    rw [heq]
    have hsum_int : IntervalIntegrable
        (fun σ : ℝ ↦ ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)))
        volume (1 - c) c := by
      convert IntervalIntegrable.sum S hterm_int using 1
      ext σ; simp
    exact (hlog_cont.mul hpow_cont.continuousOn).intervalIntegrable.sub hsum_int
  have hsplit_int :
      (∫ σ in (1 - c)..c, logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)) =
        (∫ σ in (1 - c)..c, R ((σ : ℂ) + (T' : ℂ) * I) * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)) +
        ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ∫ σ in (1 - c)..c, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) /
            (((σ : ℂ) + (T' : ℂ) * I) - ρ) := by
    have hfun : (fun σ : ℝ ↦ logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)) =
        fun σ : ℝ ↦ R ((σ : ℂ) + (T' : ℂ) * I) * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) +
          ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)) := by
      ext σ; dsimp only [R]; rw [sub_mul, Finset.sum_mul]
      have hterm_eq : ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (((σ : ℂ) + (T' : ℂ) * I) - ρ) *
          (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) =
          ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)) :=
        Finset.sum_congr rfl fun ρ _ ↦ by ring
      rw [hterm_eq, sub_add_cancel]
    have hsum_int : IntervalIntegrable
        (fun σ : ℝ ↦ ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)))
        volume (1 - c) c := by
      convert IntervalIntegrable.sum S hterm_int using 1
      ext σ; simp
    rw [hfun, intervalIntegral.integral_add hR_int hsum_int,
      intervalIntegral.integral_finsetSum hterm_int]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ intervalIntegral.integral_const_mul _ _
  -- Bound the remainder integral `‖∫ R * x^s‖`.
  have hR_int_bd :
      ‖∫ σ in (1 - c)..c, R ((σ : ℂ) + (T' : ℂ) * I) * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        3 * Real.exp 1 * (C₀ + 1) * x * Real.log (2 * T') := by
    have hpt : ∀ σ ∈ Set.uIoc (1 - c) c,
        ‖R ((σ : ℂ) + (T' : ℂ) * I) * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
          Real.exp 1 * (C₀ + 1) * x * Real.log (2 * T') := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have h1 := hR_bd σ ⟨hσ.1.le, hσ.2⟩
      have h2 : ‖(x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ Real.exp 1 * x := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        exact (Real.rpow_le_rpow_of_exponent_le hx1.le hσ.2).trans hxc_le
      rw [norm_mul]
      calc ‖R ((σ : ℂ) + (T' : ℂ) * I)‖ * ‖(x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖
          ≤ ((C₀ + 1) * Real.log (|T'| + 2)) * (Real.exp 1 * x) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ ((C₀ + 1) * Real.log (2 * T')) * (Real.exp 1 * x) := by gcongr
        _ = Real.exp 1 * (C₀ + 1) * x * Real.log (2 * T') := by ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |c - (1 - c)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hlog2T'_pos : 0 < Real.log (2 * T') := Real.log_pos (by linarith)
    calc _ ≤ Real.exp 1 * (C₀ + 1) * x * Real.log (2 * T') * |c - (1 - c)| := h1
      _ ≤ Real.exp 1 * (C₀ + 1) * x * Real.log (2 * T') * 3 := by gcongr
      _ = 3 * Real.exp 1 * (C₀ + 1) * x * Real.log (2 * T') := by ring
  -- Bound the sum of pole integrals over `ρ ∈ S`.
  have hS_bd :
      ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ∫ σ in (1 - c)..c, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) /
            (((σ : ℂ) + (T' : ℂ) * I) - ρ)‖ ≤
        C₁ * Real.exp 1 * (3 + 4 * Real.log 2) * x * Real.log (2 * T') +
        4 * C₁ * Real.exp 1 * (x * Real.log (2 * T') * Real.log (Real.log (3 * x))) := by
    have hsum_ord : (∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ)) ≤ C₁ * Real.log (2 * T') := by
      have h1 := hcnt T'
      have hcast : ((∑ ρ ∈ S, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) =
          ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) := by push_cast; rfl
      rw [hcast] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlogT'_le hC₁.le)
    calc ‖∑ ρ ∈ S, _‖
        ≤ ∑ ρ ∈ S, ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ∫ σ in (1 - c)..c, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) /
              (((σ : ℂ) + (T' : ℂ) * I) - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            (Real.exp 1 * x * (3 + 4 * (Real.log 2 + Real.log (Real.log (3 * x))))) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
          obtain ⟨hre0, hre1, him⟩ := hρ_props ρ hρ
          exact mul_le_mul_of_nonneg_left
            (norm_integral_cpow_div_sub_le hx1 hre0 hre1 him) (Nat.cast_nonneg _)
      _ = (∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ)) *
            (Real.exp 1 * x * (3 + 4 * (Real.log 2 + Real.log (Real.log (3 * x))))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (C₁ * Real.log (2 * T')) *
            (Real.exp 1 * x * (3 + 4 * (Real.log 2 + Real.log (Real.log (3 * x))))) := by
          have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
          gcongr
      _ = _ := by ring
  have htri : ‖∫ σ in (1 - c)..c, logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I) *
        (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
      (3 * Real.exp 1 * (C₀ + 1) + C₁ * Real.exp 1 * (3 + 4 * Real.log 2)) *
        x * Real.log (2 * T') +
      4 * C₁ * Real.exp 1 * (x * Real.log (2 * T') * Real.log (Real.log (3 * x))) := by
    rw [hsplit_int]
    have hadd := norm_add_le
      (∫ σ in (1 - c)..c, R ((σ : ℂ) + (T' : ℂ) * I) * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I))
      (∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        ∫ σ in (1 - c)..c, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ))
    linarith
  have hconst_le :
      (3 * Real.exp 1 * (C₀ + 1) + C₁ * Real.exp 1 * (3 + 4 * Real.log 2)) *
          x * Real.log (2 * T') ≤
        ((3 * Real.exp 1 * (C₀ + 1) + C₁ * Real.exp 1 * (3 + 4 * Real.log 2)) /
          Real.log (Real.log 3)) *
          (x * Real.log (2 * T') * Real.log (Real.log (3 * x))) := by
    have hlog2T'_pos : 0 < Real.log (2 * T') := Real.log_pos (by linarith)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    calc _ = (3 * Real.exp 1 * (C₀ + 1) + C₁ * Real.exp 1 * (3 + 4 * Real.log 2)) *
              x * Real.log (2 * T') * 1 := by ring
      _ ≤ (3 * Real.exp 1 * (C₀ + 1) + C₁ * Real.exp 1 * (3 + 4 * Real.log 2)) *
              x * Real.log (2 * T') *
              (Real.log (Real.log (3 * x)) / Real.log (Real.log 3)) := by gcongr
      _ = _ := by ring
  have hK_eq : K * x * Real.log (2 * T') * Real.log (Real.log (3 * x)) =
      ((3 * Real.exp 1 * (C₀ + 1) + C₁ * Real.exp 1 * (3 + 4 * Real.log 2)) /
        Real.log (Real.log 3)) *
        (x * Real.log (2 * T') * Real.log (Real.log (3 * x))) +
      4 * C₁ * Real.exp 1 * (x * Real.log (2 * T') * Real.log (Real.log (3 * x))) := by
    dsimp only [K]; ring
  linarith

/-- Uniform top-horizontal-line bound along `Im s = T'` (`T ≤ T' ≤ T + 1`, `T ≥ 10`, zero-free):
`‖∫_{1-c}^c (ζ'/ζ)(σ + T' * I) x^(σ + T' * I) dσ‖ ≤ C * x * log(2xT) * log log(3x)`. -/
theorem exists_gonek_landau_top_line_bound :
    ∃ C > 0, ∀ {x T T' : ℝ}, 1 < x → 10 ≤ T → T ≤ T' → T' ≤ T + 1 →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T') →
      let c : ℝ := 1 + 1 / Real.log (3 * x)
      ‖∫ σ in (1 - c)..c,
          logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I) *
            (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
  obtain ⟨C, hC, hbd⟩ := exists_gonek_landau_top_line_bound_of_ge
  refine ⟨2 * C, by positivity, fun {x T T'} hx1 hT _ hT'1 hnozero ↦ ?_⟩
  have hT'10 : 10 ≤ T' := by linarith
  have hmain := hbd hx1 hT'10 hnozero
  have hlog2T_gt1 : 1 < Real.log (2 * T) := by
    have h : Real.exp 1 < 2 * T := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    simpa [Real.log_exp] using Real.log_lt_log two_pos h
  have hlog_le : Real.log (2 * T') ≤ 2 * Real.log (2 * x * T) := by
    calc Real.log (2 * T')
        ≤ Real.log (2 * (2 * T)) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log (2 * T) := Real.log_mul two_ne_zero (by linarith)
      _ ≤ 2 * Real.log (2 * T) := by linarith
      _ ≤ 2 * Real.log (2 * x * T) := by gcongr; nlinarith
  have hll3x_nn : 0 ≤ Real.log (Real.log (3 * x)) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    have h1 : 1 < Real.log (3 * x) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
    exact Real.log_nonneg h1.le
  calc ‖∫ σ in (1 - (1 + 1 / Real.log (3 * x)))..(1 + 1 / Real.log (3 * x)),
          logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I) *
            (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖
      ≤ C * x * Real.log (2 * T') * Real.log (Real.log (3 * x)) := hmain
    _ ≤ C * x * (2 * Real.log (2 * x * T)) * Real.log (Real.log (3 * x)) := by gcongr
    _ = 2 * C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by ring


end PaperLib.ZetaDerivativeMoments
