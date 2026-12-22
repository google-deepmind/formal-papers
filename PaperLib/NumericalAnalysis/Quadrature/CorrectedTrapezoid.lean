/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal

import PaperLib.NumericalAnalysis.Quadrature.SimpsonBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Oscillation-Bounded Trapezoidal and Corrected Trapezoidal Quadrature

This module develops oscillation-bounded error estimates for single-panel and composite
trapezoidal quadrature, sharp $L^1$ Peano kernel optimality of the composite trapezoidal weights
among normalized first-order derivative rules, and Peano-kernel error analysis for the corrected
trapezoidal rule:

1. **Automatic integrability of bounded interior derivatives**:
   `PaperLib.Quadrature.intervalIntegrable_of_hasDerivAt_Ioo_bounds` derives interval
   integrability of $f'$ on $[a, b]$ from interior differentiability and boundedness on $(a, b)$.
2. **Composite oscillation and shifted-Lipschitz trapezoidal bounds**:
   `PaperLib.Quadrature.abs_integral_sub_compositeTrapezoidal_le_shifted_lip`,
   `PaperLib.Quadrature.abs_integral_sub_compositeTrapezoidal_le_oscillation`, and
   `PaperLib.Quadrature.abs_integral_sub_trapezoidalRule_le_oscillation`.
3. **Normalized Peano kernel and weight optimality**:
   `PaperLib.Quadrature.weightedTaylorPeanoKernel` and
   `PaperLib.Quadrature.compositeTrapezoidalWeight`, together with the sharp $L^1$ lower bound
   $1 / (4n)$, the uniqueness characterization (`1 / (4n)` iff weights are trapezoidal), and the
   Peano identity `PaperLib.Quadrature.integral_sub_weighted_eq_peano`.
4. **Corrected trapezoidal rule and Cheng–Sun bound**:
   `PaperLib.Quadrature.correctedTrapezoidal` and
   `PaperLib.Quadrature.correctedTrapezoidalPeanoKernel` (zero mean and $L^1$ norm
   $(b - a)^3 / (18\sqrt{3})$), cubic polynomial exactness, Peano identity, sharp Cheng–Sun bound
   $(b - a)^3 / (36\sqrt{3}) \cdot (M_2 - m_2)$ and $1 / 48$ corollary, equal-endpoint /
   periodic reductions, and sharpness and quartic witnesses.

## Main definitions

- `PaperLib.Quadrature.weightedTaylorPeanoKernel`: piecewise linear normalized first-order Peano
  kernel supported on `[0, 1)`.
- `PaperLib.Quadrature.compositeTrapezoidalWeight`: `k`-th weight of the `n`-panel composite
  trapezoidal rule on `[0, 1]`.
- `PaperLib.Quadrature.correctedTrapezoidal`: endpoint-derivative-corrected trapezoidal quadrature
  rule `Q_CT(f, f'; a, b)`.
- `PaperLib.Quadrature.correctedTrapezoidalPeanoKernel`: quadratic zero-mean Peano kernel for
  `PaperLib.Quadrature.correctedTrapezoidal`.

## Main results

- `PaperLib.Quadrature.intervalIntegrable_of_hasDerivAt_Ioo_bounds`,
  `PaperLib.Quadrature.abs_integral_sub_compositeTrapezoidal_le_shifted_lip`,
  `PaperLib.Quadrature.abs_integral_sub_compositeTrapezoidal_le_oscillation`,
  `PaperLib.Quadrature.abs_integral_sub_trapezoidalRule_le_oscillation`: automatic integrability
  and composite/single-panel trapezoidal oscillation bounds.
- `PaperLib.Quadrature.sum_compositeTrapezoidalWeight`,
  `PaperLib.Quadrature.mul_sum_compositeTrapezoidalWeight_eq_compositeTrapezoidal`,
  `PaperLib.Quadrature.one_div_four_mul_le_integral_abs_weightedTaylorPeanoKernel`,
  `PaperLib.Quadrature.integral_abs_weightedTaylorPeanoKernel_eq_iff`,
  `PaperLib.Quadrature.integral_sub_weighted_eq_peano`: weight normalization, sharp $1/(4n)$
  $L^1$ Peano kernel optimality, and weighted Peano identity.
- `PaperLib.Quadrature.correctedTrapezoidal_cubic_poly`,
  `PaperLib.Quadrature.integral_correctedTrapezoidalPeanoKernel`,
  `PaperLib.Quadrature.integral_abs_correctedTrapezoidalPeanoKernel`,
  `PaperLib.Quadrature.integral_sub_correctedTrapezoidal_eq_peano`,
  `PaperLib.Quadrature.abs_integral_sub_correctedTrapezoidal_le_chengSun`,
  `PaperLib.Quadrature.abs_integral_sub_correctedTrapezoidal_le`,
  `PaperLib.Quadrature.abs_integral_sub_trapezoidalRule_le_of_deriv_eq`,
  `PaperLib.Quadrature.abs_integral_sub_trapezoidalRule_le_periodic`,
  `PaperLib.Quadrature.chengSun_const_lt_forty_eighth`: cubic exactness, kernel moments, Peano
  representation, Cheng–Sun $1/(36\sqrt{3})$ and $1/48$ oscillation bounds, and periodic
  trapezoidal reductions.
- `PaperLib.Quadrature.exists_contDiff_trapezoidalRule_oscillation_gt`,
  `PaperLib.Quadrature.integral_pow_four_sub_correctedTrapezoidal`,
  `PaperLib.Quadrature.one_div_thirty_lt_quartic_chengSun_bound`: smooth saturation of the
  $1/8$ oscillation constant and exact quartic error benchmark.

## References

- H. Braß and K. Petras, *Quadrature Theory*, American Mathematical Society, 2011,
  `doi:10.1090/surv/178`.
- P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, Academic Press, 1984,
  ISBN `9780122063602`, `doi:10.1016/c2013-0-10566-1`.
- S. Kapur and V. Rokhlin, *High-Order Corrected Trapezoidal Quadrature Rules for Singular
  Functions*, SIAM J. Numer. Anal. **34** (1997), no. 4, 1331–1356,
  `doi:10.1137/s0036142995287847`.
- S. S. Dragomir, J. E. Pečarić, and S. Wang, *The unified treatment of trapezoid, Simpson, and
  Ostrowski type inequality for monotonic mappings and applications*, Math. Comput. Modelling
  **31** (2000), no. 6–7, 61–70, `doi:10.1016/s0895-7177(00)00046-7`.
- J. C. Aguilar and Y. Chen, *High-order corrected trapezoidal quadrature rules for functions with
  a logarithmic singularity in 2-D*, Comput. Math. Appl. **44** (2002), no. 8–9, 1031–1039,
  `doi:10.1016/s0898-1221(02)00212-2`.
* Joel Chaskalovic, Hessam Jamshidipour, *A New First Order Taylor-like Theorem With An
  Optimized Reduced Remainder*, arXiv:2112.14162 (2021) (source licensed under CC BY 4.0).

## Tags

numerical quadrature, trapezoidal rule, corrected trapezoidal rule, Peano kernel, oscillation bound
-/

public section
noncomputable section

open MeasureTheory Set intervalIntegral
open Quadrature (aestronglyMeasurable_of_hasDerivAt_Ioo)

namespace PaperLib.Quadrature

/-! ### 1. Automatic Integrability of Bounded Interior Derivatives -/

section AutoIntegrable

/-- Bounded interior derivatives on `(a, b)` (`a ≤ b`) are interval-integrable on `[a, b]`. -/
theorem intervalIntegrable_of_hasDerivAt_Ioo_bounds {f f' : ℝ → ℝ} {a b m M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hm : ∀ x ∈ Ioo a b, m ≤ f' x) (hM : ∀ x ∈ Ioo a b, f' x ≤ M) :
    IntervalIntegrable f' volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas : AEStronglyMeasurable f' (volume.restrict (Ioc a b)) := by
    simpa [add_sub_cancel] using aestronglyMeasurable_of_hasDerivAt_Ioo (a := a) (h := b - a)
      (by simpa [add_sub_cancel] using hf)
  refine (intervalIntegrable_const (c := max |m| |M|) (a := a) (b := b)).1.mono' hmeas ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le m, le_max_left |m| |M|, hm x hx],
    by linarith [le_abs_self M, le_max_right |m| |M|, hM x hx]⟩

end AutoIntegrable

/-! ### 2. Composite Oscillation Trapezoidal Error Bounds -/

section CompositeOscillation

private lemma integral_mono_on_Ioo {u v : ℝ} {F G : ℝ → ℝ} (huv : u ≤ v)
    (hF : IntervalIntegrable F volume u v) (hG : IntervalIntegrable G volume u v)
    (hle : ∀ t ∈ Ioo u v, F t ≤ G t) : (∫ t in u..v, F t) ≤ ∫ t in u..v, G t := by
  refine intervalIntegral.integral_mono_ae_restrict huv hF hG ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact ae_restrict_of_forall_mem measurableSet_Ioo hle

private lemma integral_const_sub_id (u v c : ℝ) :
    ∫ t in u..v, (c - t) = (c * v - v ^ 2 / 2) - (c * u - u ^ 2 / 2) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ c * t - t ^ 2 / 2)
    (fun t _ ↦ by
      convert ((hasDerivAt_id' t).const_mul c).sub ((hasDerivAt_pow 2 t).div_const 2) using 1; ring)
    ((continuous_const.sub continuous_id).intervalIntegrable u v)

private lemma integral_id_sub_const (u v c : ℝ) :
    ∫ t in u..v, (t - c) = (v ^ 2 / 2 - c * v) - (u ^ 2 / 2 - c * u) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2 / 2 - c * t)
    (fun t _ ↦ by
      convert ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id' t).const_mul c) using 1; ring)
    ((continuous_id.sub continuous_const).intervalIntegrable u v)

private lemma abs_integral_sub_trapezoidalRule_le_lip {g : ℝ → ℝ} {u v L : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn g (Icc u v))
    (hlip : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |g x - g y| ≤ L * |x - y|) :
    |(∫ x in u..v, g x) - trapezoidalRule g u v| ≤ L * (v - u) ^ 2 / 4 := by
  set m : ℝ := (u + v) / 2; set d : ℝ := (v - u) / 2
  have hum : u ≤ m := by dsimp [m]; linarith
  have hmv : m ≤ v := by dsimp [m]; linarith
  have hsub1 : Icc u m ⊆ Icc u v := Icc_subset_Icc_right hmv
  have hsub2 : Icc m v ⊆ Icc u v := Icc_subset_Icc_left hum
  have hint1 : IntervalIntegrable g volume u m := (hcont.mono hsub1).intervalIntegrable_of_Icc hum
  have hint2 : IntervalIntegrable g volume m v := (hcont.mono hsub2).intervalIntegrable_of_Icc hmv
  -- Step 1: Split the error around the midpoint `m` as `(g x - g u)` plus `(g x - g v)`
  have herr : (∫ x in u..v, g x) - trapezoidalRule g u v =
      (∫ x in u..m, (g x - g u)) + ∫ x in m..v, (g x - g v) := by
    rw [(intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm,
      intervalIntegral.integral_sub hint1 intervalIntegrable_const,
      intervalIntegral.integral_sub hint2 intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      trapezoidalRule_def]; dsimp [m]; ring
  -- Step 2: Bound each half-panel integral by `L * d^2 / 2` using the Lipschitz condition
  have h1 : |∫ x in u..m, (g x - g u)| ≤ L * d ^ 2 / 2 := by
    have hm1 := intervalIntegral.integral_mono_on hum (hint1.sub intervalIntegrable_const).abs
      ((by fun_prop : Continuous fun x : ℝ ↦ L * (x - u)).intervalIntegrable u m) fun x hx ↦ by
        have h := hlip x (hsub1 hx) u (left_mem_Icc.mpr huv)
        rwa [abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
    rw [intervalIntegral.integral_const_mul, integral_id_sub_const] at hm1
    exact (intervalIntegral.abs_integral_le_integral_abs hum).trans
      (hm1.trans_eq (by dsimp [m, d]; ring))
  have h2 : |∫ x in m..v, (g x - g v)| ≤ L * d ^ 2 / 2 := by
    have hm2 := intervalIntegral.integral_mono_on hmv (hint2.sub intervalIntegrable_const).abs
      ((by fun_prop : Continuous fun x : ℝ ↦ L * (v - x)).intervalIntegrable m v) fun x hx ↦ by
        have h := hlip x (hsub2 hx) v (right_mem_Icc.mpr huv)
        rwa [abs_sub_comm x v, abs_of_nonneg (sub_nonneg.mpr hx.2)] at h
    rw [intervalIntegral.integral_const_mul, integral_const_sub_id] at hm2
    exact (intervalIntegral.abs_integral_le_integral_abs hmv).trans
      (hm2.trans_eq (by dsimp [m, d]; ring))
  rw [herr]; exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [d]; ring))

/-- **Composite shifted-Lipschitz trapezoidal error bound**: for `a ≤ b`, `0 < n`, `f` continuous
on `[a, b]`, and `x ↦ f x - μ * x` `L`-Lipschitz on `[a, b]` (`0 ≤ L`),
`|(∫ x in a..b, f x) - compositeTrapezoidal f a b n| ≤ L * (b - a) ^ 2 / (4 * n)`. -/
theorem abs_integral_sub_compositeTrapezoidal_le_shifted_lip {f : ℝ → ℝ} {a b μ L : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : 0 < n) (hcont : ContinuousOn f (Icc a b)) (_hL : 0 ≤ L)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |(f x - μ * x) - (f y - μ * y)| ≤ L * |x - y|) :
    |(∫ x in a..b, f x) - compositeTrapezoidal f a b n| ≤ L * (b - a) ^ 2 / (4 * (n : ℝ)) := by
  -- Step 1: Center `f` by subtracting `μ * x`, which preserves trapezoidal error
  let g : ℝ → ℝ := fun x ↦ f x - μ * x
  have hg_cont : ContinuousOn g (Icc a b) :=
    hcont.sub (continuous_const.mul continuous_id).continuousOn
  have hshift_eq : (∫ x in a..b, f x) - compositeTrapezoidal f a b n =
      (∫ x in a..b, g x) - compositeTrapezoidal g a b n := by
    have hcomp_aff : compositeTrapezoidal (fun x : ℝ ↦ μ * x) a b n = ∫ x in a..b, (μ * x) := by
      simpa only [add_zero] using compositeTrapezoidal_affine μ 0 a b hn.ne'
    have hint_sub : ∫ x in a..b, g x = (∫ x in a..b, f x) - ∫ x in a..b, (μ * x) :=
      intervalIntegral.integral_sub (hcont.intervalIntegrable_of_Icc hab)
        ((continuous_const.mul continuous_id).intervalIntegrable a b)
    rw [hint_sub, compositeTrapezoidal_sub f (fun x ↦ μ * x) a b n, hcomp_aff]; ring
  -- Step 2: Split `[a, b]` across the `n` uniform subpanels and apply the single-panel bound
  have hsub_Icc : ∀ k < n,
      Icc (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1)) ⊆ Icc a b := fun k hk ↦
    Icc_subset_Icc (trapezoidalNode_mem_Icc hab hn.ne' hk.le).1
      (trapezoidalNode_mem_Icc hab hn.ne' hk).2
  have hsplit : ∫ x in a..b, g x = ∑ k ∈ Finset.range n,
      ∫ x in trapezoidalNode a b n k..trapezoidalNode a b n (k + 1), g x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := trapezoidalNode a b n) (n := n) (f := g) fun k hk ↦
      (hg_cont.mono (hsub_Icc k hk)).intervalIntegrable_of_Icc
        (trapezoidalNode_mono hab n (Nat.le_succ k))
    rw [trapezoidalNode_zero, trapezoidalNode_self a b hn.ne'] at h; exact h.symm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hshift_eq, hsplit, compositeTrapezoidal_def, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦ by
    have hsub := hsub_Icc k (Finset.mem_range.mp hk)
    simpa only [trapezoidalNode_succ_sub] using abs_integral_sub_trapezoidalRule_le_lip
      (trapezoidalNode_mono hab n (Nat.le_succ k)) (hg_cont.mono hsub)
      fun x hx y hy ↦ hlip x (hsub hx) y (hsub hy)).trans_eq (by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, trapezoidalStep_def]; field_simp))

/-- **Composite trapezoidal oscillation error bound**: for `a ≤ b`, `0 < n`, `f` continuous on
`[a, b]` and differentiable on `(a, b)` with `m₁ ≤ f' x ≤ M₁`,
`|(∫ x in a..b, f x) - compositeTrapezoidal f a b n| ≤ (b - a) ^ 2 / (8 * n) * (M₁ - m₁)`. -/
theorem abs_integral_sub_compositeTrapezoidal_le_oscillation {f f' : ℝ → ℝ} {a b m₁ M₁ : ℝ}
    {n : ℕ} (hab : a ≤ b) (hn : 0 < n) (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₁ ≤ f' x ∧ f' x ≤ M₁) :
    |(∫ x in a..b, f x) - compositeTrapezoidal f a b n| ≤
      (b - a) ^ 2 / (8 * (n : ℝ)) * (M₁ - m₁) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [compositeTrapezoidal_self]
  · -- Step 1: Center `f'` around `μ = (m₁ + M₁) / 2` to get shifted Lipschitz constant
    -- `L = (M₁ - m₁) / 2`
    let μ : ℝ := (m₁ + M₁) / 2; let L : ℝ := (M₁ - m₁) / 2
    have hmvt : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
        |(f v - μ * v) - (f u - μ * u)| ≤ L * (v - u) := fun {u v} hu hv huv ↦ by
      rcases huv.eq_or_lt with rfl | huv_lt
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ f t - μ * t)
          (fun t ↦ f' t - μ) huv_lt ((hcont.mono (Icc_subset_Icc hu.1 hv.2)).sub
            (continuous_const.mul continuous_id).continuousOn)
          fun t ht ↦ (hf t (Ioo_subset_Ioo hu.1 hv.2 ht)).sub
            (((hasDerivAt_id' t).const_mul μ).congr_deriv (mul_one μ))
        have hcm := Ioo_subset_Ioo hu.1 hv.2 hc
        have hfa : |f' c - μ| ≤ L := abs_le.mpr ⟨by dsimp [μ, L]; linarith [(hbound c hcm).1],
          by dsimp [μ, L]; linarith [(hbound c hcm).2]⟩
        rw [show (f v - μ * v) - (f u - μ * u) = (f' c - μ) * (v - u) by
            rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr huv_lt.ne')],
          abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
        exact mul_le_mul_of_nonneg_right hfa (sub_nonneg.mpr huv)
    have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |(f x - μ * x) - (f y - μ * y)| ≤ L * |x - y| := fun x hx y hy ↦ by
      rcases le_total x y with hxy | hyx
      · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm]
        exact hmvt hx hy hxy
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hmvt hy hx hyx
    -- Step 2: Apply `abs_integral_sub_compositeTrapezoidal_le_shifted_lip`
    have hmM := (hbound ((a + b) / 2) ⟨by linarith, by linarith⟩).1.trans
      (hbound ((a + b) / 2) ⟨by linarith, by linarith⟩).2
    exact (abs_integral_sub_compositeTrapezoidal_le_shifted_lip hab hn hcont
      (by dsimp [L]; linarith) hlip).trans_eq (by dsimp [L]; ring)

/-- **Single-panel trapezoidal oscillation error bound**: for `a ≤ b`, `f` continuous on `[a, b]`
and differentiable on `(a, b)` with `m₁ ≤ f' x ≤ M₁`,
`|(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ (b - a) ^ 2 / 8 * (M₁ - m₁)`. -/
theorem abs_integral_sub_trapezoidalRule_le_oscillation {f f' : ℝ → ℝ} {a b m₁ M₁ : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₁ ≤ f' x ∧ f' x ≤ M₁) :
    |(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ (b - a) ^ 2 / 8 * (M₁ - m₁) := by
  simpa only [compositeTrapezoidal_one, Nat.cast_one, mul_one] using
    abs_integral_sub_compositeTrapezoidal_le_oscillation hab Nat.one_pos hcont hf hbound

end CompositeOscillation

/-! ### 3. Normalized Peano Kernel and Composite Trapezoidal Weight Optimality -/

section WeightOptimality

/-- Piecewise linear normalized first-order Peano kernel supported on `[0, 1)`, equal on
`[k / n, (k + 1) / n)` (`0 ≤ k < n`) to `(∑ j ∈ Finset.range (k + 1), ω j) - t`. -/
@[expose] def weightedTaylorPeanoKernel (ω : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (Ico ((k : ℝ) / n) (((k + 1 : ℝ)) / n)).indicator
    (fun s ↦ (∑ j ∈ Finset.range (k + 1), ω j) - s) t

/-- Definitional unfolding of `PaperLib.Quadrature.weightedTaylorPeanoKernel`. -/
theorem weightedTaylorPeanoKernel_def (ω : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    weightedTaylorPeanoKernel ω n t = ∑ k ∈ Finset.range n,
      (Ico ((k : ℝ) / n) (((k + 1 : ℝ)) / n)).indicator
        (fun s ↦ (∑ j ∈ Finset.range (k + 1), ω j) - s) t := rfl

/-- At `n = 0`, `PaperLib.Quadrature.weightedTaylorPeanoKernel` vanishes identically. -/
@[simp, grind =] theorem weightedTaylorPeanoKernel_zero_steps (ω : ℕ → ℝ) (t : ℝ) :
    weightedTaylorPeanoKernel ω 0 t = 0 := by simp [weightedTaylorPeanoKernel_def]

/-- Evaluation of `PaperLib.Quadrature.weightedTaylorPeanoKernel` on `[k / n, (k + 1) / n)`
(`k < n`). -/
theorem weightedTaylorPeanoKernel_of_mem_Ico {ω : ℕ → ℝ} {n k : ℕ} (hk : k < n) {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) / n) (((k + 1 : ℝ)) / n)) :
    weightedTaylorPeanoKernel ω n t = (∑ j ∈ Finset.range (k + 1), ω j) - t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  rw [weightedTaylorPeanoKernel_def, Finset.sum_eq_single k]
  · simp [ht]
  · intro j _ hjk
    have hnot : t ∉ Ico ((j : ℝ) / n) (((j + 1 : ℝ)) / n) := fun htj ↦ by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have : ((j : ℝ) + 1) / n ≤ (k : ℝ) / n := by gcongr; exact_mod_cast hlt
        linarith [ht.1, htj.2]
      · have : ((k : ℝ) + 1) / n ≤ (j : ℝ) / n := by gcongr; exact_mod_cast hgt
        linarith [ht.2, htj.1]
    simp [hnot]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr hk) hmem

/-- `PaperLib.Quadrature.weightedTaylorPeanoKernel` vanishes outside `[0, 1)`. -/
theorem weightedTaylorPeanoKernel_eq_zero_of_not_mem_Ico {ω : ℕ → ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∉ Ico (0 : ℝ) 1) : weightedTaylorPeanoKernel ω n t = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [weightedTaylorPeanoKernel_def]
    refine Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun hmem ↦ ht ?_) _
    exact Ico_subset_Ico (div_nonneg (Nat.cast_nonneg k) hn_pos.le)
      ((div_le_one hn_pos).mpr (by exact_mod_cast Finset.mem_range.mp hk)) hmem

/-- At `t = 0` with `0 < n`, `PaperLib.Quadrature.weightedTaylorPeanoKernel` evaluates to
`ω 0`. -/
@[simp] theorem weightedTaylorPeanoKernel_at_zero (ω : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    weightedTaylorPeanoKernel ω n 0 = ω 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmem : (0 : ℝ) ∈ Ico (((0 : ℕ) : ℝ) / n) (((0 : ℕ) + 1 : ℝ) / n) :=
    ⟨by simp, by simpa using div_pos zero_lt_one hn_pos⟩
  simpa using weightedTaylorPeanoKernel_of_mem_Ico hn hmem

/-- At `t = 1`, `PaperLib.Quadrature.weightedTaylorPeanoKernel` vanishes. -/
@[simp, grind =] theorem weightedTaylorPeanoKernel_at_one (ω : ℕ → ℝ) (n : ℕ) :
    weightedTaylorPeanoKernel ω n 1 = 0 :=
  weightedTaylorPeanoKernel_eq_zero_of_not_mem_Ico (by simp)

/-- The `k`-th weight of the `n`-panel composite trapezoidal rule on `[0, 1]`, equal to `1 / (2n)`
at `k = 0, n`, `1 / n` for `0 < k < n`, and `0` when `n = 0` or `k > n`. -/
@[expose] def compositeTrapezoidalWeight (n k : ℕ) : ℝ :=
  if n = 0 then 0 else if k = 0 ∨ k = n then 1 / (2 * (n : ℝ))
  else if k < n then 1 / (n : ℝ) else 0

/-- Definitional unfolding of `PaperLib.Quadrature.compositeTrapezoidalWeight`. -/
theorem compositeTrapezoidalWeight_def (n k : ℕ) :
    compositeTrapezoidalWeight n k = if n = 0 then 0 else if k = 0 ∨ k = n then 1 / (2 * (n : ℝ))
      else if k < n then 1 / (n : ℝ) else 0 := rfl

/-- At `n = 0`, `PaperLib.Quadrature.compositeTrapezoidalWeight` vanishes. -/
@[simp, grind =] theorem compositeTrapezoidalWeight_zero_steps (k : ℕ) :
    compositeTrapezoidalWeight 0 k = 0 := by simp [compositeTrapezoidalWeight_def]

/-- Left endpoint composite trapezoidal weight `1 / (2n)` for `0 < n`. -/
@[simp] theorem compositeTrapezoidalWeight_zero {n : ℕ} (hn : 0 < n) :
    compositeTrapezoidalWeight n 0 = 1 / (2 * (n : ℝ)) := by
  simp [compositeTrapezoidalWeight_def, hn.ne']

/-- Right endpoint composite trapezoidal weight `1 / (2n)` for `0 < n`. -/
@[simp] theorem compositeTrapezoidalWeight_self {n : ℕ} (hn : 0 < n) :
    compositeTrapezoidalWeight n n = 1 / (2 * (n : ℝ)) := by
  simp [compositeTrapezoidalWeight_def, hn.ne']

/-- Interior composite trapezoidal weight `1 / n` for `0 < k < n`. -/
@[simp] theorem compositeTrapezoidalWeight_of_pos_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    compositeTrapezoidalWeight n k = 1 / (n : ℝ) := by
  have hn : n ≠ 0 := by omega
  simp [compositeTrapezoidalWeight_def, hn, hk0.ne', hkn.ne, hkn]

/-- Out-of-range composite trapezoidal weight `0` for `n < k`. -/
@[simp] theorem compositeTrapezoidalWeight_of_gt {n k : ℕ} (hn : n < k) :
    compositeTrapezoidalWeight n k = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have h1 : k ≠ 0 := by omega
    have h2 : k ≠ n := by omega
    have h3 : ¬ k < n := by omega
    simp [compositeTrapezoidalWeight_def, hn0, h1, h2, h3]

/-- Nonnegativity of `PaperLib.Quadrature.compositeTrapezoidalWeight`. -/
theorem compositeTrapezoidalWeight_nonneg (n k : ℕ) : 0 ≤ compositeTrapezoidalWeight n k := by
  rw [compositeTrapezoidalWeight_def]; split_ifs <;> positivity

private lemma sum_range_succ_eq_sum_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ k ∈ Finset.range m, f (k + 1) = ∑ k ∈ Finset.Ico 1 (m + 1), f k :=
  Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le k),
      Nat.succ_lt_succ (Finset.mem_range.mp hk)⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun k hk ↦ let ⟨_, _⟩ := Finset.mem_Ico.mp hk
      ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩) fun _ _ ↦ rfl

/-- Normalization of `PaperLib.Quadrature.compositeTrapezoidalWeight` (`0 < n`). -/
theorem sum_compositeTrapezoidalWeight {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range (n + 1), compositeTrapezoidalWeight n k = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ, compositeTrapezoidalWeight_self hn, Finset.sum_range_succ',
    sum_range_succ_eq_sum_Ico, compositeTrapezoidalWeight_zero hn,
    Finset.sum_congr (s₁ := Finset.Ico 1 (m + 1)) rfl (fun k hk ↦
      compositeTrapezoidalWeight_of_pos_lt (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2),
    Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
  push_cast at hn_ne ⊢; field_simp; ring

/-- Weighted nodal sum formula for `intervalIntegral.compositeTrapezoidal` using
`PaperLib.Quadrature.compositeTrapezoidalWeight`. -/
theorem mul_sum_compositeTrapezoidalWeight_eq_compositeTrapezoidal (f : ℝ → ℝ) (a b : ℝ)
    {n : ℕ} (hn : 0 < n) :
    (b - a) * ∑ k ∈ Finset.range (n + 1),
        compositeTrapezoidalWeight n k * f (trapezoidalNode a b n k) =
      compositeTrapezoidal f a b n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [compositeTrapezoidal_eq_step_mul_sum_Ico f a b hn.ne', trapezoidalStep_def,
    Finset.sum_range_succ, compositeTrapezoidalWeight_self hn, Finset.sum_range_succ',
    compositeTrapezoidalWeight_zero hn, trapezoidalNode_zero, trapezoidalNode_self a b hn.ne',
    sum_range_succ_eq_sum_Ico (fun k ↦
      compositeTrapezoidalWeight (m + 1) k * f (trapezoidalNode a b (m + 1) k)) m,
    Finset.sum_congr (s₁ := Finset.Ico 1 (m + 1)) rfl (fun k hk ↦ by
      rw [compositeTrapezoidalWeight_of_pos_lt (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]),
    ← Finset.mul_sum]; ring

private lemma integral_comp_weightedTaylorPeanoKernel {ω : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    {F : ℝ → ℝ → ℝ}
    (hF : ∀ k < n, IntervalIntegrable (fun t ↦ F t ((∑ j ∈ Finset.range (k + 1), ω j) - t))
      volume ((k : ℝ) / n) (((k + 1 : ℝ)) / n)) :
    IntervalIntegrable (fun t ↦ F t (weightedTaylorPeanoKernel ω n t)) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, F t (weightedTaylorPeanoKernel ω n t) =
        ∑ k ∈ Finset.range n, ∫ t in ((k : ℝ) / n)..(((k + 1 : ℝ)) / n),
          F t ((∑ j ∈ Finset.range (k + 1), ω j) - t) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpanel : ∀ k < n, IntervalIntegrable (fun t ↦ F t (weightedTaylorPeanoKernel ω n t))
        volume ((k : ℝ) / n) (((k + 1 : ℝ)) / n) ∧
      ∫ t in ((k : ℝ) / n)..(((k + 1 : ℝ)) / n), F t (weightedTaylorPeanoKernel ω n t) =
        ∫ t in ((k : ℝ) / n)..(((k + 1 : ℝ)) / n),
          F t ((∑ j ∈ Finset.range (k + 1), ω j) - t) := fun k hk ↦ by
    have hle : (k : ℝ) / n ≤ ((k + 1 : ℝ)) / n := by gcongr; linarith
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ ((k + 1 : ℝ)) / n := by rw [ae_iff]; simp
    have hae_rev : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc ((k : ℝ) / n) (((k + 1 : ℝ)) / n) →
        F t (weightedTaylorPeanoKernel ω n t) = F t ((∑ j ∈ Finset.range (k + 1), ω j) - t) := by
      filter_upwards [hne] with t htne htmem
      rw [uIoc_of_le hle] at htmem
      rw [weightedTaylorPeanoKernel_of_mem_Ico hk ⟨htmem.1.le, lt_of_le_of_ne htmem.2 htne⟩]
    have hae : (fun t ↦ F t ((∑ j ∈ Finset.range (k + 1), ω j) - t)) =ᵐ[
        volume.restrict (uIoc ((k : ℝ) / n) (((k + 1 : ℝ)) / n))]
        (fun t ↦ F t (weightedTaylorPeanoKernel ω n t)) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact hae_rev.mono fun t ht hmem ↦ (ht hmem).symm
    exact ⟨(hF k hk).congr_ae hae, intervalIntegral.integral_congr_ae hae_rev⟩
  have hind : ∀ m ≤ n,
      IntervalIntegrable (fun t ↦ F t (weightedTaylorPeanoKernel ω n t)) volume 0 ((m : ℝ) / n) ∧
      ∫ t in (0 : ℝ)..((m : ℝ) / n), F t (weightedTaylorPeanoKernel ω n t) =
        ∑ k ∈ Finset.range m, ∫ t in ((k : ℝ) / n)..(((k + 1 : ℝ)) / n),
          F t ((∑ j ∈ Finset.range (k + 1), ω j) - t) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨ih_int, ih_eq⟩ := ih (Nat.le_of_succ_le hm); obtain ⟨hp_int, hp_eq⟩ := hpanel m hm
      rw [Nat.cast_add, Nat.cast_one]
      exact ⟨ih_int.trans hp_int, by
        rw [← intervalIntegral.integral_add_adjacent_intervals ih_int hp_int, ih_eq, hp_eq,
          Finset.sum_range_succ (fun k ↦ ∫ t in ((k : ℝ) / n)..(((k + 1 : ℝ)) / n),
            F t ((∑ j ∈ Finset.range (k + 1), ω j) - t)) m]⟩
  simpa only [div_self hn_pos.ne'] using hind n le_rfl

private lemma integral_abs_sub_unit_ge_and_eq (c : ℝ) :
    (1 / 4 : ℝ) ≤ (∫ u in (0 : ℝ)..1, |c - u|) ∧
      ((∫ u in (0 : ℝ)..1, |c - u|) = 1 / 4 ↔ c = 1 / 2) := by
  have heval : ∫ u in (0 : ℝ)..1, |c - u| =
      if c ≤ 0 then 1 / 2 - c else if 1 ≤ c then c - 1 / 2 else (c - 1 / 2) ^ 2 + 1 / 4 := by
    split_ifs with hc0 hc1
    · rw [intervalIntegral.integral_congr (g := fun u : ℝ ↦ u - c) fun u hu ↦ by
          rw [uIcc_of_le zero_le_one] at hu; rw [abs_of_nonpos (by linarith [hu.1]), neg_sub],
        integral_id_sub_const]; norm_num
    · rw [intervalIntegral.integral_congr (g := fun u : ℝ ↦ c - u) fun u hu ↦ by
          rw [uIcc_of_le zero_le_one] at hu; exact abs_of_nonneg (by linarith [hu.2]),
        integral_const_sub_id]; norm_num
    · have hcont : Continuous (fun u : ℝ ↦ |c - u|) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c 1),
        intervalIntegral.integral_congr (a := (0 : ℝ)) (b := c) (g := fun u : ℝ ↦ c - u)
          fun u hu ↦ by
            rw [uIcc_of_le (le_of_not_ge hc0)] at hu; exact abs_of_nonneg (sub_nonneg.mpr hu.2),
        intervalIntegral.integral_congr (a := c) (b := 1) (g := fun u : ℝ ↦ u - c) fun u hu ↦ by
          rw [uIcc_of_le (le_of_not_ge hc1)] at hu
          rw [abs_of_nonpos (sub_nonpos.mpr hu.1), neg_sub],
        integral_const_sub_id, integral_id_sub_const]; ring
  rw [heval]; split_ifs with hc0 hc1
  · exact ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  · exact ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  · exact ⟨by linarith [sq_nonneg (c - 1 / 2)], ⟨fun h ↦
      by linarith [sq_eq_zero_iff.mp (by linarith : (c - 1 / 2) ^ 2 = 0)],
      fun h ↦ by rw [h]; norm_num⟩⟩

private lemma integral_abs_weightedTaylorPeanoKernel_eq_sum (ω : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..1, |weightedTaylorPeanoKernel ω n t| =
      ∑ k ∈ Finset.range n, (1 / (n : ℝ) ^ 2) *
        ∫ u in (0 : ℝ)..1, |((n : ℝ) * (∑ j ∈ Finset.range (k + 1), ω j) - k) - u| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hF : ∀ k < n, IntervalIntegrable (fun t ↦ |(∑ j ∈ Finset.range (k + 1), ω j) - t|)
      volume ((k : ℝ) / n) (((k + 1 : ℝ)) / n) := fun k _ ↦
    (by fun_prop : Continuous fun t ↦ |(∑ j ∈ Finset.range (k + 1), ω j) - t|).intervalIntegrable
      _ _
  rw [(integral_comp_weightedTaylorPeanoKernel hn (F := fun _ y ↦ |y|) hF).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set S : ℝ := ∑ j ∈ Finset.range (k + 1), ω j
  have h1 := intervalIntegral.integral_comp_mul_add
    (fun t : ℝ ↦ |S - t|) (a := (0 : ℝ)) (b := 1) (inv_ne_zero hn_ne) ((k : ℝ) / n)
  rw [inv_inv, smul_eq_mul, mul_zero, zero_add, mul_one,
    show (n : ℝ)⁻¹ + (k : ℝ) / n = ((k + 1 : ℝ)) / n by field_simp; ring] at h1
  have h2 := congrArg ((n : ℝ)⁻¹ * ·) h1
  rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul] at h2
  rw [← h2, show (fun u : ℝ ↦ |S - ((n : ℝ)⁻¹ * u + (k : ℝ) / n)|) =
      fun u : ℝ ↦ (n : ℝ)⁻¹ * |((n : ℝ) * S - k) - u| by
    ext u; rw [show S - ((n : ℝ)⁻¹ * u + (k : ℝ) / n) = (n : ℝ)⁻¹ * (((n : ℝ) * S - k) - u) by
      field_simp; ring, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)],
    intervalIntegral.integral_const_mul]; ring

/-- **Sharp $L^1$ Peano kernel lower bound**: for every `n ≥ 1` and any real weight sequence `ω`,
`1 / (4 * n) ≤ ∫ t in 0..1, |weightedTaylorPeanoKernel ω n t|`. -/
theorem one_div_four_mul_le_integral_abs_weightedTaylorPeanoKernel (ω : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) :
    1 / (4 * (n : ℝ)) ≤ ∫ t in (0 : ℝ)..1, |weightedTaylorPeanoKernel ω n t| := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [integral_abs_weightedTaylorPeanoKernel_eq_sum ω hn]
  refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (integral_abs_sub_unit_ge_and_eq _).1 (by positivity)).trans_eq' ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- **Composite trapezoidal weight optimality**: under the normalization `∑ k ≤ n, ω k = 1`
(`n ≥ 1`), the $L^1$ norm of `PaperLib.Quadrature.weightedTaylorPeanoKernel` attains `1 / (4 * n)`
if and only if `ω k = compositeTrapezoidalWeight n k` for every `k ≤ n`. -/
theorem integral_abs_weightedTaylorPeanoKernel_eq_iff {ω : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hsum : ∑ k ∈ Finset.range (n + 1), ω k = 1) :
    ∫ t in (0 : ℝ)..1, |weightedTaylorPeanoKernel ω n t| = 1 / (4 * (n : ℝ)) ↔
      ∀ k ≤ n, ω k = compositeTrapezoidalWeight n k := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
  rw [integral_abs_weightedTaylorPeanoKernel_eq_sum ω hn]
  let g : ℕ → ℝ := fun k ↦ (1 / (n : ℝ) ^ 2) *
    ∫ u in (0 : ℝ)..1, |((n : ℝ) * (∑ j ∈ Finset.range (k + 1), ω j) - k) - u|
  let f : ℕ → ℝ := fun _ ↦ (1 / (n : ℝ) ^ 2) * (1 / 4 : ℝ)
  have hf_sum : ∑ k ∈ Finset.range n, f k = 1 / (4 * (n : ℝ)) := by
    simp only [f, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hfg : ∀ k ∈ Finset.range n, f k ≤ g k := fun k _ ↦
    mul_le_mul_of_nonneg_left (integral_abs_sub_unit_ge_and_eq _).1 hinv_pos.le
  constructor
  · -- Step 1 (`→`): Equality forces each panel minimum `1/4`, fixing partial sums and `ω`
    intro heq
    have hdiff : ∑ k ∈ Finset.range n, (g k - f k) = 0 := by
      rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr (heq.trans hf_sum.symm)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ sub_nonneg.mpr (hfg k hk)).mp hdiff
    have hS : ∀ k < n, ∑ j ∈ Finset.range (k + 1), ω j = (k : ℝ) / n + 1 / (2 * (n : ℝ)) := by
      intro k hk
      have hlam := (integral_abs_sub_unit_ge_and_eq _).2.mp (mul_left_cancel₀ hinv_pos.ne'
        (by linarith [hzero k (Finset.mem_range.mpr hk)] : f k = g k).symm)
      field_simp; linarith
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [compositeTrapezoidalWeight_zero hn]; simpa using hS 0 hn
    · have hpred : k - 1 < n := by omega
      have hsplit : ∑ j ∈ Finset.range (k + 1), ω j =
          (∑ j ∈ Finset.range ((k - 1) + 1), ω j) + ω k := by
        rw [Nat.sub_add_cancel hk0, Finset.sum_range_succ]
      rcases hk.eq_or_lt with rfl | hkn
      · rw [compositeTrapezoidalWeight_self hn]
        rw [hsplit, hS (k - 1) hpred, Nat.cast_sub hk0, Nat.cast_one] at hsum
        field_simp at hsum ⊢; linarith
      · rw [compositeTrapezoidalWeight_of_pos_lt hk0 hkn]
        have hSk := hS k hkn
        rw [hsplit, hS (k - 1) hpred, Nat.cast_sub hk0, Nat.cast_one] at hSk
        field_simp at hSk ⊢; linarith
  · -- Step 2 (`←`): Composite trapezoidal weights center every panel at `λ_k = 1/2`
    intro hω
    have hS : ∀ k < n, ∑ j ∈ Finset.range (k + 1), ω j = (k : ℝ) / n + 1 / (2 * (n : ℝ)) := by
      intro k hk
      rw [Finset.sum_congr (s₁ := Finset.range (k + 1)) rfl
          (fun j hj ↦ hω j (by have := Finset.mem_range.mp hj; omega)),
        Finset.sum_range_succ', compositeTrapezoidalWeight_zero hn,
        Finset.sum_congr (s₁ := Finset.range k) rfl (fun j hj ↦
          compositeTrapezoidalWeight_of_pos_lt (Nat.succ_pos j)
            (by have := Finset.mem_range.mp hj; omega)),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    exact (Finset.sum_congr rfl fun k hk ↦ by
      dsimp only [g, f]
      rw [hS k (Finset.mem_range.mp hk), show (n : ℝ) * ((k : ℝ) / n + 1 / (2 * (n : ℝ))) - k =
        1 / 2 by field_simp; ring, (integral_abs_sub_unit_ge_and_eq (1 / 2)).2.mpr rfl]).trans
      hf_sum

/-- **Normalized first-order Peano representation for general normalized quadrature weights**:
for `a < b`, `0 < n`, `g` continuous on `[a, b]` and differentiable on `(a, b)` with
`m₂ ≤ g' x ≤ M₂`, and `∑ k ≤ n, ω k = 1`,
`(b - a)⁻¹ * ∫ x in a..b, g x - ∑ k ≤ n, ω k * g (a + k * ((b - a) / n)) =
  ∫ t in 0..1, weightedTaylorPeanoKernel ω n t * ((b - a) * g' (a + t * (b - a)))`. -/
theorem integral_sub_weighted_eq_peano {g g' : ℝ → ℝ} {ω : ℕ → ℝ} {a b m₂ M₂ : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) (hcont : ContinuousOn g (Icc a b))
    (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ g' x ∧ g' x ≤ M₂)
    (hsum : ∑ k ∈ Finset.range (n + 1), ω k = 1) :
    ((b - a)⁻¹ * ∫ x in a..b, g x) -
        ∑ k ∈ Finset.range (n + 1), ω k * g (a + (k : ℝ) * ((b - a) / n)) =
      ∫ t in (0 : ℝ)..1, weightedTaylorPeanoKernel ω n t * ((b - a) * g' (a + t * (b - a))) := by
  -- Step 1: Pull back `g` to `φ : [0, 1] → ℝ` and establish integrability of `φ'`
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let φ : ℝ → ℝ := fun t ↦ g (a + t * (b - a))
  let φ' : ℝ → ℝ := fun t ↦ (b - a) * g' (a + t * (b - a))
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), ω j
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) / n
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    hcont.comp (by fun_prop) fun t ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    ((hg _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).comp t
      ((((hasDerivAt_id' t).mul_const (b - a)).const_add a).congr_deriv (by ring))).congr_deriv
      (mul_comm _ _)
  have hφ'_int := intervalIntegrable_of_hasDerivAt_Ioo_bounds (m := (b - a) * m₂)
    (M := (b - a) * M₂) zero_le_one hφ_deriv
    (fun t ht ↦ mul_le_mul_of_nonneg_left
      (hbound _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).1 hba_pos.le)
    (fun t ht ↦ mul_le_mul_of_nonneg_left
      (hbound _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).2 hba_pos.le)
  have hφ_int : IntervalIntegrable φ volume 0 1 := hφ_cont.intervalIntegrable_of_Icc zero_le_one
  -- Step 2: Integrate by parts on each panel `[k / n, (k + 1) / n]`
  have hsub_u : ∀ k < n, Icc (u k) (u (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun k hk ↦
    Icc_subset_Icc (div_nonneg (Nat.cast_nonneg k) hn_pos.le)
      ((div_le_one hn_pos).mpr (by exact_mod_cast hk))
  have hF_int : ∀ k < n, IntervalIntegrable (fun t ↦ (S k - t) * φ' t)
      volume ((k : ℝ) / n) (((k + 1 : ℝ)) / n) := fun k hk ↦
    (hφ'_int.mono_set (by
      rw [uIcc_of_le (by gcongr; linarith), uIcc_of_le zero_le_one]
      simpa only [u, Nat.cast_add, Nat.cast_one] using hsub_u k hk)).continuousOn_mul (by fun_prop)
  have hpanel : ∀ k < n, ∫ t in (u k)..(u (k + 1)), (S k - t) * φ' t =
      (∫ t in (u k)..(u (k + 1)), φ t) +
        ((S k - u (k + 1)) * φ (u (k + 1)) - (S k - u k) * φ (u k)) := fun k hk ↦ by
    have hle : u k ≤ u (k + 1) := by dsimp [u]; gcongr; linarith
    have hu : uIcc (u k) (u (k + 1)) ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hle, uIcc_of_le zero_le_one]; exact hsub_u k hk
    have hFk : IntervalIntegrable (fun t ↦ (S k - t) * φ' t) volume (u k) (u (k + 1)) := by
      simpa only [u, Nat.cast_add, Nat.cast_one] using hF_int k hk
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s ↦ (S k - s) * φ s)
      hle ((continuous_const.sub continuous_id).continuousOn.mul (hφ_cont.mono (hsub_u k hk)))
      (fun t ht ↦ (((hasDerivAt_id' t).const_sub (S k)).mul (hφ_deriv t (Ioo_subset_Ioo
        (div_nonneg (Nat.cast_nonneg k) hn_pos.le)
        ((div_le_one hn_pos).mpr (by exact_mod_cast hk)) ht))).congr_deriv (by ring))
      (hFk.sub (hφ_int.mono_set hu))
    rw [intervalIntegral.integral_sub hFk (hφ_int.mono_set hu)] at hftc; linarith
  -- Step 3: Sum adjacent panel integrals and telescope the boundary weights via `hsum`
  have hsplit_phi : ∑ k ∈ Finset.range n, ∫ t in (u k)..(u (k + 1)), φ t =
      ∫ t in (0 : ℝ)..1, φ t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := u) (n := n)
      (f := φ) fun k hk ↦ hφ_int.mono_set (by
        rw [uIcc_of_le (by dsimp [u]; gcongr; linarith), uIcc_of_le zero_le_one]
        exact hsub_u k hk)
    simpa only [u, Nat.cast_zero, zero_div, div_self hn_pos.ne'] using h
  have htel : ∑ k ∈ Finset.range n, ((S k - u (k + 1)) * φ (u (k + 1)) - (S k - u k) * φ (u k)) =
      -∑ k ∈ Finset.range (n + 1), ω k * φ (u k) := by
    have hrew := Finset.sum_congr (s₁ := Finset.range n) rfl fun k _ ↦ by
      have hS_succ : S (k + 1) = S k + ω (k + 1) := Finset.sum_range_succ ω (k + 1)
      change (S k - u (k + 1)) * φ (u (k + 1)) - (S k - u k) * φ (u k) =
        ((S (k + 1) - u (k + 1)) * φ (u (k + 1)) - (S k - u k) * φ (u k)) -
          ω (k + 1) * φ (u (k + 1)); rw [hS_succ]; ring
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ (S k - u k) * φ (u k)) n]
    have hSn : S n = 1 := hsum
    have hun : u n = 1 := by dsimp [u]; exact div_self hn_pos.ne'
    have hS0 : S 0 = ω 0 := by simp [S]
    have hu0 : u 0 = 0 := by simp [u]
    simp only [hSn, hun, sub_self, zero_mul, zero_sub, hS0, hu0,
      Finset.sum_range_succ' (fun k ↦ ω k * φ (u k)) n]; ring
  have hpull : ∫ t in (0 : ℝ)..1, φ t = (b - a)⁻¹ * ∫ x in a..b, g x := by
    have h1 := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1) hba_pos.ne' a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h1
    rw [show ∫ t in (0 : ℝ)..1, g ((b - a) * t + a) = ∫ t in (0 : ℝ)..1, φ t from
      intervalIntegral.integral_congr fun t _ ↦ by dsimp [φ]; ring_nf] at h1; exact h1
  have hcongr : ∑ k ∈ Finset.range n, ∫ t in ((k : ℝ) / n)..(((k + 1 : ℝ)) / n),
        ((∑ j ∈ Finset.range (k + 1), ω j) - t) * φ' t =
      ∑ k ∈ Finset.range n, ((∫ t in (u k)..(u (k + 1)), φ t) +
        ((S k - u (k + 1)) * φ (u (k + 1)) - (S k - u k) * φ (u k))) :=
    Finset.sum_congr rfl fun k hk ↦ by
      simpa only [u, S, Nat.cast_add, Nat.cast_one] using hpanel k (Finset.mem_range.mp hk)
  have hnodes : ∑ k ∈ Finset.range (n + 1), ω k * φ (u k) =
      ∑ k ∈ Finset.range (n + 1), ω k * g (a + (k : ℝ) * ((b - a) / n)) :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp [φ, u]; ring_nf
  rw [(integral_comp_weightedTaylorPeanoKernel hn (F := fun t y ↦ y * φ' t) hF_int).2,
    hcongr, Finset.sum_add_distrib, hsplit_phi, htel, hpull, hnodes]; ring

end WeightOptimality

/-! ### 4. Corrected Trapezoidal Quadrature and Cheng–Sun Sharp Bound -/

section CorrectedTrapezoid

/-- The **corrected trapezoidal quadrature rule** on `[a, b]`:
`Q_CT(f, f'; a, b) = (b - a) / 2 * (f a + f b) - (b - a) ^ 2 / 12 * (f' b - f' a)`. -/
@[expose] def correctedTrapezoidal (f f' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  trapezoidalRule f a b - (b - a) ^ 2 / 12 * (f' b - f' a)

/-- Definitional unfolding of `PaperLib.Quadrature.correctedTrapezoidal`. -/
theorem correctedTrapezoidal_def (f f' : ℝ → ℝ) (a b : ℝ) :
    correctedTrapezoidal f f' a b = trapezoidalRule f a b - (b - a) ^ 2 / 12 * (f' b - f' a) := rfl

/-- `PaperLib.Quadrature.correctedTrapezoidal` vanishes on `[a, a]`. -/
@[simp, grind =] theorem correctedTrapezoidal_self (f f' : ℝ → ℝ) (a : ℝ) :
    correctedTrapezoidal f f' a a = 0 := by simp [correctedTrapezoidal_def]

/-- Reversing endpoints negates `PaperLib.Quadrature.correctedTrapezoidal`. -/
theorem correctedTrapezoidal_symm (f f' : ℝ → ℝ) (a b : ℝ) :
    correctedTrapezoidal f f' b a = -correctedTrapezoidal f f' a b := by
  rw [correctedTrapezoidal_def, correctedTrapezoidal_def, trapezoidalRule_symm]; ring

/-- `PaperLib.Quadrature.correctedTrapezoidal` vanishes on `(0, 0)`. -/
@[simp, grind =] theorem correctedTrapezoidal_zero (a b : ℝ) :
    correctedTrapezoidal 0 0 a b = 0 := by simp [correctedTrapezoidal_def]

/-- `PaperLib.Quadrature.correctedTrapezoidal` integrates constants `(fun _ ↦ c, 0)` exactly. -/
@[simp] theorem correctedTrapezoidal_const (c a b : ℝ) :
    correctedTrapezoidal (fun _ ↦ c) 0 a b = (b - a) * c := by simp [correctedTrapezoidal_def]

/-- Additivity of `PaperLib.Quadrature.correctedTrapezoidal` in `(f, f')`. -/
@[simp] theorem correctedTrapezoidal_add (f g f' g' : ℝ → ℝ) (a b : ℝ) :
    correctedTrapezoidal (fun x ↦ f x + g x) (fun x ↦ f' x + g' x) a b =
      correctedTrapezoidal f f' a b + correctedTrapezoidal g g' a b := by
  simp only [correctedTrapezoidal_def, trapezoidalRule_add]; ring

/-- Subtractivity of `PaperLib.Quadrature.correctedTrapezoidal` in `(f, f')`. -/
@[simp] theorem correctedTrapezoidal_sub (f g f' g' : ℝ → ℝ) (a b : ℝ) :
    correctedTrapezoidal (fun x ↦ f x - g x) (fun x ↦ f' x - g' x) a b =
      correctedTrapezoidal f f' a b - correctedTrapezoidal g g' a b := by
  simp only [correctedTrapezoidal_def, trapezoidalRule_sub]; ring

/-- Scalar homogeneity of `PaperLib.Quadrature.correctedTrapezoidal` in `(f, f')`. -/
@[simp] theorem correctedTrapezoidal_smul (c : ℝ) (f f' : ℝ → ℝ) (a b : ℝ) :
    correctedTrapezoidal (fun x ↦ c * f x) (fun x ↦ c * f' x) a b =
      c * correctedTrapezoidal f f' a b := by
  simp only [correctedTrapezoidal_def, trapezoidalRule_smul]; ring

/-- Negation of `PaperLib.Quadrature.correctedTrapezoidal` in `(f, f')`. -/
@[simp] theorem correctedTrapezoidal_neg (f f' : ℝ → ℝ) (a b : ℝ) :
    correctedTrapezoidal (fun x ↦ -f x) (fun x ↦ -f' x) a b =
      -correctedTrapezoidal f f' a b := by
  simp only [correctedTrapezoidal_def, trapezoidalRule_neg]; ring

/-- **Cubic polynomial exactness** of `PaperLib.Quadrature.correctedTrapezoidal`. -/
theorem correctedTrapezoidal_cubic_poly (a b c₀ c₁ c₂ c₃ : ℝ) :
    correctedTrapezoidal (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)
        (fun x : ℝ ↦ c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2) a b =
      ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) := by
  have hi : ∀ p : ℝ → ℝ, Continuous p → IntervalIntegrable p volume a b :=
    fun _ hp ↦ hp.intervalIntegrable a b
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const_mul,
    integral_pow, correctedTrapezoidal_def, trapezoidalRule_def]; ring

/-- The **corrected trapezoidal Peano kernel**: `((x - a) * (x - b) + (b - a) ^ 2 / 6) / 2`. -/
@[expose] def correctedTrapezoidalPeanoKernel (a b x : ℝ) : ℝ :=
  ((x - a) * (x - b) + (b - a) ^ 2 / 6) / 2

/-- Definitional unfolding of `PaperLib.Quadrature.correctedTrapezoidalPeanoKernel`. -/
theorem correctedTrapezoidalPeanoKernel_def (a b x : ℝ) :
    correctedTrapezoidalPeanoKernel a b x = ((x - a) * (x - b) + (b - a) ^ 2 / 6) / 2 := rfl

/-- Continuity of `PaperLib.Quadrature.correctedTrapezoidalPeanoKernel a b`. -/
@[fun_prop] theorem continuous_correctedTrapezoidalPeanoKernel (a b : ℝ) :
    Continuous (correctedTrapezoidalPeanoKernel a b) := by
  unfold correctedTrapezoidalPeanoKernel; fun_prop

/-- Zero-mean property of `PaperLib.Quadrature.correctedTrapezoidalPeanoKernel` on `[a, b]`. -/
theorem integral_correctedTrapezoidalPeanoKernel (a b : ℝ) :
    ∫ x in a..b, correctedTrapezoidalPeanoKernel a b x = 0 := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦
        ((t - a) ^ 3 / 3 - (b - a) * (t - a) ^ 2 / 2 + (b - a) ^ 2 / 6 * (t - a)) / 2)
        (correctedTrapezoidalPeanoKernel a b x) x := fun x _ ↦ by
    have hs : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id' x).sub_const a
    exact ((((((hs.pow 3).div_const 3).congr_deriv (by ring) :
        HasDerivAt (fun t : ℝ ↦ (t - a) ^ 3 / 3) ((x - a) ^ 2) x).sub
      ((((hs.pow 2).const_mul (b - a)).div_const 2).congr_deriv (by ring) :
        HasDerivAt (fun t : ℝ ↦ (b - a) * (t - a) ^ 2 / 2) ((b - a) * (x - a)) x)).add
      ((hs.const_mul ((b - a) ^ 2 / 6)).congr_deriv (by ring) :
        HasDerivAt (fun t : ℝ ↦ (b - a) ^ 2 / 6 * (t - a)) ((b - a) ^ 2 / 6) x)).div_const
      2).congr_deriv (by rw [correctedTrapezoidalPeanoKernel_def]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_correctedTrapezoidalPeanoKernel a b).intervalIntegrable a b)]; ring

private lemma integral_sq_sub_const_half (u v c : ℝ) :
    ∫ t in u..v, ((t ^ 2 - c) / 2) = ((v ^ 3 / 3 - c * v) / 2) - ((u ^ 3 / 3 - c * u) / 2) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (t ^ 3 / 3 - c * t) / 2)
    (fun t _ ↦ ((((hasDerivAt_pow 3 t).div_const 3).sub
      ((hasDerivAt_id' t).const_mul c)).div_const 2).congr_deriv (by ring))
    ((by fun_prop : Continuous fun t : ℝ ↦ (t ^ 2 - c) / 2).intervalIntegrable u v)

/-- Closed-form $L^1$ norm of `PaperLib.Quadrature.correctedTrapezoidalPeanoKernel` for `a ≤ b`:
`∫ x in a..b, |correctedTrapezoidalPeanoKernel a b x| = (b - a) ^ 3 / (18 * Real.sqrt 3)`. -/
theorem integral_abs_correctedTrapezoidalPeanoKernel {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, |correctedTrapezoidalPeanoKernel a b x| =
      (b - a) ^ 3 / (18 * Real.sqrt 3) := by
  -- Step 1: Center around the midpoint `m = (a + b) / 2` and fold by even symmetry
  let m : ℝ := (a + b) / 2; let h : ℝ := (b - a) / 2; let r : ℝ := h / Real.sqrt 3
  have hh_nn : 0 ≤ h := by dsimp [h]; linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_nn : 0 ≤ r := div_nonneg hh_nn (Real.sqrt_nonneg 3)
  have hr_le : r ≤ h :=
    div_le_self hh_nn (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  have hr2 : r ^ 2 = h ^ 2 / 3 := by dsimp [r]; rw [div_pow, hsq3]
  have hshift : ∫ x in a..b, |correctedTrapezoidalPeanoKernel a b x| =
      ∫ u in (-h)..h, |(u ^ 2 - h ^ 2 / 3) / 2| := by
    have h1 := intervalIntegral.integral_comp_add_right
      (fun x : ℝ ↦ |correctedTrapezoidalPeanoKernel a b x|) m (a := -h) (b := h)
    rw [show -h + m = a by dsimp [m, h]; ring, show h + m = b by dsimp [m, h]; ring] at h1
    rw [← h1]; exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [correctedTrapezoidalPeanoKernel_def]; congr 1; dsimp [m, h]; ring
  have hcont : Continuous (fun u : ℝ ↦ |(u ^ 2 - h ^ 2 / 3) / 2|) := by fun_prop
  have heven : ∫ u in (-h)..h, |(u ^ 2 - h ^ 2 / 3) / 2| =
      2 * ∫ u in (0 : ℝ)..h, |(u ^ 2 - h ^ 2 / 3) / 2| := by
    have h2 := intervalIntegral.integral_comp_neg
      (fun u : ℝ ↦ |(u ^ 2 - h ^ 2 / 3) / 2|) (a := (0 : ℝ)) (b := h)
    simp only [neg_zero, neg_sq] at h2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-h) 0)
      (hcont.intervalIntegrable 0 h), ← h2]; ring
  -- Step 2: Split `[0, h]` at the root `r = h / √3` and integrate each sign-definite piece
  have hI1 : ∫ u in (0 : ℝ)..r, |(u ^ 2 - h ^ 2 / 3) / 2| = r ^ 3 / 3 := by
    rw [show ∫ u in (0 : ℝ)..r, |(u ^ 2 - h ^ 2 / 3) / 2| =
          -∫ u in (0 : ℝ)..r, ((u ^ 2 - h ^ 2 / 3) / 2) by
        rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hr_nn] at hu
          exact abs_of_nonpos (by linarith [hr2 ▸ pow_le_pow_left₀ hu.1 hu.2 2]),
      integral_sq_sub_const_half,
      show -(((r ^ 3 / 3 - h ^ 2 / 3 * r) / 2) - ((0 ^ 3 / 3 - h ^ 2 / 3 * 0) / 2)) =
        (r ^ 2 * r - r ^ 3 / 3) / 2 by rw [hr2]; ring]; ring
  have hI2 : ∫ u in r..h, |(u ^ 2 - h ^ 2 / 3) / 2| = r ^ 3 / 3 := by
    rw [intervalIntegral.integral_congr (a := r) (b := h)
          (g := fun u : ℝ ↦ (u ^ 2 - h ^ 2 / 3) / 2) fun u hu ↦ by
        rw [uIcc_of_le hr_le] at hu
        exact abs_of_nonneg (by linarith [hr2 ▸ pow_le_pow_left₀ hr_nn hu.1 2]),
      integral_sq_sub_const_half,
      show ((h ^ 3 / 3 - h ^ 2 / 3 * h) / 2) - ((r ^ 3 / 3 - h ^ 2 / 3 * r) / 2) =
        (r ^ 2 * r - r ^ 3 / 3) / 2 by rw [hr2]; ring]; ring
  rw [hshift, heven, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r h), hI1, hI2,
    show r ^ 3 = (b - a) ^ 3 / (24 * Real.sqrt 3) by
      dsimp [r, h]; rw [div_pow, show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hsq3]
      ring]; ring

/-- **Exact Peano kernel representation for the corrected trapezoidal rule**: for `a ≤ b`, `f, f'`
continuous on `[a, b]` with derivatives `f', f''` on `(a, b)`, and `f''` interval-integrable,
`(∫ x in a..b, f x) - correctedTrapezoidal f f' a b =
  ∫ x in a..b, correctedTrapezoidalPeanoKernel a b x * f'' x`. -/
theorem integral_sub_correctedTrapezoidal_eq_peano {f f' f'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b) :
    (∫ x in a..b, f x) - correctedTrapezoidal f f' a b =
      ∫ x in a..b, correctedTrapezoidalPeanoKernel a b x * f'' x := by
  let K : ℝ → ℝ := correctedTrapezoidalPeanoKernel a b
  let K' : ℝ → ℝ := fun x ↦ x - (a + b) / 2
  have hK_cont := continuous_correctedTrapezoidalPeanoKernel a b
  have hK_deriv : ∀ x : ℝ, HasDerivAt K (K' x) x := fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ ((t - a) * (t - b) + (b - a) ^ 2 / 6) / 2) (K' x) x := by
      convert ((((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).sub_const b)).add_const
        ((b - a) ^ 2 / 6)).div_const 2 using 1; dsimp [K']; ring
    exact hd
  have hf_int : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab
  have hKf''_int : IntervalIntegrable (fun x ↦ K x * f'' x) volume a b :=
    hf''.continuousOn_mul hK_cont.continuousOn
  -- Apply the Fundamental Theorem of Calculus to `K * f' - K' * f`
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t ↦ K t * f' t - K' t * f t) hab
    ((hK_cont.continuousOn.mul hcont').sub
      ((continuous_id.sub continuous_const).continuousOn.mul hcont))
    (fun x hx ↦ (((hK_deriv x).mul (hf' x hx)).sub
      (((hasDerivAt_id' x).sub_const ((a + b) / 2)).mul (hf x hx))).congr_deriv
      (by dsimp [K']; ring)) (hKf''_int.sub hf_int)
  rw [intervalIntegral.integral_sub hKf''_int hf_int,
    show K b = (b - a) ^ 2 / 12 by dsimp [K]; rw [correctedTrapezoidalPeanoKernel_def]; ring,
    show K a = (b - a) ^ 2 / 12 by dsimp [K]; rw [correctedTrapezoidalPeanoKernel_def]; ring,
    show K' b = (b - a) / 2 by dsimp [K']; ring,
    show K' a = -(b - a) / 2 by dsimp [K']; ring] at hftc
  rw [correctedTrapezoidal_def, trapezoidalRule_def]
  change (∫ x in a..b, f x) - ((b - a) / 2 * (f a + f b) - (b - a) ^ 2 / 12 * (f' b - f' a)) =
    ∫ x in a..b, K x * f'' x; linarith

/-- **Sharp Cheng–Sun inequality** for the corrected trapezoidal rule without assuming continuity
or integrability of `f''`: if `a ≤ b`, `f, f'` are continuous on `[a, b]` and differentiable on
`(a, b)` with `m₂ ≤ f'' x ≤ M₂` on `(a, b)`, then
`|(∫ x in a..b, f x) - correctedTrapezoidal f f' a b| ≤
  (b - a) ^ 3 / (36 * Real.sqrt 3) * (M₂ - m₂)`. -/
theorem abs_integral_sub_correctedTrapezoidal_le_chengSun {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    |(∫ x in a..b, f x) - correctedTrapezoidal f f' a b| ≤
      (b - a) ^ 3 / (36 * Real.sqrt 3) * (M₂ - m₂) := by
  rcases hab.eq_or_lt with rfl | _
  · simp
  · -- Step 1: Establish integrability of `f''` and shift by `μ = (m₂ + M₂)/2` via zero-mean kernel
    have hf''_int := intervalIntegrable_of_hasDerivAt_Ioo_bounds hab hf'
      (fun x hx ↦ (hbound x hx).1) (fun x hx ↦ (hbound x hx).2)
    have hK_cont := continuous_correctedTrapezoidalPeanoKernel a b
    let μ : ℝ := (m₂ + M₂) / 2
    have hshift : ∫ x in a..b, correctedTrapezoidalPeanoKernel a b x * f'' x =
        ∫ x in a..b, correctedTrapezoidalPeanoKernel a b x * (f'' x - μ) := by
      have h1 := intervalIntegral.integral_sub (hf''_int.continuousOn_mul hK_cont.continuousOn)
        ((hK_cont.continuousOn.intervalIntegrable_of_Icc hab).const_mul μ)
      rw [intervalIntegral.integral_const_mul, integral_correctedTrapezoidalPeanoKernel, mul_zero,
        sub_zero] at h1
      rw [← h1]; exact intervalIntegral.integral_congr fun x _ ↦ by ring
    -- Step 2: Apply the Peano identity and bound using `‖K‖_{L¹} = (b - a)^3 / (18√3)`
    rw [integral_sub_correctedTrapezoidal_eq_peano hab hcont hcont' hf hf' hf''_int, hshift]
    calc |∫ x in a..b, correctedTrapezoidalPeanoKernel a b x * (f'' x - μ)|
        ≤ ∫ x in a..b, |correctedTrapezoidalPeanoKernel a b x * (f'' x - μ)| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, |correctedTrapezoidalPeanoKernel a b x| * ((M₂ - m₂) / 2) :=
          integral_mono_on_Ioo hab
            ((hf''_int.sub intervalIntegrable_const).continuousOn_mul hK_cont.continuousOn).abs
            ((hK_cont.abs.mul continuous_const).intervalIntegrable a b) fun x hx ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by dsimp [μ]; linarith [(hbound x hx).1],
                by dsimp [μ]; linarith [(hbound x hx).2]⟩) (abs_nonneg _)
      _ = (b - a) ^ 3 / (36 * Real.sqrt 3) * (M₂ - m₂) := by
          rw [intervalIntegral.integral_mul_const, integral_abs_correctedTrapezoidalPeanoKernel hab]
          ring

/-- Strict constant improvement: `1 / (36 * Real.sqrt 3) < 1 / 48`. -/
theorem chengSun_const_lt_forty_eighth : (1 : ℝ) / (36 * Real.sqrt 3) < 1 / 48 := by
  have hlt : (48 : ℝ) < 36 * Real.sqrt 3 := by
    have hsq : (48 : ℝ) ^ 2 < (36 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  exact one_div_lt_one_div_of_lt (by norm_num) hlt

private lemma chengSun_bound_le_forty_eighth {a b m₂ M₂ : ℝ} (hab : a < b) (hmM : m₂ ≤ M₂) :
    (b - a) ^ 3 / (36 * Real.sqrt 3) * (M₂ - m₂) ≤ (b - a) ^ 3 / 48 * (M₂ - m₂) := by
  simpa only [mul_div_assoc', mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left chengSun_const_lt_forty_eighth.le
      (pow_nonneg (sub_pos.mpr hab).le 3)) (sub_nonneg.mpr hmM)

/-- **Weakened $1/48$ corrected trapezoidal oscillation bound**: under the hypotheses of
`PaperLib.Quadrature.abs_integral_sub_correctedTrapezoidal_le_chengSun`,
`|(∫ x in a..b, f x) - correctedTrapezoidal f f' a b| ≤ (b - a) ^ 3 / 48 * (M₂ - m₂)`. -/
theorem abs_integral_sub_correctedTrapezoidal_le {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    |(∫ x in a..b, f x) - correctedTrapezoidal f f' a b| ≤ (b - a) ^ 3 / 48 * (M₂ - m₂) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · exact (abs_integral_sub_correctedTrapezoidal_le_chengSun hab hcont hcont' hf hf' hbound).trans
      (chengSun_bound_le_forty_eighth hlt ((hbound ((a + b) / 2) ⟨by linarith, by linarith⟩).1.trans
        (hbound ((a + b) / 2) ⟨by linarith, by linarith⟩).2))

/-- **Trapezoidal reduction for equal endpoint derivatives**: when `f' a = f' b`,
`|(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ (b - a) ^ 3 / (36 * Real.sqrt 3) * (M₂ - m₂)`. -/
theorem abs_integral_sub_trapezoidalRule_le_of_deriv_eq {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) (hf'eq : f' a = f' b) :
    |(∫ x in a..b, f x) - trapezoidalRule f a b| ≤
      (b - a) ^ 3 / (36 * Real.sqrt 3) * (M₂ - m₂) := by
  have hct : correctedTrapezoidal f f' a b = trapezoidalRule f a b := by
    rw [correctedTrapezoidal_def, hf'eq, sub_self, mul_zero, sub_zero]
  exact hct ▸ abs_integral_sub_correctedTrapezoidal_le_chengSun hab hcont hcont' hf hf' hbound

/-- **Periodic trapezoidal error bound**: for `a < b`, `(b - a)`-periodic `f` differentiable on
`[a, b]` with `f'` continuous on `[a, b]` and `m₂ ≤ f'' ≤ M₂` on `(a, b)`,
`|(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ (b - a) ^ 3 / (36 * Real.sqrt 3) * (M₂ - m₂)`. -/
theorem abs_integral_sub_trapezoidalRule_le_periodic {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a < b) (hper : Function.Periodic f (b - a))
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hcont' : ContinuousOn f' (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    |(∫ x in a..b, f x) - trapezoidalRule f a b| ≤
      (b - a) ^ 3 / (36 * Real.sqrt 3) * (M₂ - m₂) := by
  have hfb' : HasDerivAt f (f' a) b :=
    (((by simpa only [sub_sub_cancel] using hf a (left_mem_Icc.mpr hab.le) :
        HasDerivAt f (f' a) (b - (b - a))).comp b
      ((hasDerivAt_id b).sub_const (b - a))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        have hx := hper (x - (b - a)); rw [sub_add_cancel] at hx
        simpa only [Function.comp_apply, id_eq] using hx)).congr_deriv (mul_one _)
  exact abs_integral_sub_trapezoidalRule_le_of_deriv_eq hab.le
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) hcont'
    (fun x hx ↦ hf x (Ioo_subset_Icc_self hx)) hf' hbound
    (hfb'.unique (hf b (right_mem_Icc.mpr hab.le)))

end CorrectedTrapezoid

/-! ### 5. Sharpness and Comparison Witnesses -/

section Witnesses

/-- **Smooth saturation of the $1 / 8$ oscillation constant** on `[0, 1]`: for every `c < 1 / 8`,
`f x = √((x - 1 / 2)^2 + ε^2)` satisfies `-1 ≤ f' ≤ 1` (`M₁ - m₁ = 2`) and error `> 2c`. -/
theorem exists_contDiff_trapezoidalRule_oscillation_gt {c : ℝ} (hc : c < 1 / 8) :
    ∃ f f' : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ (∀ x, HasDerivAt f (f' x) x) ∧
      (∀ x, -1 ≤ f' x ∧ f' x ≤ 1) ∧
      c * ((1 : ℝ) - (-1)) < |(∫ x in (0 : ℝ)..1, f x) - trapezoidalRule f 0 1| := by
  let ε : ℝ := (1 / 8 - c) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let f : ℝ → ℝ := fun x ↦ Real.sqrt ((x - 1 / 2) ^ 2 + ε ^ 2)
  let f' : ℝ → ℝ := fun x ↦ (x - 1 / 2) / Real.sqrt ((x - 1 / 2) ^ 2 + ε ^ 2)
  have hpos_inside : ∀ x : ℝ, (x - 1 / 2) ^ 2 + ε ^ 2 ≠ 0 := fun x ↦ by positivity
  refine ⟨f, f', (by fun_prop : ContDiff ℝ ⊤ fun x : ℝ ↦ (x - 1 / 2) ^ 2 + ε ^ 2).sqrt
    hpos_inside, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · -- Step 1: Differentiate `f` everywhere and verify `f'` is the exact derivative
    have h1 := (((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 2).add_const (ε ^ 2)
    convert h1.sqrt (hpos_inside x) using 1; dsimp [f']; simp only [pow_one, mul_one]; field_simp
  · -- Step 2: Bound `|f' x| ≤ 1`
    have hsp : 0 < Real.sqrt ((x - 1 / 2) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine abs_le.mp ?_; dsimp [f']
    rw [abs_div, abs_of_pos hsp, div_le_one hsp, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  · -- Step 3: Upper-bound `∫_0^1 f ≤ 1/4 + ε` against `trapezoidalRule f 0 1 ≥ 1/2`
    have h_abs_int : ∫ x in (0 : ℝ)..1, |x - 1 / 2| = 1 / 4 := by
      have hc : Continuous (fun x : ℝ ↦ |x - 1 / 2|) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1),
        intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1 / 2)
          (g := fun x : ℝ ↦ (1 / 2 : ℝ) - x) fun x hx ↦ by
            rw [uIcc_of_le (by norm_num)] at hx; rw [abs_of_nonpos (by linarith [hx.2]), neg_sub],
        intervalIntegral.integral_congr (a := (1 / 2 : ℝ)) (b := 1)
          (g := fun x : ℝ ↦ x - (1 / 2 : ℝ)) fun x hx ↦ by
            rw [uIcc_of_le (by norm_num)] at hx; exact abs_of_nonneg (by linarith [hx.1]),
        integral_const_sub_id, integral_id_sub_const]; norm_num
    have hint_le : ∫ x in (0 : ℝ)..1, f x ≤ 1 / 4 + ε :=
      (intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        ((by dsimp [f]; fun_prop : Continuous f).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ ↦ |x - 1 / 2| + ε).intervalIntegrable 0 1)
        fun x _ ↦ by
          dsimp [f]; rw [← Real.sqrt_sq (add_nonneg (abs_nonneg (x - 1 / 2)) hε.le)]
          refine Real.sqrt_le_sqrt ?_; rw [add_sq, sq_abs]
          nlinarith [abs_nonneg (x - 1 / 2), hε]).trans_eq (by
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x : ℝ ↦ |x - 1 / 2|).intervalIntegrable 0 1)
          intervalIntegrable_const, h_abs_int, intervalIntegral.integral_const, smul_eq_mul]; ring)
    have hf0 : (1 / 2 : ℝ) ≤ f 0 := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
    have hf1 : (1 / 2 : ℝ) ≤ f 1 := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
    have hgap : c * ((1 : ℝ) - (-1)) < trapezoidalRule f 0 1 - ∫ x in (0 : ℝ)..1, f x := by
      rw [trapezoidalRule_def]; dsimp [ε] at *; linarith
    rw [abs_sub_comm]; exact lt_of_lt_of_le hgap (le_abs_self _)

/-- **Quartic benchmark on `[0, 1]`**:
`(∫ x in 0..1, x ^ 4) - correctedTrapezoidal (fun x ↦ x ^ 4) (fun x ↦ 4 * x ^ 3) 0 1 = 1 / 30`. -/
theorem integral_pow_four_sub_correctedTrapezoidal :
    (∫ x in (0 : ℝ)..1, x ^ 4) -
      correctedTrapezoidal (fun x : ℝ ↦ x ^ 4) (fun x : ℝ ↦ 4 * x ^ 3) 0 1 = 1 / 30 := by
  rw [integral_pow, correctedTrapezoidal_def, trapezoidalRule_def]; norm_num

/-- **Strict quartic comparison**: `1 / 30 < 12 / (36 * Real.sqrt 3)` and `1 / 30 < 12 / 48`. -/
theorem one_div_thirty_lt_quartic_chengSun_bound :
    (1 / 30 : ℝ) < 12 / (36 * Real.sqrt 3) ∧ (1 / 30 : ℝ) < 12 / 48 := by
  refine ⟨?_, by norm_num⟩
  have hlt : 36 * Real.sqrt 3 < (360 : ℝ) := by
    have hsq : (36 * Real.sqrt 3) ^ 2 < (360 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

end Witnesses
end PaperLib.Quadrature
