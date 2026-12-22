/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Piecewise $C^2$ and Lipschitz Composite Trapezoidal Quadrature

This module establishes $O(h^2)$ error bounds for single-panel and uniform-grid composite
trapezoidal quadrature when the integrand is globally Lipschitz on $[a, b]$ and twice continuously
differentiable away from a finite set $S \subset \mathbb{R}$ of singular seam points, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Single-panel Lipschitz bound**
   (`Quadrature.abs_integral_sub_trapezoidalRule_le_of_lipschitzOn`):
   splitting at the midpoint gives $|\int_u^v f(x)\,\mathrm{d}x - T(f; u, v)| \le L (v - u)^2 / 4$
   without requiring differentiability.
2. **Single-panel interior-$C^2$ bound**
   (`Quadrature.abs_integral_sub_trapezoidalRule_le_of_interior_C2`):
   assuming only continuity on $[u, v]$ and $C^2$ regularity on the open interior $(u, v)$ with
   $|f''| \le M_2$, taking $\varepsilon \to 0^+$ in the closed-interval Peano error bound on
   $[u + \varepsilon, v - \varepsilon]$ yields
   $|\int_u^v f(x)\,\mathrm{d}x - T(f; u, v)| \le M_2 (v - u)^3 / 12$.
3. **Piecewise-$C^2$ composite $O(h^2)$ bound and nodal stability**
   (`Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_lipschitzOn_of_panel_bound`,
   `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewiseC2`,
   `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_singleSeamC2`,
   `Quadrature.exists_const_compositeTrapezoidal_piecewiseC2_le`,
   `Quadrature.abs_compositeTrapezoidal_sub_le_of_nodal_bound`): since the open interiors of the
   $N$ uniform subpanels are pairwise disjoint, at most $|S|$ panels contain a singular point in
   their interior and incur $O(h^2)$ Lipschitz error, while the remaining panels incur $O(h^3)$
   smooth error, preserving the global $O(h^2) = O(N^{-2})$ rate; nodal perturbations bounded by
   $\varepsilon$ alter the composite rule by at most $(b - a)\varepsilon$.
4. **Sharpness and discontinuous counterexamples**: the $1 / (4 N^2)$ composite bound and exact
   $1 / 4$ single-panel error on $f(x) = |x - 1/2|$ over $[0, 1]$ (showing optimality of the
   leading constant $1 / 4$), together with jump-discontinuity counterexamples
   $t \mapsto \mathbf{1}_{t \ge 1/2}$ (exact error $-1 / (2 n)$ on even grids $n = 2 m$, failing
   $O(n^{-2})$, while symmetrically canceling to $0$ on odd grids) and
   $t \mapsto \mathbf{1}_{t > 0}$ (exact error $1 / (2 n)$ for every $n \ge 1$).

## Main declarations

* `Quadrature.abs_integral_sub_trapezoidalRule_le_of_lipschitzOn`
* `Quadrature.abs_integral_sub_trapezoidalRule_le_of_interior_C2`
* `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_lipschitzOn_of_panel_bound`
* `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewiseC2`
* `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_singleSeamC2`
* `Quadrature.exists_const_compositeTrapezoidal_piecewiseC2_le`
* `Quadrature.abs_compositeTrapezoidal_sub_le_of_nodal_bound`
* `Quadrature.abs_integral_sub_compositeTrapezoidal_kinkedHalf_le`
* `Quadrature.abs_integral_sub_trapezoidalRule_kinkedHalf_eq`
* `Quadrature.compositeTrapezoidal_kinkedHalf_counterexample_small_const`
* `Quadrature.integral_step_half_unit`
* `Quadrature.integral_sub_compositeTrapezoidal_step_half_even`
* `Quadrature.integral_sub_compositeTrapezoidal_step_half_odd`
* `Quadrature.not_inv_sq_bound_compositeTrapezoidal_step_half`
* `Quadrature.integral_sub_compositeTrapezoidal_step_zero_unit`

## References

* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press,
  1984, `doi:10.1016/c2013-0-10566-1`, ISBN `9780122063602`.
* E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  2003, `doi:10.1017/cbo9780511801181`, ISBN `9780511801181`.
* H. Braß and K. Petras, *Quadrature Theory*, Mathematical Surveys and Monographs **178**,
  American Mathematical Society, 2011, `doi:10.1090/surv/178`.
* Dang Quang A, Dang Quang Long, *A unified approach to study the existence and numerical
  solution of functional differential equation*, arXiv:2101.09519 (2021) (source licensed under
  CC BY 4.0).
## Tags

numerical quadrature, composite trapezoidal rule, Peano kernel, Lipschitz, piecewise C2
-/

public section

namespace Quadrature

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

private lemma continuousOn_of_lipschitz {f : ℝ → ℝ} {s : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * |x - y|) : ContinuousOn f s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases hL.eq_or_lt with rfl | hL_pos
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    have h0 := hLip y hy x hx
    rw [zero_mul] at h0
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h0 hε
  · refine ⟨ε / L, div_pos hε hL_pos, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc
      |f y - f x| ≤ L * |y - x| := hLip y hy x hx
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hxy hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma integral_sub_const_left (a b : ℝ) :
    ∫ x in a..b, (x - a) = (b - a) ^ 2 / 2 := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (t - a) * (t - a) / 2) (x - a) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    convert (h1.mul h1).div_const 2 using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.sub continuous_const).intervalIntegrable a b)]
  ring

private lemma integral_const_sub_right (a b : ℝ) :
    ∫ x in a..b, (b - x) = (b - a) ^ 2 / 2 := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -((b - t) * (b - t) / 2)) (b - x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ b - t) (-1) x := (hasDerivAt_id x).const_sub b
    convert ((h1.mul h1).div_const 2).neg using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable a b)]
  ring

/-- **Single-panel Lipschitz trapezoidal error bound**: if `u ≤ v`, `0 ≤ L`, and
`|f x - f y| ≤ L * |x - y|` for all `x, y ∈ Icc u v`, then
`|(∫ x in u..v, f x) - trapezoidalRule f u v| ≤ L * (v - u) ^ 2 / 4`. -/
theorem abs_integral_sub_trapezoidalRule_le_of_lipschitzOn {f : ℝ → ℝ} {u v L : ℝ}
    (huv : u ≤ v) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |f x - f y| ≤ L * |x - y|) :
    |(∫ x in u..v, f x) - trapezoidalRule f u v| ≤ L * (v - u) ^ 2 / 4 := by
  let m : ℝ := (u + v) / 2
  have hum : u ≤ m := by dsimp [m]; linarith
  have hmv : m ≤ v := by dsimp [m]; linarith
  have hf_cont : ContinuousOn f (Icc u v) := continuousOn_of_lipschitz hL hLip
  have hsub_left : Icc u m ⊆ Icc u v := fun x hx ↦ ⟨hx.1, hx.2.trans hmv⟩
  have hsub_right : Icc m v ⊆ Icc u v := fun x hx ↦ ⟨hum.trans hx.1, hx.2⟩
  have hint_left : IntervalIntegrable f volume u m :=
    (hf_cont.mono hsub_left).intervalIntegrable_of_Icc hum
  have hint_right : IntervalIntegrable f volume m v :=
    (hf_cont.mono hsub_right).intervalIntegrable_of_Icc hmv
  have hsplit : (∫ x in u..v, f x) - trapezoidalRule f u v =
      (∫ x in u..m, (f x - f u)) + ∫ x in m..v, (f x - f v) := by
    rw [← integral_add_adjacent_intervals hint_left hint_right,
      intervalIntegral.integral_sub hint_left intervalIntegrable_const,
      intervalIntegral.integral_sub hint_right intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      trapezoidalRule_def]
    dsimp [m]
    ring
  have hbound_left : |∫ x in u..m, (f x - f u)| ≤ L * (m - u) ^ 2 / 2 := by
    have hint_abs : IntervalIntegrable (fun x ↦ |f x - f u|) volume u m :=
      ((hf_cont.mono hsub_left).sub continuousOn_const).abs.intervalIntegrable_of_Icc hum
    have hint_lin : IntervalIntegrable (fun x ↦ L * (x - u)) volume u m :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable u m
    have hmono : ∫ x in u..m, |f x - f u| ≤ ∫ x in u..m, L * (x - u) := by
      refine integral_mono_on hum hint_abs hint_lin fun x hx ↦ ?_
      have hxu : 0 ≤ x - u := sub_nonneg.mpr hx.1
      simpa only [abs_of_nonneg hxu] using hLip x (hsub_left hx) u ⟨le_rfl, huv⟩
    have hint_eval : ∫ x in u..m, L * (x - u) = L * (m - u) ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_sub_const_left u m]
      ring
    exact (abs_integral_le_integral_abs hum).trans (hmono.trans_eq hint_eval)
  have hbound_right : |∫ x in m..v, (f x - f v)| ≤ L * (v - m) ^ 2 / 2 := by
    have hint_abs : IntervalIntegrable (fun x ↦ |f x - f v|) volume m v :=
      ((hf_cont.mono hsub_right).sub continuousOn_const).abs.intervalIntegrable_of_Icc hmv
    have hint_lin : IntervalIntegrable (fun x ↦ L * (v - x)) volume m v :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable m v
    have hmono : ∫ x in m..v, |f x - f v| ≤ ∫ x in m..v, L * (v - x) := by
      refine integral_mono_on hmv hint_abs hint_lin fun x hx ↦ ?_
      have hvx : x - v ≤ 0 := sub_nonpos.mpr hx.2
      have hlip_x := hLip x (hsub_right hx) v ⟨huv, le_rfl⟩
      rwa [abs_of_nonpos hvx, neg_sub] at hlip_x
    have hint_eval : ∫ x in m..v, L * (v - x) = L * (v - m) ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_const_sub_right m v]
      ring
    exact (abs_integral_le_integral_abs hmv).trans (hmono.trans_eq hint_eval)
  have hsum_le : L * (m - u) ^ 2 / 2 + L * (v - m) ^ 2 / 2 = L * (v - u) ^ 2 / 4 := by
    dsimp [m]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hbound_left hbound_right).trans_eq hsum_le)

/-- **Single-panel interior-$C^2$ trapezoidal error bound**: if `u ≤ v`, `f` is continuous on
`Icc u v`, `0 ≤ M₂`, and on the open interior `Ioo u v` the function `f` has derivative `f'` with
derivative `f''` continuous on `Ioo u v` and `|f'' x| ≤ M₂`, then
`|(∫ x in u..v, f x) - trapezoidalRule f u v| ≤ M₂ * (v - u) ^ 3 / 12`. -/
theorem abs_integral_sub_trapezoidalRule_le_of_interior_C2 {f f' f'' : ℝ → ℝ} {u v M₂ : ℝ}
    (huv : u ≤ v) (hf_cont : ContinuousOn f (Icc u v)) (hM₂ : 0 ≤ M₂)
    (hf : ∀ x ∈ Ioo u v, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Ioo u v))
    (hbound : ∀ x ∈ Ioo u v, |f'' x| ≤ M₂) :
    |(∫ x in u..v, f x) - trapezoidalRule f u v| ≤ M₂ * (v - u) ^ 3 / 12 := by
  rcases huv.eq_or_lt with huv_eq | huv_lt
  · have hzero : |(∫ x in u..v, f x) - trapezoidalRule f u v| = 0 := by
      rw [huv_eq, integral_same, trapezoidalRule_self, sub_self, abs_zero]
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    rw [hzero]
    positivity
  · have hδ : 0 < (v - u) / 2 := by linarith
    have hmem_nhds : Ioo (0 : ℝ) ((v - u) / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
    have hbound_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |(∫ x in (u + ε)..(v - ε), f x) - trapezoidalRule f (u + ε) (v - ε)| ≤
          M₂ * ((v - ε) - (u + ε)) ^ 3 / 12 := by
      filter_upwards [hmem_nhds] with ε hε
      have hle : u + ε ≤ v - ε := by linarith [hε.1, hε.2]
      have hsub : Icc (u + ε) (v - ε) ⊆ Ioo u v := fun x hx ↦
        ⟨by linarith [hε.1, hx.1], by linarith [hε.1, hx.2]⟩
      have hf''_int : IntervalIntegrable f'' volume (u + ε) (v - ε) :=
        (hf''.mono hsub).intervalIntegrable_of_Icc hle
      exact intervalIntegral.abs_integral_sub_trapezoidalRule_le hle
        (fun x hx ↦ hf x (hsub hx))
        (fun x hx ↦ hf' x (hsub hx))
        hf''_int
        (fun x hx ↦ hbound x (hsub hx))
    have htend_left_pt : Tendsto (fun ε : ℝ ↦ u + ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc u v] u) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun ε : ℝ ↦ u + ε) := continuous_const.add continuous_id
        simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [hmem_nhds] with ε hε
        exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have htend_right_pt : Tendsto (fun ε : ℝ ↦ v - ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc u v] v) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun ε : ℝ ↦ v - ε) := continuous_const.sub continuous_id
        simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [hmem_nhds] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hf_int_uv : IntegrableOn f (uIcc u v) volume := by
      rw [uIcc_of_le huv_lt.le]
      exact hf_cont.integrableOn_Icc
    have hF_cont : ContinuousOn (fun t : ℝ ↦ ∫ x in u..t, f x) (Icc u v) := by
      simpa only [uIcc_of_le huv_lt.le] using continuousOn_primitive_interval hf_int_uv
    have htend_Fu : Tendsto (fun ε : ℝ ↦ ∫ x in u..(u + ε), f x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := (hF_cont.continuousWithinAt ⟨le_rfl, huv_lt.le⟩).tendsto.comp htend_left_pt
      simpa only [Function.comp_def, integral_same] using hc
    have htend_Fv :
        Tendsto (fun ε : ℝ ↦ ∫ x in u..(v - ε), f x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in u..v, f x)) :=
      (hF_cont.continuousWithinAt ⟨huv_lt.le, le_rfl⟩).tendsto.comp htend_right_pt
    have htend_int :
        Tendsto (fun ε : ℝ ↦ ∫ x in (u + ε)..(v - ε), f x) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x in u..v, f x)) := by
      have hdiff := htend_Fv.sub htend_Fu
      rw [sub_zero] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [hmem_nhds] with ε hε
      have hsub1 : Icc u (u + ε) ⊆ Icc u v := fun x hx ↦ ⟨hx.1, by linarith [hx.2, hε.2]⟩
      have hsub2 : Icc u (v - ε) ⊆ Icc u v := fun x hx ↦ ⟨hx.1, by linarith [hx.2, hε.1]⟩
      have hi1 : IntervalIntegrable f volume u (u + ε) :=
        (hf_cont.mono hsub1).intervalIntegrable_of_Icc (by linarith [hε.1])
      have hi2 : IntervalIntegrable f volume u (v - ε) :=
        (hf_cont.mono hsub2).intervalIntegrable_of_Icc (by linarith [hε.2])
      exact integral_interval_sub_left hi2 hi1
    have htend_trap :
        Tendsto (fun ε : ℝ ↦ trapezoidalRule f (u + ε) (v - ε)) (𝓝[>] (0 : ℝ))
          (𝓝 (trapezoidalRule f u v)) := by
      simp only [trapezoidalRule_def]
      have hfu := (hf_cont.continuousWithinAt ⟨le_rfl, huv_lt.le⟩).tendsto.comp htend_left_pt
      have hfv := (hf_cont.continuousWithinAt ⟨huv_lt.le, le_rfl⟩).tendsto.comp htend_right_pt
      have hlen :
          Tendsto (fun ε : ℝ ↦ ((v - ε) - (u + ε)) / 2) (𝓝[>] (0 : ℝ)) (𝓝 ((v - u) / 2)) := by
        have hcont : Continuous (fun ε : ℝ ↦ ((v - ε) - (u + ε)) / 2) := by fun_prop
        simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact hlen.mul (hfu.add hfv)
    have htend_lhs :
        Tendsto (fun ε : ℝ ↦ |(∫ x in (u + ε)..(v - ε), f x) - trapezoidalRule f (u + ε) (v - ε)|)
          (𝓝[>] (0 : ℝ)) (𝓝 |(∫ x in u..v, f x) - trapezoidalRule f u v|) :=
      (htend_int.sub htend_trap).abs
    have htend_rhs :
        Tendsto (fun ε : ℝ ↦ M₂ * ((v - ε) - (u + ε)) ^ 3 / 12) (𝓝[>] (0 : ℝ))
          (𝓝 (M₂ * (v - u) ^ 3 / 12)) := by
      have hcont : Continuous (fun ε : ℝ ↦ M₂ * ((v - ε) - (u + ε)) ^ 3 / 12) := by fun_prop
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hbound_ev

/-- **Composite trapezoidal $O(h^2)$ bound from Lipschitz regularity and smooth panel estimates**:
if `a ≤ b`, `0 < N`, `0 ≤ L`, `0 ≤ M₂`, `f` is `L`-Lipschitz on `Icc a b`, and on every subpanel
`Icc u v ⊆ Icc a b` (`u < v`) whose open interior `Ioo u v` is disjoint from `S : Finset ℝ`,
`|(∫ x in u..v, f x) - trapezoidalRule f u v| ≤ M₂ * (v - u) ^ 3 / 12`, then
`|(∫ x in a..b, f x) - compositeTrapezoidal f a b N| ≤
  ((S.card : ℝ) * L / 4 + M₂ * (b - a) / 12) * ((b - a) / N) ^ 2`. -/
theorem abs_integral_sub_compositeTrapezoidal_le_of_lipschitzOn_of_panel_bound
    {f : ℝ → ℝ} {a b L M₂ : ℝ} {N : ℕ} {S : Finset ℝ}
    (hab : a ≤ b) (hN : 0 < N) (hL : 0 ≤ L) (hM₂ : 0 ≤ M₂)
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hpanel : ∀ u v : ℝ, u < v → Icc u v ⊆ Icc a b → (∀ s ∈ S, s ∉ Ioo u v) →
      |(∫ x in u..v, f x) - trapezoidalRule f u v| ≤ M₂ * (v - u) ^ 3 / 12) :
    |(∫ x in a..b, f x) - compositeTrapezoidal f a b N| ≤
      ((S.card : ℝ) * L / 4 + M₂ * (b - a) / 12) * ((b - a) / N) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp [compositeTrapezoidal_self]
  · let x : ℕ → ℝ := trapezoidalNode a b N
    let h : ℝ := trapezoidalStep a b N
    have hN0 : N ≠ 0 := hN.ne'
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hh_pos : 0 < h := trapezoidalStep_pos hab_lt hN
    have hf_cont : ContinuousOn f (Icc a b) := continuousOn_of_lipschitz hL hLip
    have hx_sub : ∀ k : ℕ, x (k + 1) - x k = h := fun k ↦ trapezoidalNode_succ_sub a b N k
    have hx_lt : ∀ k : ℕ, x k < x (k + 1) := fun k ↦ by linarith [hx_sub k]
    have hsub_Icc : ∀ k < N, Icc (x k) (x (k + 1)) ⊆ Icc a b := fun k hk ↦
      Icc_subset_Icc (trapezoidalNode_mem_Icc hab_lt.le hN0 hk.le).1
        (trapezoidalNode_mem_Icc hab_lt.le hN0 hk).2
    have hsplit : ∫ t in a..b, f t =
        ∑ k ∈ Finset.range N, ∫ t in x k..x (k + 1), f t := by
      have hint : ∀ k < N, IntervalIntegrable f volume (x k) (x (k + 1)) := fun k hk ↦
        (hf_cont.mono (hsub_Icc k hk)).intervalIntegrable_of_Icc (hx_lt k).le
      have hsum := sum_integral_adjacent_intervals (a := x) (n := N) (f := f) hint
      rw [show x 0 = a from trapezoidalNode_zero a b N,
        show x N = b from trapezoidalNode_self a b hN0] at hsum
      exact hsum.symm
    let err : ℕ → ℝ := fun k ↦
      (∫ t in x k..x (k + 1), f t) - trapezoidalRule f (x k) (x (k + 1))
    have hdiff_sum : (∫ t in a..b, f t) - compositeTrapezoidal f a b N =
        ∑ k ∈ Finset.range N, err k := by
      rw [hsplit, compositeTrapezoidal_def, ← Finset.sum_sub_distrib]
    classical
    let P : ℕ → Prop := fun k ↦ ∃ s ∈ S, s ∈ Ioo (x k) (x (k + 1))
    let bad : Finset ℕ := (Finset.range N).filter P
    let good : Finset ℕ := (Finset.range N).filter (fun k ↦ ¬ P k)
    let pick : ℕ → ℝ := fun k ↦ if hk : P k then hk.choose else 0
    have hpick_mem : ∀ k ∈ bad, pick k ∈ S ∧ pick k ∈ Ioo (x k) (x (k + 1)) := by
      intro k hk
      have hkP : P k := (Finset.mem_filter.mp hk).2
      dsimp only [pick]
      rw [dite_eq_left hkP]
      exact hkP.choose_spec
    have hbad_card : bad.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro k hk
        exact Finset.mem_coe.mpr (hpick_mem k hk).1
      · intro j hj k hk hjk
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · exfalso
          have h1 : pick j < x (j + 1) := (hpick_mem j hj).2.2
          have h2 : x (j + 1) ≤ x k := trapezoidalNode_mono hab_lt.le N hlt
          have h3 : x k < pick k := (hpick_mem k hk).2.1
          linarith
        · rfl
        · exfalso
          have h1 : pick k < x (k + 1) := (hpick_mem k hk).2.2
          have h2 : x (k + 1) ≤ x j := trapezoidalNode_mono hab_lt.le N hgt
          have h3 : x j < pick j := (hpick_mem j hj).2.1
          linarith
    have hgood_card : good.card ≤ N := by
      simpa only [Finset.card_range] using Finset.card_filter_le (Finset.range N) (fun k ↦ ¬ P k)
    have hbad_bound : ∀ k ∈ bad, |err k| ≤ L * h ^ 2 / 4 := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hsub := hsub_Icc k hk_lt
      have herr_k := abs_integral_sub_trapezoidalRule_le_of_lipschitzOn (hx_lt k).le hL
        (fun y hy z hz ↦ hLip y (hsub hy) z (hsub hz))
      simpa only [hx_sub k] using herr_k
    have hgood_bound : ∀ k ∈ good, |err k| ≤ M₂ * h ^ 3 / 12 := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hk_lt : k < N := Finset.mem_range.mp hk_mem.1
      have hno_sing : ∀ s ∈ S, s ∉ Ioo (x k) (x (k + 1)) := by
        intro s hs hmem
        exact hk_mem.2 ⟨s, hs, hmem⟩
      have herr_k := hpanel (x k) (x (k + 1)) (hx_lt k) (hsub_Icc k hk_lt) hno_sing
      simpa only [hx_sub k] using herr_k
    have hsum_bad : ∑ k ∈ bad, |err k| ≤ (S.card : ℝ) * (L * h ^ 2 / 4) := by
      calc
        ∑ k ∈ bad, |err k| ≤ ∑ _k ∈ bad, (L * h ^ 2 / 4) := Finset.sum_le_sum hbad_bound
        _ = (bad.card : ℝ) * (L * h ^ 2 / 4) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * (L * h ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbad_card) (by positivity)
    have hsum_good : ∑ k ∈ good, |err k| ≤ (N : ℝ) * (M₂ * h ^ 3 / 12) := by
      calc
        ∑ k ∈ good, |err k| ≤ ∑ _k ∈ good, (M₂ * h ^ 3 / 12) := Finset.sum_le_sum hgood_bound
        _ = (good.card : ℝ) * (M₂ * h ^ 3 / 12) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (M₂ * h ^ 3 / 12) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgood_card) (by positivity)
    have halg : (S.card : ℝ) * (L * h ^ 2 / 4) + (N : ℝ) * (M₂ * h ^ 3 / 12) =
        ((S.card : ℝ) * L / 4 + M₂ * (b - a) / 12) * ((b - a) / N) ^ 2 := by
      dsimp only [h]
      rw [trapezoidalStep_def]
      field_simp
    calc
      |(∫ t in a..b, f t) - compositeTrapezoidal f a b N|
          = |∑ k ∈ Finset.range N, err k| := by rw [hdiff_sum]
      _ ≤ ∑ k ∈ Finset.range N, |err k| := Finset.abs_sum_le_sum_abs _ _
      _ = (∑ k ∈ bad, |err k|) + ∑ k ∈ good, |err k| :=
        (Finset.sum_filter_add_sum_filter_not (Finset.range N) P (fun k ↦ |err k|)).symm
      _ ≤ (S.card : ℝ) * (L * h ^ 2 / 4) + (N : ℝ) * (M₂ * h ^ 3 / 12) :=
        add_le_add hsum_bad hsum_good
      _ = ((S.card : ℝ) * L / 4 + M₂ * (b - a) / 12) * ((b - a) / N) ^ 2 := halg

/-- **Composite trapezoidal $O(h^2)$ error bound for Lipschitz piecewise-$C^2$ functions**:
if `a ≤ b`, `0 < N`, `0 ≤ L`, `0 ≤ M₂`, `f` is continuous and `L`-Lipschitz on `Icc a b`, and on
every open subinterval `Ioo u v` (`u < v`, `Icc u v ⊆ Icc a b`) disjoint from `S : Finset ℝ`, `f`
is twice differentiable with continuous second derivative bounded in magnitude by `M₂`, then
`|(∫ x in a..b, f x) - compositeTrapezoidal f a b N| ≤
  ((S.card : ℝ) * L / 4 + M₂ * (b - a) / 12) * ((b - a) / N) ^ 2`. -/
theorem abs_integral_sub_compositeTrapezoidal_le_of_piecewiseC2 {f : ℝ → ℝ} {a b L M₂ : ℝ}
    {N : ℕ} {S : Finset ℝ} (hab : a ≤ b) (hN : 0 < N) (hL : 0 ≤ L) (hM₂ : 0 ≤ M₂)
    (hf_cont : ContinuousOn f (Icc a b))
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hC2 : ∀ u v : ℝ, u < v → Icc u v ⊆ Icc a b → (∀ s ∈ S, s ∉ Ioo u v) →
      ∃ f' f'' : ℝ → ℝ,
        (∀ x ∈ Ioo u v, HasDerivAt f (f' x) x) ∧
        (∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x) ∧
        ContinuousOn f'' (Ioo u v) ∧
        (∀ x ∈ Ioo u v, |f'' x| ≤ M₂)) :
    |(∫ x in a..b, f x) - compositeTrapezoidal f a b N| ≤
      ((S.card : ℝ) * L / 4 + M₂ * (b - a) / 12) * ((b - a) / N) ^ 2 := by
  refine abs_integral_sub_compositeTrapezoidal_le_of_lipschitzOn_of_panel_bound
    hab hN hL hM₂ hLip fun u v huv hsub hno ↦ ?_
  obtain ⟨f', f'', hf, hf', hf'', hbound⟩ := hC2 u v huv hsub hno
  exact abs_integral_sub_trapezoidalRule_le_of_interior_C2 huv.le
    (hf_cont.mono hsub) hM₂ hf hf' hf'' hbound

/-- **Single-seam specialization** of `abs_integral_sub_compositeTrapezoidal_le_of_piecewiseC2` for
`S = {c}`:
`|(∫ x in a..b, f x) - compositeTrapezoidal f a b N| ≤
  (L / 4 + M₂ * (b - a) / 12) * ((b - a) / N) ^ 2`. -/
theorem abs_integral_sub_compositeTrapezoidal_le_of_singleSeamC2 {f : ℝ → ℝ} {a b c L M₂ : ℝ}
    {N : ℕ} (hab : a ≤ b) (hN : 0 < N) (hL : 0 ≤ L) (hM₂ : 0 ≤ M₂)
    (hf_cont : ContinuousOn f (Icc a b))
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hC2 : ∀ u v : ℝ, u < v → Icc u v ⊆ Icc a b → c ∉ Ioo u v →
      ∃ f' f'' : ℝ → ℝ,
        (∀ x ∈ Ioo u v, HasDerivAt f (f' x) x) ∧
        (∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x) ∧
        ContinuousOn f'' (Ioo u v) ∧
        (∀ x ∈ Ioo u v, |f'' x| ≤ M₂)) :
    |(∫ x in a..b, f x) - compositeTrapezoidal f a b N| ≤
      (L / 4 + M₂ * (b - a) / 12) * ((b - a) / N) ^ 2 := by
  have hpiece := abs_integral_sub_compositeTrapezoidal_le_of_piecewiseC2 (S := {c})
    hab hN hL hM₂ hf_cont hLip fun u v huv hsub hc ↦
      hC2 u v huv hsub (hc c (Finset.mem_singleton_self c))
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using hpiece

/-- **Uniform $O(N^{-2})$ composite trapezoidal error constant**: under the Lipschitz and
piecewise-$C^2$ hypotheses of `abs_integral_sub_compositeTrapezoidal_le_of_piecewiseC2`, there
exists `C ≥ 0` independent of `N` such that
`|(∫ x in a..b, f x) - compositeTrapezoidal f a b N| ≤ C / (N : ℝ) ^ 2` for every `0 < N`. -/
theorem exists_const_compositeTrapezoidal_piecewiseC2_le {f : ℝ → ℝ} {a b L M₂ : ℝ} {S : Finset ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hM₂ : 0 ≤ M₂) (hf_cont : ContinuousOn f (Icc a b))
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hC2 : ∀ u v : ℝ, u < v → Icc u v ⊆ Icc a b → (∀ s ∈ S, s ∉ Ioo u v) →
      ∃ f' f'' : ℝ → ℝ,
        (∀ x ∈ Ioo u v, HasDerivAt f (f' x) x) ∧
        (∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x) ∧
        ContinuousOn f'' (Ioo u v) ∧
        (∀ x ∈ Ioo u v, |f'' x| ≤ M₂)) :
    ∃ C ≥ 0, ∀ N : ℕ, 0 < N →
      |(∫ x in a..b, f x) - compositeTrapezoidal f a b N| ≤ C / (N : ℝ) ^ 2 := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨((S.card : ℝ) * L / 4 + M₂ * (b - a) / 12) * (b - a) ^ 2, by positivity, ?_⟩
  intro N hN
  have hpiece := abs_integral_sub_compositeTrapezoidal_le_of_piecewiseC2
    hab hN hL hM₂ hf_cont hLip hC2
  exact hpiece.trans_eq (by ring)

/-- **Nodal perturbation stability** for `intervalIntegral.compositeTrapezoidal`: if `a ≤ b`,
`0 < n`, and `|f (trapezoidalNode a b n k) - g (trapezoidalNode a b n k)| ≤ ε` at every grid
node `0 ≤ k ≤ n`, then
`|compositeTrapezoidal f a b n - compositeTrapezoidal g a b n| ≤ (b - a) * ε`. -/
theorem abs_compositeTrapezoidal_sub_le_of_nodal_bound
    {f g : ℝ → ℝ} {a b ε : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n)
    (hfg : ∀ k ≤ n, |f (trapezoidalNode a b n k) - g (trapezoidalNode a b n k)| ≤ ε) :
    |compositeTrapezoidal f a b n - compositeTrapezoidal g a b n| ≤ (b - a) * ε := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hstep_nn : 0 ≤ trapezoidalStep a b n := trapezoidalStep_nonneg hab n
  rw [← compositeTrapezoidal_sub, compositeTrapezoidal_def]
  have hpanel : ∀ k ∈ Finset.range n,
      |trapezoidalRule (fun x ↦ f x - g x)
        (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))| ≤
        trapezoidalStep a b n * ε := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [trapezoidalRule_def, trapezoidalNode_succ_sub, abs_mul,
      abs_of_nonneg (div_nonneg hstep_nn zero_le_two)]
    have htri : |(f (trapezoidalNode a b n k) - g (trapezoidalNode a b n k)) +
        (f (trapezoidalNode a b n (k + 1)) - g (trapezoidalNode a b n (k + 1)))| ≤ ε + ε :=
      (abs_add_le _ _).trans (add_le_add (hfg k hk_lt.le) (hfg (k + 1) hk_lt))
    calc
      (trapezoidalStep a b n / 2) *
          |(f (trapezoidalNode a b n k) - g (trapezoidalNode a b n k)) +
            (f (trapezoidalNode a b n (k + 1)) - g (trapezoidalNode a b n (k + 1)))|
          ≤ (trapezoidalStep a b n / 2) * (ε + ε) :=
            mul_le_mul_of_nonneg_left htri (div_nonneg hstep_nn zero_le_two)
      _ = trapezoidalStep a b n * ε := by ring
  calc
    |∑ k ∈ Finset.range n,
        trapezoidalRule (fun x ↦ f x - g x)
          (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))|
        ≤ ∑ k ∈ Finset.range n,
            |trapezoidalRule (fun x ↦ f x - g x)
              (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, (trapezoidalStep a b n * ε) := Finset.sum_le_sum hpanel
    _ = (n : ℝ) * (trapezoidalStep a b n * ε) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (b - a) * ε := by
          rw [trapezoidalStep_def]
          field_simp

private lemma integral_abs_sub_half_unit :
    ∫ x in (0 : ℝ)..1, |x - 1 / 2| = 1 / 4 := by
  have hcont : Continuous (fun x : ℝ ↦ |x - 1 / 2|) :=
    (continuous_id.sub continuous_const).abs
  have hint_left : ∫ x in (0 : ℝ)..(1 / 2), |x - 1 / 2| = 1 / 8 := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / 2), |x - 1 / 2| =
        ∫ x in (0 : ℝ)..(1 / 2), ((1 / 2 : ℝ) - x) := by
      refine integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      rw [abs_of_nonpos (by linarith [hx.2]), neg_sub]
    rw [hcongr, integral_const_sub_right 0 (1 / 2)]
    norm_num
  have hint_right : ∫ x in (1 / 2 : ℝ)..1, |x - 1 / 2| = 1 / 8 := by
    have hcongr : ∫ x in (1 / 2 : ℝ)..1, |x - 1 / 2| =
        ∫ x in (1 / 2 : ℝ)..1, (x - (1 / 2 : ℝ)) := by
      refine integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      rw [abs_of_nonneg (by linarith [hx.1])]
    rw [hcongr, integral_sub_const_left (1 / 2) 1]
    norm_num
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (1 / 2))
    (hcont.intervalIntegrable (1 / 2) 1), hint_left, hint_right]
  norm_num

/-- **Model example**: for `f x = |x - 1 / 2|` on `[0, 1]` (`S = {1 / 2}`, `L = 1`, `M₂ = 0`),
the composite trapezoidal error satisfies
`|(∫ x in 0..1, |x - 1 / 2|) - compositeTrapezoidal (fun x ↦ |x - 1 / 2|) 0 1 N| ≤ 1 / (4 * N ^ 2)`
for every `0 < N`. -/
theorem abs_integral_sub_compositeTrapezoidal_kinkedHalf_le {N : ℕ} (hN : 0 < N) :
    |(∫ x in (0 : ℝ)..1, |x - 1 / 2|) -
        compositeTrapezoidal (fun x : ℝ ↦ |x - 1 / 2|) 0 1 N| ≤
      1 / (4 * (N : ℝ) ^ 2) := by
  have hf_cont : ContinuousOn (fun x : ℝ ↦ |x - 1 / 2|) (Icc 0 1) :=
    (continuous_id.sub continuous_const).abs.continuousOn
  have hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      abs (|x - 1 / 2| - |y - 1 / 2|) ≤ 1 * |x - y| := by
    intro x _ y _
    rw [one_mul]
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - 1 / 2) (y - 1 / 2)
  have hC2 : ∀ u v : ℝ, u < v → Icc u v ⊆ Icc (0 : ℝ) 1 → (1 / 2 : ℝ) ∉ Ioo u v →
      ∃ f' f'' : ℝ → ℝ,
        (∀ x ∈ Ioo u v, HasDerivAt (fun t : ℝ ↦ |t - 1 / 2|) (f' x) x) ∧
        (∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x) ∧
        ContinuousOn f'' (Ioo u v) ∧
        (∀ x ∈ Ioo u v, |f'' x| ≤ 0) := by
    intro u v _ _ hnot
    by_cases hv : v ≤ 1 / 2
    · refine ⟨fun _ ↦ -1, fun _ ↦ 0, ?_, ?_, continuousOn_const, fun _ _ ↦ by norm_num⟩
      · intro x hx
        have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) - t) (-1) x :=
          (hasDerivAt_id x).const_sub (1 / 2 : ℝ)
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds (lt_of_lt_of_le hx.2 hv)] with t ht
        rw [abs_of_neg (sub_neg.mpr ht), neg_sub]
      · intro x _
        exact hasDerivAt_const x (-1 : ℝ)
    · have hu : 1 / 2 ≤ u := by
        by_contra hlt
        exact hnot ⟨not_le.mp hlt, not_le.mp hv⟩
      refine ⟨fun _ ↦ 1, fun _ ↦ 0, ?_, ?_, continuousOn_const, fun _ _ ↦ by norm_num⟩
      · intro x hx
        have hlin : HasDerivAt (fun t : ℝ ↦ t - (1 / 2 : ℝ)) 1 x :=
          (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds (lt_of_le_of_lt hu hx.1)] with t ht
        rw [abs_of_pos (sub_pos.mpr ht)]
      · intro x _
        exact hasDerivAt_const x (1 : ℝ)
  have hbound := abs_integral_sub_compositeTrapezoidal_le_of_singleSeamC2
    (by norm_num : (0 : ℝ) ≤ 1) hN (by norm_num : (0 : ℝ) ≤ 1) le_rfl hf_cont hLip hC2
  exact hbound.trans_eq (by ring)

/-- **Sharpness example** for the single-panel Lipschitz error constant `1 / 4`: on `[0, 1]`,
`f x = |x - 1 / 2|` has Lipschitz constant `L = 1` and achieves exact error
`|(∫ x in 0..1, |x - 1 / 2|) - trapezoidalRule (fun x ↦ |x - 1 / 2|) 0 1| = 1 / 4`. -/
theorem abs_integral_sub_trapezoidalRule_kinkedHalf_eq :
    |(∫ x in (0 : ℝ)..1, |x - 1 / 2|) - trapezoidalRule (fun x : ℝ ↦ |x - 1 / 2|) 0 1| =
      1 / 4 := by
  rw [integral_abs_sub_half_unit, trapezoidalRule_def]
  norm_num

/-- **Optimality of the leading constant `1 / 4`**: for `f x = |x - 1 / 2|` on `[0, 1]`, any
constant `C < 1 / 4` already fails the composite bound `≤ C / N ^ 2` at `N = 1`. -/
theorem compositeTrapezoidal_kinkedHalf_counterexample_small_const {C : ℝ} (hC : C < 1 / 4) :
    C / (1 : ℝ) ^ 2 <
      |(∫ x in (0 : ℝ)..1, |x - 1 / 2|) -
        compositeTrapezoidal (fun x : ℝ ↦ |x - 1 / 2|) 0 1 1| := by
  rw [compositeTrapezoidal_one, abs_integral_sub_trapezoidalRule_kinkedHalf_eq]
  norm_num
  linarith

private lemma compositeTrapezoidal_unit_eq (g : ℝ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    compositeTrapezoidal g 0 1 n =
      (1 / (n : ℝ)) *
        ((g 0 + g 1) / 2 + ∑ k ∈ Finset.Ico 1 n, g ((k : ℝ) / (n : ℝ))) := by
  rw [compositeTrapezoidal_eq_step_mul_sum_Ico g 0 1 hn, trapezoidalStep_def, sub_zero]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [trapezoidalNode_def, trapezoidalStep_def, sub_zero, zero_add, mul_one_div]

/-- Exact unit-interval integral of the Heaviside step function `t ↦ if t < 1 / 2 then 0 else 1`:
`∫ t in 0..1, (if t < 1 / 2 then 0 else 1) = 1 / 2`. -/
theorem integral_step_half_unit :
    ∫ t in (0 : ℝ)..1, (if t < (1 / 2 : ℝ) then (0 : ℝ) else 1) = 1 / 2 := by
  let g : ℝ → ℝ := fun t ↦ if t < (1 / 2 : ℝ) then 0 else 1
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (1 / 2 : ℝ) := by
    rw [ae_iff]
    simp
  have hg_left : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc (0 : ℝ) (1 / 2) → g t = 0 := by
    filter_upwards [hne] with t ht_ne ht_mem
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht_mem
    exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne ht_mem.2 ht_ne) h
  have hg_right : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc (1 / 2 : ℝ) 1 → g t = 1 :=
    Filter.Eventually.of_forall fun t ht_mem ↦ by
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht_mem
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht_mem.1.le)
  have hint_left : IntervalIntegrable g volume 0 (1 / 2) :=
    intervalIntegrable_const.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hg_left.mono fun _ ht hmem ↦ (ht hmem).symm))
  have hint_right : IntervalIntegrable g volume (1 / 2) 1 :=
    intervalIntegrable_const.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hg_right.mono fun _ ht hmem ↦ (ht hmem).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
    intervalIntegral.integral_congr_ae hg_left,
    intervalIntegral.integral_congr_ae hg_right,
    intervalIntegral.integral_zero, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- **Negative jump-discontinuity witness on even grids**: for `0 < m` (`n = 2 * m`), the
discontinuous step function `g(t) = if t < 1 / 2 then 0 else 1` evaluates to `1` at the midpoint
node `k = m` (`m / (2 * m) = 1 / 2`), yielding exact composite trapezoidal error
`-(1 / (2 * ((2 * m : ℕ) : ℝ)))` (magnitude `1 / (2 * n)`). -/
theorem integral_sub_compositeTrapezoidal_step_half_even {m : ℕ} (hm : 0 < m) :
    let g : ℝ → ℝ := fun t ↦ if t < (1 / 2 : ℝ) then 0 else 1
    (∫ t in (0 : ℝ)..1, g t) - compositeTrapezoidal g 0 1 (2 * m) =
      -(1 / (2 * ((2 * m : ℕ) : ℝ))) := by
  intro g
  have hn : 2 * m ≠ 0 := by omega
  have hcomp : compositeTrapezoidal g 0 1 (2 * m) =
      (1 / ((2 * m : ℕ) : ℝ)) *
        ((1 / 2 : ℝ) + ∑ k ∈ Finset.Ico 1 (2 * m), g ((k : ℝ) / ((2 * m : ℕ) : ℝ))) := by
    rw [compositeTrapezoidal_unit_eq g hn]
    have hg0 : g 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h
    have hg1 : g 1 = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
    rw [hg0, hg1, zero_add]
  have hsum_split : ∑ k ∈ Finset.Ico 1 (2 * m), g ((k : ℝ) / ((2 * m : ℕ) : ℝ)) =
      (∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / ((2 * m : ℕ) : ℝ))) +
        ∑ k ∈ Finset.Ico m (2 * m), g ((k : ℝ) / ((2 * m : ℕ) : ℝ)) :=
    (Finset.sum_Ico_consecutive (fun k ↦ g ((k : ℝ) / ((2 * m : ℕ) : ℝ)))
      hm (by omega)).symm
  have hsum_left : ∑ k ∈ Finset.Ico 1 m, g ((k : ℝ) / ((2 * m : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < m := (Finset.mem_Ico.mp hk).2
    refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    push_cast
    linarith [show (k : ℝ) < (m : ℝ) by exact_mod_cast hk_lt]
  have hsum_right : ∑ k ∈ Finset.Ico m (2 * m), g ((k : ℝ) / ((2 * m : ℕ) : ℝ)) = (m : ℝ) := by
    have h1 : ∑ k ∈ Finset.Ico m (2 * m), g ((k : ℝ) / ((2 * m : ℕ) : ℝ)) =
        ∑ _k ∈ Finset.Ico m (2 * m), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ge : m ≤ k := (Finset.mem_Ico.mp hk).1
      refine ite_eq_right_iff.mpr fun h ↦ absurd h ?_
      rw [not_lt, div_le_div_iff₀ two_pos (by positivity)]
      push_cast
      linarith [show (m : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_ge]
    rw [h1, Finset.sum_const, Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul, mul_one]
  rw [integral_step_half_unit, hcomp, hsum_split, hsum_left, hsum_right, zero_add]
  push_cast
  field_simp
  ring

/-- **Odd-grid symmetry cancellation for `if t < 1 / 2 then 0 else 1`**: on `[0, 1]` with
`n = 2 * m + 1`, no grid node hits the discontinuity at `1 / 2`, and the `m` zeros and `m` ones
among interior nodes cancel symmetrically, giving zero composite trapezoidal error. -/
theorem integral_sub_compositeTrapezoidal_step_half_odd (m : ℕ) :
    let g : ℝ → ℝ := fun t ↦ if t < (1 / 2 : ℝ) then 0 else 1
    (∫ t in (0 : ℝ)..1, g t) - compositeTrapezoidal g 0 1 (2 * m + 1) = 0 := by
  intro g
  have hn : 2 * m + 1 ≠ 0 := Nat.succ_ne_zero (2 * m)
  have hcomp : compositeTrapezoidal g 0 1 (2 * m + 1) =
      (1 / ((2 * m + 1 : ℕ) : ℝ)) *
        ((1 / 2 : ℝ) + ∑ k ∈ Finset.Ico 1 (2 * m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) := by
    rw [compositeTrapezoidal_unit_eq g hn]
    have hg0 : g 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h
    have hg1 : g 1 = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
    rw [hg0, hg1, zero_add]
  have hsum_split : ∑ k ∈ Finset.Ico 1 (2 * m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
      (∑ k ∈ Finset.Ico 1 (m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) +
        ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) :=
    (Finset.sum_Ico_consecutive (fun k ↦ g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)))
      (Nat.succ_le_succ (Nat.zero_le m)) (by omega)).symm
  have hsum_left : ∑ k ∈ Finset.Ico 1 (m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
    refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
    rw [div_lt_div_iff₀ (by positivity) two_pos, mul_comm (k : ℝ) 2, one_mul]
    exact_mod_cast (by omega : 2 * k < 2 * m + 1)
  have hsum_right :
      ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) = (m : ℝ) := by
    have h1 : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), g ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
        ∑ _k ∈ Finset.Ico (m + 1) (2 * m + 1), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ge : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      refine ite_eq_right_iff.mpr fun h ↦ absurd h ?_
      rw [not_lt, div_le_div_iff₀ two_pos (by positivity), one_mul, mul_comm (k : ℝ) 2]
      exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * k)
    rw [h1, Finset.sum_const, Nat.card_Ico, show 2 * m + 1 - (m + 1) = m by omega, nsmul_eq_mul,
      mul_one]
  rw [integral_step_half_unit, hcomp, hsum_split, hsum_left, hsum_right, zero_add]
  push_cast
  have hne : (2 * (m : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  field_simp
  ring

/-- **Failure of $O(n^{-2})$ convergence for `if t < 1 / 2 then 0 else 1`**: no constant `C` can
bound the composite trapezoidal error by `C / n ^ 2` for all `0 < n`. -/
theorem not_inv_sq_bound_compositeTrapezoidal_step_half :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      |(∫ t in (0 : ℝ)..1, (if t < (1 / 2 : ℝ) then (0 : ℝ) else 1)) -
          compositeTrapezoidal (fun t ↦ if t < (1 / 2 : ℝ) then (0 : ℝ) else 1) 0 1 n| ≤
        C / (n : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hm_pos : 0 < max m 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)
  have h2m_pos : 0 < 2 * max m 1 := Nat.mul_pos two_pos hm_pos
  have herr := integral_sub_compositeTrapezoidal_step_half_even hm_pos
  have hbound := hC (2 * max m 1) h2m_pos
  rw [herr, abs_neg, abs_of_nonneg (by positivity)] at hbound
  have h2m_cast : (0 : ℝ) < ((2 * max m 1 : ℕ) : ℝ) := Nat.cast_pos.mpr h2m_pos
  have hmul : 1 / (2 * ((2 * max m 1 : ℕ) : ℝ)) * ((2 * max m 1 : ℕ) : ℝ) ^ 2 ≤ C :=
    (le_div_iff₀ (sq_pos_of_pos h2m_cast)).mp hbound
  have hsimp : 1 / (2 * ((2 * max m 1 : ℕ) : ℝ)) * ((2 * max m 1 : ℕ) : ℝ) ^ 2 =
      ((max m 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [hsimp] at hmul
  have hm_le : (m : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left m 1
  linarith

/-- **Negative jump-discontinuity witness on all grids (including odd grids)**: the step function
`h(t) = if t ≤ 0 then 0 else 1` on `[0, 1]` has integral `1` and composite trapezoidal error
`1 / (2 * (n : ℝ))` for every `0 < n` (both odd and even), violating $O(n^{-2})$. -/
theorem integral_sub_compositeTrapezoidal_step_zero_unit {n : ℕ} (hn : 0 < n) :
    let h : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 1
    (∫ t in (0 : ℝ)..1, h t) - compositeTrapezoidal h 0 1 n = 1 / (2 * (n : ℝ)) := by
  intro h
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  have hh_ae : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc (0 : ℝ) 1 → h t = 1 := by
    filter_upwards [hne] with t _ ht_mem
    rw [uIoc_of_le zero_le_one] at ht_mem
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht_mem.1)
  have hint : ∫ t in (0 : ℝ)..1, h t = 1 := by
    rw [intervalIntegral.integral_congr_ae hh_ae, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hcomp : compositeTrapezoidal h 0 1 n =
      (1 / (n : ℝ)) * ((1 / 2 : ℝ) + ∑ _k ∈ Finset.Ico 1 n, (1 : ℝ)) := by
    rw [compositeTrapezoidal_unit_eq h hn.ne']
    have hh0 : h 0 = 0 := ite_eq_left_iff.mpr fun hle ↦ absurd le_rfl hle
    have hh1 : h 1 = 1 := ite_eq_right_iff.mpr fun hle ↦ absurd hle (by norm_num)
    rw [hh0, hh1, zero_add]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := (Finset.mem_Ico.mp hk).1
    have hdiv_pos : 0 < (k : ℝ) / (n : ℝ) := by positivity
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hdiv_pos)
  rw [hint, hcomp, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hn, Nat.cast_one]
  field_simp
  ring

end Quadrature
