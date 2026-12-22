/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.QDifference.HeunODE
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerPolynomial
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import PaperLib.Analysis.Calculus.AbsolutelyMonotone.Analytic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Open-Disc Calculus, Taylor Extraction, and Analytic ODE Bridge for Power Series

This module develops the differential and complex-analytic calculus of formal power series
convergent on an open disc (`PowerSeries.OnOpenDisc`), bridging algebraic identities in
`ℂ⟦X⟧` and `ℝ⟦X⟧` with holomorphic functions on `Metric.ball 0 R₀` and real-analytic functions
on `Set.Ioo (-R₀) R₀`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* Open-disc evaluation algebra: `PowerSeries.OnOpenDisc.evalAt_sub`,
  `PowerSeries.OnOpenDisc.evalAt_pow`, `PowerSeries.evalSeries_one`, `PowerSeries.evalSeries_C`,
  `PowerSeries.evalSeries_X`, `PowerSeries.evalSeries_neg`,
  `PowerSeries.OnOpenDisc.evalSeries_add`, `PowerSeries.OnOpenDisc.evalSeries_sub`,
  `PowerSeries.OnOpenDisc.evalSeries_smul`, `PowerSeries.OnOpenDisc.evalSeries_mul`,
  `PowerSeries.OnOpenDisc.evalSeries_pow`, `PowerSeries.OnOpenDisc.evalSeries_sum`.
* Complex open-disc analyticity and term-by-term differentiation:
  `PowerSeries.OnOpenDisc.hasFPowerSeriesOnBall_evalSeries`,
  `PowerSeries.OnOpenDisc.analyticOnNhd_evalSeries`,
  `PowerSeries.OnOpenDisc.continuousOn_evalSeries`,
  `PowerSeries.OnOpenDisc.hasDerivAt_evalSeries`, `PowerSeries.OnOpenDisc.deriv_evalSeries`,
  `PowerSeries.OnOpenDisc.iteratedDeriv_evalSeries`,
  `PowerSeries.OnOpenDisc.iteratedDeriv_evalSeries_zero`.
* Uniqueness and Taylor series extraction (over `TauCeti.taylorSeries`):
  `PowerSeries.OnOpenDisc.eq_zero_of_evalSeries_eventuallyEq_zero`,
  `PowerSeries.OnOpenDisc.eq_zero_of_evalSeries_eq_zero`,
  `PowerSeries.OnOpenDisc.eq_of_evalSeries_eqOn_ball`,
  `PowerSeries.OnOpenDisc.eq_zero_of_evalSeries_frequently_eq_zero`,
  `PowerSeries.OnOpenDisc.eq_zero_of_evalAt_eventuallyEq_zero`,
  `PowerSeries.OnOpenDisc.eq_zero_of_evalAt_eq_zero`,
  `PowerSeries.OnOpenDisc.eq_of_evalAt_eqOn_Ioo`,
  `PowerSeries.taylorSeries_zero_onOpenDisc_of_analyticOnNhd`,
  `PowerSeries.onOpenDisc_taylorSeries_zero_of_analyticOnNhd`,
  `PowerSeries.evalSeries_taylorSeries_zero_of_analyticOnNhd`,
  `PowerSeries.OnOpenDisc.taylorSeries_evalSeries_zero`.
* Inverse hyperbolic tangent and real-to-complex restriction:
  `PowerSeries.onOpenDisc_one_artanh`, `PowerSeries.evalAt_artanh_eq_real_artanh`,
  `PowerSeries.OnOpenDisc.map_ofRealHom`, `PowerSeries.evalSeries_map_ofReal`,
  `PowerSeries.evalSeries_artanh_ofReal`.
* Second-order formal-to-analytic ODE bridge and `artanh` examples:
  `PowerSeries.OnOpenDisc.isSecondOrderLinearODESolOn_evalSeries`,
  `PowerSeries.OnOpenDisc.isSecondOrderLinearODESolOn_evalSeries_iff`,
  `PowerSeries.OnOpenDisc.isSecondOrderLinearODESolOn_evalAt`,
  `PowerSeries.OnOpenDisc.isSecondOrderLinearODESolOn_evalAt_iff`,
  `PowerSeries.isSecondOrderLinearODESolOn_taylorSeries_zero_iff`,
  `PowerSeries.secondOrderODE_artanh`,
  `PowerSeries.isSecondOrderLinearODESolOn_evalAt_artanh`,
  `PowerSeries.isSecondOrderLinearODESolOn_real_artanh`,
  `PowerSeries.isSecondOrderLinearODESolOn_evalSeries_artanh`.

## References

* R. Remmert, *Theory of Complex Functions*, Graduate Texts in Mathematics **122**,
  Springer-Verlag, New York, 1991, `doi:10.1007/978-1-4612-0939-3`.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  Cambridge, 2009, `doi:10.1017/cbo9780511801655`.
* W. Balser, *Formal Power Series and Linear Systems of Meromorphic Ordinary Differential
  Equations*, Universitext, Springer-Verlag, New York, 2000, `doi:10.1007/b97608`.
* Emir Baysazan, Tolga Birkandan, Ismail Eyuphan Unver, *Analysis of scalar fields with series
  convolution*, arXiv:2405.16986 (2024) (source licensed under CC BY 4.0).

## Tags

formal power series, open disc, Taylor series, identity theorem, linear ODE
-/

public section

namespace PowerSeries

open Filter Set
open scoped ENNReal NNReal Polynomial PowerSeries Topology

section EvalAtAlgebra

variable {R A : Type*} [NormedCommRing R] [NormedRing A] [Algebra R A] [IsBoundedSMul R A]
  [CompleteSpace A] {R₀ : ℝ} {f g : R⟦X⟧} {b : A}

/-- Evaluation at a point of norm less than `R₀` preserves subtraction on series on the open disc
of radius `R₀`. -/
theorem OnOpenDisc.evalAt_sub (hf : f.OnOpenDisc R₀) (hg : g.OnOpenDisc R₀) (hb : ‖b‖ < R₀) :
    (f - g).evalAt b = f.evalAt b - g.evalAt b := by
  rw [sub_eq_add_neg, hf.evalAt_add hg.neg hb, evalAt_neg, sub_eq_add_neg]

/-- Evaluation at a point of norm less than `R₀` preserves natural-number powers on series on the
open disc of radius `R₀`. -/
theorem OnOpenDisc.evalAt_pow (hf : f.OnOpenDisc R₀) (n : ℕ) (hb : ‖b‖ < R₀) :
    (f ^ n).evalAt b = f.evalAt b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, (hf.pow n).evalAt_mul hf hb, ih, pow_succ]

end EvalAtAlgebra

section EvalSeriesAlgebra

variable {R₀ : ℝ} {f g : ℂ⟦X⟧}

/-- Evaluation of the unit series `1` equals `1`. -/
@[simp]
theorem evalSeries_one (z : ℂ) : (1 : ℂ⟦X⟧).evalSeries z = 1 := by
  rw [evalSeries_eq_evalAt, evalAt_one]

/-- Evaluation of a constant series `C a` equals `a`. -/
@[simp]
theorem evalSeries_C (a z : ℂ) : (C a).evalSeries z = a := by
  rw [evalSeries_eq_evalAt, evalAt_C, Algebra.algebraMap_self, RingHom.id_apply]

/-- Evaluation of the indeterminate `X` equals `z`. -/
@[simp]
theorem evalSeries_X (z : ℂ) : (X : ℂ⟦X⟧).evalSeries z = z := by
  rw [evalSeries_eq_evalAt, evalAt_X]

/-- Complex power series evaluation commutes with negation. -/
@[simp]
theorem evalSeries_neg (f : ℂ⟦X⟧) (z : ℂ) : (-f).evalSeries z = -f.evalSeries z := by
  rw [evalSeries_eq_evalAt, evalAt_neg, evalSeries_eq_evalAt]

/-- Complex power series evaluation preserves addition on the open disc `‖z‖ < R₀`. -/
theorem OnOpenDisc.evalSeries_add (hf : f.OnOpenDisc R₀) (hg : g.OnOpenDisc R₀) {z : ℂ}
    (hz : ‖z‖ < R₀) : (f + g).evalSeries z = f.evalSeries z + g.evalSeries z := by
  simpa only [evalSeries_eq_evalAt] using hf.evalAt_add hg hz

/-- Complex power series evaluation preserves subtraction on the open disc `‖z‖ < R₀`. -/
theorem OnOpenDisc.evalSeries_sub (hf : f.OnOpenDisc R₀) (hg : g.OnOpenDisc R₀) {z : ℂ}
    (hz : ‖z‖ < R₀) : (f - g).evalSeries z = f.evalSeries z - g.evalSeries z := by
  simpa only [evalSeries_eq_evalAt] using hf.evalAt_sub hg hz

/-- Complex power series evaluation commutes with scalar multiplication on the open disc
`‖z‖ < R₀`. -/
theorem OnOpenDisc.evalSeries_smul (hf : f.OnOpenDisc R₀) (c : ℂ) {z : ℂ} (hz : ‖z‖ < R₀) :
    (c • f).evalSeries z = c * f.evalSeries z := by
  simpa only [evalSeries_eq_evalAt, smul_eq_mul] using hf.evalAt_smul c hz

/-- Complex power series evaluation preserves multiplication on the open disc `‖z‖ < R₀`. -/
theorem OnOpenDisc.evalSeries_mul (hf : f.OnOpenDisc R₀) (hg : g.OnOpenDisc R₀) {z : ℂ}
    (hz : ‖z‖ < R₀) : (f * g).evalSeries z = f.evalSeries z * g.evalSeries z := by
  simpa only [evalSeries_eq_evalAt] using hf.evalAt_mul hg hz

/-- Complex power series evaluation preserves natural-number powers on the open disc
`‖z‖ < R₀`. -/
theorem OnOpenDisc.evalSeries_pow (hf : f.OnOpenDisc R₀) (n : ℕ) {z : ℂ} (hz : ‖z‖ < R₀) :
    (f ^ n).evalSeries z = f.evalSeries z ^ n := by
  simpa only [evalSeries_eq_evalAt] using hf.evalAt_pow n hz

/-- Complex power series evaluation commutes with finite sums on the open disc `‖z‖ < R₀`. -/
theorem OnOpenDisc.evalSeries_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ⟦X⟧}
    (hf : ∀ i ∈ s, (f i).OnOpenDisc R₀) {z : ℂ} (hz : ‖z‖ < R₀) :
    (∑ i ∈ s, f i).evalSeries z = ∑ i ∈ s, (f i).evalSeries z := by
  simpa only [evalSeries_eq_evalAt] using OnOpenDisc.evalAt_sum s hf hz

end EvalSeriesAlgebra

section ComplexCalculus

/-- A complex power series on the open disc of radius `R₀ > 0` has its formal multilinear series
`ofScalars ℂ (coeff · f)` as its power series expansion on `Metric.eball 0 (ENNReal.ofReal R₀)`. -/
theorem OnOpenDisc.hasFPowerSeriesOnBall_evalSeries {f : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hR₀ : 0 < R₀) :
    HasFPowerSeriesOnBall f.evalSeries
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f) 0 (ENNReal.ofReal R₀) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f
  have hp_rad : ENNReal.ofReal R₀ ≤ p.radius := by
    rw [← radius_eq_radius_ofScalars ℂ f]
    exact PaperLib.PowerSeries.ofReal_le_radius_iff_onOpenDisc.mpr hf
  have hr_pos : 0 < ENNReal.ofReal R₀ := ENNReal.ofReal_pos.mpr hR₀
  have hp_pos : 0 < p.radius := hr_pos.trans_le hp_rad
  have hsum : f.evalSeries = p.sum := funext (evalSeries_eq_ofScalarsSum f)
  exact hsum ▸ (p.hasFPowerSeriesOnBall hp_pos).mono hr_pos hp_rad

/-- If `f : ℂ⟦X⟧` lies on the open disc of radius `R₀`, then `f.evalSeries` is complex analytic on
`Metric.ball 0 R₀`. -/
theorem OnOpenDisc.analyticOnNhd_evalSeries {f : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) :
    AnalyticOnNhd ℂ f.evalSeries (Metric.ball 0 R₀) := by
  rcases le_or_gt R₀ 0 with hR₀ | hR₀
  · rw [Metric.ball_eq_empty.mpr hR₀]
    exact analyticOnNhd_empty
  · have hball := (hf.hasFPowerSeriesOnBall_evalSeries hR₀).analyticOnNhd
    rwa [Metric.eball_ofReal] at hball

/-- If `f : ℂ⟦X⟧` lies on the open disc of radius `R₀`, then `f.evalSeries` is continuous on
`Metric.ball 0 R₀`. -/
theorem OnOpenDisc.continuousOn_evalSeries {f : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) :
    ContinuousOn f.evalSeries (Metric.ball 0 R₀) :=
  hf.analyticOnNhd_evalSeries.continuousOn

/-- Term-by-term complex differentiation on the open disc: if `f : ℂ⟦X⟧` lies on the open disc of
radius `R₀` and `‖z‖ < R₀`, then `f.evalSeries` has complex derivative `(d⁄dX f).evalSeries z` at
`z`. -/
theorem OnOpenDisc.hasDerivAt_evalSeries {f : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) {z : ℂ}
    (hz : ‖z‖ < R₀) : HasDerivAt f.evalSeries ((d⁄dX f).evalSeries z) z := by
  -- Step 1: Uniform Weierstrass M-test bound for the termwise derivatives on `Metric.ball 0 r`
  obtain ⟨r, hzr, hrR₀⟩ := exists_between hz
  have hr : 0 < r := (norm_nonneg z).trans_lt hzr
  have hR₀ : 0 < R₀ := hr.trans hrR₀
  let g : ℕ → ℂ → ℂ := fun n w ↦ coeff n f * w ^ n
  let g' : ℕ → ℂ → ℂ := fun n w ↦ coeff n f * ((n : ℂ) * w ^ (n - 1))
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ‖coeff (n - 1) (d⁄dX f)‖ * r ^ (n - 1)
  have hg'_succ (m : ℕ) (w : ℂ) : g' (m + 1) w = coeff m (d⁄dX f) * w ^ m := by
    simp only [g', Nat.add_sub_cancel, coeff_derivative]
    push_cast
    ring
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hsum := hf.derivative.summable_norm_coeff_mul_pow (t := r)
      (by rw [abs_of_pos hr]; exact hrR₀)
    exact hsum.congr fun m ↦ by simp [u]
  have hg_deriv : ∀ n w, w ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g n) (g' n w) w :=
    fun n w _ ↦ (hasDerivAt_pow n w).const_mul (coeff n f)
  have hg'_bound : ∀ n w, w ∈ Metric.ball (0 : ℂ) r → ‖g' n w‖ ≤ u n := by
    intro n w hw
    rcases n with _ | m
    · simp [g', u]
    · have hw_norm : ‖w‖ ≤ r := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact hw.le
      rw [hg'_succ m w]
      simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_norm m)
        (norm_nonneg _)
  -- Step 2: Differentiate the tsum and identify its value with `(d⁄dX f).evalSeries z`
  have hg0 : Summable fun n ↦ g n 0 :=
    hf.summable_coeff_mul_pow (t := (0 : ℂ)) (by simpa using hR₀)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg_deriv hg'_bound (Metric.mem_ball_self hr) hg0
    (by simpa [Metric.mem_ball, dist_zero_right] using hzr)
  have hfeq : (f.evalSeries : ℂ → ℂ) = fun w ↦ ∑' n, g n w := by
    ext w
    simp [evalSeries_def, g]
  have hsum_d : HasSum (fun m ↦ coeff m (d⁄dX f) * z ^ m) ((d⁄dX f).evalSeries z) := by
    have h0 := hf.derivative.hasSum_evalAt (b := z) hz
    simpa only [evalSeries_eq_evalAt, smul_eq_mul] using h0
  have hsum_g' : HasSum (fun n ↦ g' n z) ((d⁄dX f).evalSeries z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, g', Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    exact hsum_d.congr_fun fun m ↦ hg'_succ m z
  rw [hfeq, ← hsum_g'.tsum_eq]
  exact htsum

/-- If `f : ℂ⟦X⟧` lies on the open disc of radius `R₀` and `‖z‖ < R₀`, then
`deriv f.evalSeries z = (d⁄dX f).evalSeries z`. -/
theorem OnOpenDisc.deriv_evalSeries {f : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) {z : ℂ}
    (hz : ‖z‖ < R₀) : _root_.deriv f.evalSeries z = (d⁄dX f).evalSeries z :=
  (hf.hasDerivAt_evalSeries hz).deriv

private lemma onOpenDisc_iterate_derivative_complex {f : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (n : ℕ) : ((d⁄dX)^[n] f).OnOpenDisc R₀ := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih hf.derivative

private lemma factorial_mul_coeff_iterate_derivative_complex (f : ℂ⟦X⟧) (n k : ℕ) :
    (k.factorial : ℂ) * coeff k ((d⁄dX)^[n] f) = ((k + n).factorial : ℂ) * coeff (k + n) f := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_derivative]
    have hstep : (k.factorial : ℂ) * (coeff (k + 1) ((d⁄dX)^[n] f) * ((k : ℂ) + 1)) =
        ((k + 1).factorial : ℂ) * coeff (k + 1) ((d⁄dX)^[n] f) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hstep, ih (k + 1), show k + 1 + n = k + (n + 1) by omega]

/-- For `f : ℂ⟦X⟧` on the open disc of radius `R₀`, the `n`-th iterated complex derivative of
`f.evalSeries` at any `z` with `‖z‖ < R₀` equals `((d⁄dX)^[n] f).evalSeries z`. -/
theorem OnOpenDisc.iteratedDeriv_evalSeries {f : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ < R₀) :
    _root_.iteratedDeriv n f.evalSeries z = ((d⁄dX)^[n] f).evalSeries z := by
  induction n generalizing z with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    have hnhds : Metric.ball (0 : ℂ) R₀ ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hev : _root_.iteratedDeriv n f.evalSeries =ᶠ[𝓝 z] ((d⁄dX)^[n] f).evalSeries := by
      filter_upwards [hnhds] with w hw
      exact ih (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    rw [iteratedDeriv_succ, hev.deriv_eq,
      (onOpenDisc_iterate_derivative_complex hf n).deriv_evalSeries hz,
      ← Function.iterate_succ_apply' (d⁄dX) n f]

/-- At the origin (`0 < R₀`), the `n`-th iterated complex derivative of `f.evalSeries` equals
`n! * coeff n f`. -/
theorem OnOpenDisc.iteratedDeriv_evalSeries_zero {f : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hR₀ : 0 < R₀) (n : ℕ) :
    _root_.iteratedDeriv n f.evalSeries 0 = (n.factorial : ℂ) * coeff n f := by
  rw [hf.iteratedDeriv_evalSeries n (by simpa using hR₀), evalSeries_at_zero,
    ← coeff_zero_eq_constantCoeff]
  have h0 := factorial_mul_coeff_iterate_derivative_complex f n 0
  simpa using h0

end ComplexCalculus

section UniquenessAndTaylor

/-- Uniqueness from local vanishing: if `f : ℂ⟦X⟧` lies on an open disc of positive radius `R₀`
and `f.evalSeries` vanishes on a neighborhood of `0`, then `f = 0`. -/
theorem OnOpenDisc.eq_zero_of_evalSeries_eventuallyEq_zero {f : ℂ⟦X⟧} {R₀ : ℝ}
    (hf : f.OnOpenDisc R₀) (hR₀ : 0 < R₀) (h : f.evalSeries =ᶠ[𝓝 0] 0) : f = 0 := by
  have hp : (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f) = 0 :=
    (hf.hasFPowerSeriesOnBall_evalSeries hR₀).hasFPowerSeriesAt.eq_zero_of_eventually h
  have hc : (fun n ↦ coeff n f) = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp
  ext n
  simpa using congrFun hc n

/-- Uniqueness on an open disc: if `f : ℂ⟦X⟧` lies on an open disc of positive radius `R₀` and
`f.evalSeries z = 0` for all `z ∈ Metric.ball 0 R₀`, then `f = 0`. -/
theorem OnOpenDisc.eq_zero_of_evalSeries_eq_zero {f : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hR₀ : 0 < R₀) (h : ∀ z ∈ Metric.ball 0 R₀, f.evalSeries z = 0) : f = 0 := by
  refine hf.eq_zero_of_evalSeries_eventuallyEq_zero hR₀ ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀)] with z hz
  exact h z hz

/-- Uniqueness for two complex series agreeing on `Metric.ball 0 R₀` (`0 < R₀`): if `f, g` lie
on the open disc of radius `R₀` and `f.evalSeries z = g.evalSeries z` on `Metric.ball 0 R₀`,
then `f = g`. -/
theorem OnOpenDisc.eq_of_evalSeries_eqOn_ball {f g : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hg : g.OnOpenDisc R₀) (hR₀ : 0 < R₀)
    (h : ∀ z ∈ Metric.ball 0 R₀, f.evalSeries z = g.evalSeries z) : f = g := by
  rw [← sub_eq_zero]
  refine (hf.sub hg).eq_zero_of_evalSeries_eq_zero hR₀ fun z hz ↦ ?_
  have hz_norm : ‖z‖ < R₀ := by simpa [Metric.mem_ball] using hz
  rw [hf.evalSeries_sub hg hz_norm, h z hz, sub_self]

/-- Uniqueness via isolated zeros: if `f : ℂ⟦X⟧` lies on the open disc of radius `R₀` and
`f.evalSeries` vanishes on a sequence of points distinct from `z₀` accumulating at
`z₀ ∈ Metric.ball 0 R₀`, then `f = 0`. -/
theorem OnOpenDisc.eq_zero_of_evalSeries_frequently_eq_zero {f : ℂ⟦X⟧} {R₀ : ℝ}
    (hf : f.OnOpenDisc R₀) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball 0 R₀)
    (h : ∃ᶠ z in 𝓝[≠] z₀, f.evalSeries z = 0) : f = 0 := by
  have hR₀ : 0 < R₀ := by
    rw [Metric.mem_ball, dist_zero_right] at hz₀
    exact (norm_nonneg z₀).trans_lt hz₀
  have hEq : Set.EqOn f.evalSeries 0 (Metric.ball 0 R₀) :=
    hf.analyticOnNhd_evalSeries.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) R₀).isPreconnected hz₀ h
  exact hf.eq_zero_of_evalSeries_eq_zero hR₀ fun z hz ↦ hEq hz

/-- Uniqueness over `ℝ` from local vanishing: if `f : ℝ⟦X⟧` lies on an open disc of positive
radius `R₀` and `f.evalAt` vanishes on a neighborhood of `0`, then `f = 0`. -/
theorem OnOpenDisc.eq_zero_of_evalAt_eventuallyEq_zero {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hR₀ : 0 < R₀) (h : f.evalAt =ᶠ[𝓝 (0 : ℝ)] 0) : f = 0 := by
  ext n
  have hderiv : _root_.iteratedDeriv n f.evalAt (0 : ℝ) = 0 := by
    rw [h.iteratedDeriv_eq n]
    simp
  rw [PaperLib.PowerSeries.OnOpenDisc.iteratedDeriv_evalAt_zero hf hR₀ n, mul_eq_zero] at hderiv
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simpa using hderiv.resolve_left hfac

/-- Uniqueness over `ℝ` on `Set.Ioo (-R₀) R₀`: if `f : ℝ⟦X⟧` lies on an open disc of positive
radius `R₀` and `f.evalAt x = 0` for all `x ∈ Set.Ioo (-R₀) R₀`, then `f = 0`. -/
theorem OnOpenDisc.eq_zero_of_evalAt_eq_zero {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hR₀ : 0 < R₀) (h : ∀ x ∈ Set.Ioo (-R₀) R₀, f.evalAt x = 0) : f = 0 := by
  refine hf.eq_zero_of_evalAt_eventuallyEq_zero hR₀ ?_
  have h0 : (0 : ℝ) ∈ Set.Ioo (-R₀) R₀ := ⟨neg_lt_zero.mpr hR₀, hR₀⟩
  filter_upwards [isOpen_Ioo.mem_nhds h0] with x hx
  exact h x hx

/-- Uniqueness over `ℝ` for two series agreeing on `Set.Ioo (-R₀) R₀`: if `f, g : ℝ⟦X⟧` both
lie on the open disc of radius `R₀ > 0` and `f.evalAt x = g.evalAt x` on `Set.Ioo (-R₀) R₀`,
then `f = g`. -/
theorem OnOpenDisc.eq_of_evalAt_eqOn_Ioo {f g : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hg : g.OnOpenDisc R₀) (hR₀ : 0 < R₀)
    (h : ∀ x ∈ Set.Ioo (-R₀) R₀, f.evalAt x = g.evalAt x) : f = g := by
  rw [← sub_eq_zero]
  refine (hf.sub hg).eq_zero_of_evalAt_eq_zero hR₀ fun x hx ↦ ?_
  have hx_norm : ‖x‖ < R₀ := by
    rw [Real.norm_eq_abs, abs_lt]
    exact hx
  rw [hf.evalAt_sub hg hx_norm, h x hx, sub_self]

private lemma closedBall_subset_ball_of_lt {r R₀ : ℝ} (hrR₀ : r < R₀) :
    Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) R₀ := fun z hz ↦ by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [Metric.mem_ball, dist_zero_right]
  exact hz.trans_lt hrR₀

private lemma cauchyPowerSeries_eq_ofScalars_taylorSeries {ψ : ℂ → ℂ} {R₀ : ℝ} {r : ℝ≥0}
    (hr : 0 < r) (hrR₀ : (r : ℝ) < R₀) (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R₀)) :
    cauchyPowerSeries ψ 0 r =
      FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n (TauCeti.taylorSeries ψ 0) := by
  have hdiff : DifferentiableOn ℂ ψ (Metric.closedBall 0 (r : ℝ)) :=
    (hψ.mono (closedBall_subset_ball_of_lt hrR₀)).differentiableOn
  have hcps : HasFPowerSeriesOnBall ψ (cauchyPowerSeries ψ 0 r) 0 r :=
    hdiff.hasFPowerSeriesOnBall hr
  have hR₀ : 0 < R₀ := (NNReal.coe_pos.mpr hr).trans hrR₀
  have hψ0 : AnalyticAt ℂ ψ 0 := hψ 0 (Metric.mem_ball_self hR₀)
  have hseries_eq :
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
          _root_.iteratedDeriv n ψ 0 / (n.factorial : ℂ)) =
        FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n (TauCeti.taylorSeries ψ 0) := by
    congr 1
    funext n
    exact (hψ0.coeff_taylorSeries_eq_iteratedDeriv_div n).symm
  rw [← hseries_eq]
  exact hcps.hasFPowerSeriesAt.eq_formalMultilinearSeries hψ0.hasFPowerSeriesAt

/-- **Taylor series extraction on an open disc**: if `ψ : ℂ → ℂ` is complex analytic on
`Metric.ball 0 R₀` (`0 < R₀`), then `TauCeti.taylorSeries ψ 0` lies on the open disc of radius `R₀`
and `(TauCeti.taylorSeries ψ 0).evalSeries z = ψ z` for every `z ∈ Metric.ball 0 R₀`. -/
theorem taylorSeries_zero_onOpenDisc_of_analyticOnNhd {ψ : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R₀)) :
    (TauCeti.taylorSeries ψ 0).OnOpenDisc R₀ ∧
      ∀ z ∈ Metric.ball 0 R₀, (TauCeti.taylorSeries ψ 0).evalSeries z = ψ z := by
  -- Step 1: Lower-bound the convergence radius via Cauchy power series for every `r < R₀`
  have hrad : ENNReal.ofReal R₀ ≤ (TauCeti.taylorSeries ψ 0).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · exact bot_le
    · have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr0
      have hr_lt : (r : ℝ) < R₀ := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR₀] at hr
        exact hr
      have hcps_eq := cauchyPowerSeries_eq_ofScalars_taylorSeries hr_pos hr_lt hψ
      have hle := le_radius_cauchyPowerSeries ψ 0 r
      rw [hcps_eq, ← radius_eq_radius_ofScalars ℂ (TauCeti.taylorSeries ψ 0)] at hle
      exact hle
  -- Step 2: Evaluate the Cauchy power series expansion at each `z ∈ Metric.ball 0 R₀`
  refine ⟨PaperLib.PowerSeries.ofReal_le_radius_iff_onOpenDisc.mp hrad, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  obtain ⟨r_real, hzr, hrR₀⟩ := exists_between hz
  have hr_pos_real : 0 < r_real := (norm_nonneg z).trans_lt hzr
  let r : ℝ≥0 := ⟨r_real, hr_pos_real.le⟩
  have hr_pos : 0 < r := NNReal.coe_pos.mp hr_pos_real
  have hcps : HasFPowerSeriesOnBall ψ (cauchyPowerSeries ψ 0 r) 0 r :=
    ((hψ.mono (closedBall_subset_ball_of_lt hrR₀)).differentiableOn).hasFPowerSeriesOnBall hr_pos
  have hz_eball : z ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm]
    exact hzr
  have hsum := hcps.hasSum hz_eball
  have hcps_eq := cauchyPowerSeries_eq_ofScalars_taylorSeries hr_pos hrR₀ hψ
  rw [zero_add, hcps_eq] at hsum
  have hsum' : HasSum (fun n ↦ coeff n (TauCeti.taylorSeries ψ 0) * z ^ n) (ψ z) := by
    refine hsum.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [evalSeries_def, hsum'.tsum_eq]

/-- If `ψ : ℂ → ℂ` is complex analytic on `Metric.ball 0 R₀` (`0 < R₀`), then
`TauCeti.taylorSeries ψ 0` lies on the open disc of radius `R₀`. -/
theorem onOpenDisc_taylorSeries_zero_of_analyticOnNhd {ψ : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R₀)) : (TauCeti.taylorSeries ψ 0).OnOpenDisc R₀ :=
  (taylorSeries_zero_onOpenDisc_of_analyticOnNhd hR₀ hψ).1

/-- If `ψ : ℂ → ℂ` is complex analytic on `Metric.ball 0 R₀` (`0 < R₀`), then
`(TauCeti.taylorSeries ψ 0).evalSeries z = ψ z` on `Metric.ball 0 R₀`. -/
theorem evalSeries_taylorSeries_zero_of_analyticOnNhd {ψ : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R₀)) {z : ℂ} (hz : z ∈ Metric.ball 0 R₀) :
    (TauCeti.taylorSeries ψ 0).evalSeries z = ψ z :=
  (taylorSeries_zero_onOpenDisc_of_analyticOnNhd hR₀ hψ).2 z hz

/-- Extracting the Taylor series of `f.evalSeries` recovers `f` whenever `f` lies on an open disc
of positive radius `R₀`. -/
theorem OnOpenDisc.taylorSeries_evalSeries_zero {f : ℂ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hR₀ : 0 < R₀) : TauCeti.taylorSeries f.evalSeries 0 = f := by
  ext n
  have han0 : AnalyticAt ℂ f.evalSeries 0 :=
    hf.analyticOnNhd_evalSeries 0 (Metric.mem_ball_self hR₀)
  rw [han0.coeff_taylorSeries_eq_iteratedDeriv_div n, hf.iteratedDeriv_evalSeries_zero hR₀ n]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_div_cancel_left₀ (coeff n f) hfac

end UniquenessAndTaylor

section ArtanhAndRealToComplex

private lemma onOpenDisc_one_sub_X_sq (K : Type*) [RCLike K] :
    (1 - (X : K⟦X⟧) ^ 2).OnOpenDisc 1 :=
  onOpenDisc_one.sub (onOpenDisc_X.pow 2)

private lemma neg_two_mul_X_eq_neg_smul (K : Type*) [RCLike K] :
    (-(2 * (X : K⟦X⟧))) = -((2 : K) • (X : K⟦X⟧)) := by
  ext n
  simp [smul_eq_mul]

private lemma onOpenDisc_neg_two_mul_X (K : Type*) [RCLike K] :
    (-(2 * (X : K⟦X⟧))).OnOpenDisc 1 := by
  rw [neg_two_mul_X_eq_neg_smul]
  exact (onOpenDisc_X.smul (2 : K)).neg

private lemma evalAt_one_sub_X_sq {K : Type*} [RCLike K] {x : K} (hx : ‖x‖ < 1) :
    (1 - (X : K⟦X⟧) ^ 2).evalAt x = 1 - x ^ 2 := by
  rw [onOpenDisc_one.evalAt_sub (onOpenDisc_X.pow 2) hx, evalAt_one,
    onOpenDisc_X.evalAt_pow 2 hx, evalAt_X]

private lemma evalAt_neg_two_mul_X {K : Type*} [RCLike K] {x : K} (hx : ‖x‖ < 1) :
    (-(2 * (X : K⟦X⟧))).evalAt x = -(2 * x) := by
  rw [neg_two_mul_X_eq_neg_smul, evalAt_neg, onOpenDisc_X.evalAt_smul 2 hx, evalAt_X, smul_eq_mul]

private lemma complex_ofRealHom_eq_algebraMap : Complex.ofRealHom = algebraMap ℝ ℂ := by
  ext x
  simp [Complex.ofRealHom_eq_coe]

/-- Over `ℝ` or `ℂ` (more generally any `[RCLike K]` with `[Algebra ℚ K]`), the formal inverse
hyperbolic tangent series `PowerSeries.artanh K` lies on the open unit disc `1`. -/
theorem onOpenDisc_one_artanh (K : Type*) [RCLike K] [Algebra ℚ K] :
    (PowerSeries.artanh K).OnOpenDisc 1 := by
  refine onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [coeff_artanh]
  split_ifs with hn
  · have hq : algebraMap ℚ K (1 / (n : ℚ)) = (n : K)⁻¹ := by
      rw [one_div, map_inv₀, map_natCast]
    rw [hq, norm_inv, RCLike.norm_natCast]
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.pos
    exact inv_le_one_of_one_le₀ hn_ge
  · simp

/-- On the open unit interval `(-1, 1)`, the formal power series `PowerSeries.artanh ℝ` evaluates
pointwise to `Real.artanh`. -/
theorem evalAt_artanh_eq_real_artanh {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (PowerSeries.artanh ℝ).evalAt x = Real.artanh x := by
  have hdisc := onOpenDisc_one_artanh ℝ
  have hdiff_pow : DifferentiableOn ℝ (PowerSeries.artanh ℝ).evalAt (Set.Ioo (-1 : ℝ) 1) :=
    fun y hy ↦
      (PaperLib.PowerSeries.OnOpenDisc.hasDerivAt_evalAt_of_abs_lt hdisc
        (abs_lt.mpr hy)).differentiableAt.differentiableWithinAt
  have hderiv_eq : Set.EqOn (_root_.deriv (PowerSeries.artanh ℝ).evalAt)
      (_root_.deriv Real.artanh) (Set.Ioo (-1 : ℝ) 1) := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have hy_norm : ‖y‖ < 1 := by rwa [Real.norm_eq_abs]
    rw [PaperLib.PowerSeries.OnOpenDisc.deriv_evalAt hdisc hy_abs, Real.deriv_artanh hy]
    have hmul := congrArg (fun f : ℝ⟦X⟧ ↦ f.evalAt y) (one_sub_X_sq_mul_derivative_artanh (R := ℝ))
    rw [(onOpenDisc_one_sub_X_sq ℝ).evalAt_mul hdisc.derivative hy_norm, evalAt_one,
      evalAt_one_sub_X_sq hy_norm] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have h0_eq : (PowerSeries.artanh ℝ).evalAt 0 = Real.artanh 0 := by simp
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo hdiff_pow Real.differentiableOn_artanh
    hderiv_eq h0_mem h0_eq hx

/-- Mapping a real formal power series along `Complex.ofRealHom` preserves `OnOpenDisc`. -/
theorem OnOpenDisc.map_ofRealHom {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) :
    (f.map Complex.ofRealHom).OnOpenDisc R₀ := by
  rw [complex_ofRealHom_eq_algebraMap]
  exact hf.map_ofReal

/-- Evaluating the complexification `f.map Complex.ofRealHom` at a real argument `(x : ℂ)` agrees
with coercing the real value `f.evalAt x` to `ℂ`. -/
theorem evalSeries_map_ofReal (f : ℝ⟦X⟧) (x : ℝ) :
    (f.map Complex.ofRealHom).evalSeries (x : ℂ) = ((f.evalAt x : ℝ) : ℂ) := by
  rw [evalSeries_eq_evalAt, complex_ofRealHom_eq_algebraMap, evalAt_map_algebraMap,
    evalAt_complex_ofReal]

/-- On `(-1, 1)`, the complex formal series `PowerSeries.artanh ℂ` evaluated at `(x : ℂ)` agrees
with `(Real.artanh x : ℂ)`. -/
theorem evalSeries_artanh_ofReal {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (PowerSeries.artanh ℂ).evalSeries (x : ℂ) = (Real.artanh x : ℂ) := by
  rw [← map_artanh (R := ℝ) Complex.ofRealHom, evalSeries_map_ofReal,
    evalAt_artanh_eq_real_artanh hx]

end ArtanhAndRealToComplex

section SecondOrderODEBridge

private lemma onOpenDisc_hasDerivAt_deriv_evalSeries {R₀ : ℝ} {y : ℂ⟦X⟧}
    (hy : y.OnOpenDisc R₀) {z : ℂ} (hz : z ∈ Metric.ball 0 R₀) :
    HasDerivAt (_root_.deriv y.evalSeries) ((d⁄dX (d⁄dX y)).evalSeries z) z := by
  have hz_norm : ‖z‖ < R₀ := by simpa [Metric.mem_ball] using hz
  have hev : _root_.deriv y.evalSeries =ᶠ[𝓝 z] (d⁄dX y).evalSeries := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact hy.deriv_evalSeries (by simpa [Metric.mem_ball] using hw)
  exact (hy.derivative.hasDerivAt_evalSeries hz_norm).congr_of_eventuallyEq hev

private lemma evalSeries_secondOrderLinearODE_eq {R₀ : ℝ} {p₂ p₁ p₀ y : ℂ⟦X⟧}
    (hp₂ : p₂.OnOpenDisc R₀) (hp₁ : p₁.OnOpenDisc R₀) (hp₀ : p₀.OnOpenDisc R₀)
    (hy : y.OnOpenDisc R₀) {z : ℂ} (hz : ‖z‖ < R₀) :
    (p₂ * d⁄dX (d⁄dX y) + p₁ * d⁄dX y + p₀ * y).evalSeries z =
      p₂.evalSeries z * (d⁄dX (d⁄dX y)).evalSeries z +
        p₁.evalSeries z * (d⁄dX y).evalSeries z + p₀.evalSeries z * y.evalSeries z := by
  have h12 : (p₂ * d⁄dX (d⁄dX y) + p₁ * d⁄dX y).OnOpenDisc R₀ :=
    (hp₂.mul hy.derivative.derivative).add (hp₁.mul hy.derivative)
  rw [h12.evalSeries_add (hp₀.mul hy) hz,
    (hp₂.mul hy.derivative.derivative).evalSeries_add (hp₁.mul hy.derivative) hz,
    hp₂.evalSeries_mul hy.derivative.derivative hz,
    hp₁.evalSeries_mul hy.derivative hz,
    hp₀.evalSeries_mul hy hz]

private lemma onOpenDisc_hasDerivAt_deriv_evalAt {R₀ : ℝ} {y : ℝ⟦X⟧}
    (hy : y.OnOpenDisc R₀) {x : ℝ} (hx : x ∈ Set.Ioo (-R₀) R₀) :
    HasDerivAt (_root_.deriv y.evalAt) ((d⁄dX (d⁄dX y)).evalAt x) x := by
  have hev : _root_.deriv y.evalAt =ᶠ[𝓝 x] (d⁄dX y).evalAt := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact PaperLib.PowerSeries.OnOpenDisc.deriv_evalAt hy (abs_lt.mpr ht)
  exact (PaperLib.PowerSeries.OnOpenDisc.hasDerivAt_evalAt_of_abs_lt hy.derivative
    (abs_lt.mpr hx)).congr_of_eventuallyEq hev

private lemma evalAt_secondOrderLinearODE_eq {R₀ : ℝ} {p₂ p₁ p₀ y : ℝ⟦X⟧}
    (hp₂ : p₂.OnOpenDisc R₀) (hp₁ : p₁.OnOpenDisc R₀) (hp₀ : p₀.OnOpenDisc R₀)
    (hy : y.OnOpenDisc R₀) {x : ℝ} (hx : ‖x‖ < R₀) :
    (p₂ * d⁄dX (d⁄dX y) + p₁ * d⁄dX y + p₀ * y).evalAt x =
      p₂.evalAt x * (d⁄dX (d⁄dX y)).evalAt x +
        p₁.evalAt x * (d⁄dX y).evalAt x + p₀.evalAt x * y.evalAt x := by
  have h12 : (p₂ * d⁄dX (d⁄dX y) + p₁ * d⁄dX y).OnOpenDisc R₀ :=
    (hp₂.mul hy.derivative.derivative).add (hp₁.mul hy.derivative)
  rw [h12.evalAt_add (hp₀.mul hy) hx,
    (hp₂.mul hy.derivative.derivative).evalAt_add (hp₁.mul hy.derivative) hx,
    hp₂.evalAt_mul hy.derivative.derivative hx,
    hp₁.evalAt_mul hy.derivative hx,
    hp₀.evalAt_mul hy hx]

/-- **Formal-to-analytic ODE bridge (complex)**: if `p₂, p₁, p₀, y : ℂ⟦X⟧` lie on the open disc
of radius `R₀` and satisfy the formal second-order linear ODE
`p₂ * y'' + p₁ * y' + p₀ * y = 0` in `ℂ⟦X⟧`, then `y.evalSeries` solves the corresponding
second-order linear ODE on `Metric.ball 0 R₀`. -/
theorem OnOpenDisc.isSecondOrderLinearODESolOn_evalSeries {R₀ : ℝ} {p₂ p₁ p₀ y : ℂ⟦X⟧}
    (hp₂ : p₂.OnOpenDisc R₀) (hp₁ : p₁.OnOpenDisc R₀) (hp₀ : p₀.OnOpenDisc R₀)
    (hy : y.OnOpenDisc R₀) (hode : p₂ * d⁄dX (d⁄dX y) + p₁ * d⁄dX y + p₀ * y = 0) :
    ODE.IsSecondOrderLinearODESolOn p₂.evalSeries p₁.evalSeries p₀.evalSeries y.evalSeries
      (Metric.ball 0 R₀) := by
  rw [ODE.isSecondOrderLinearODESolOn_iff]
  intro z hz
  have hz_norm : ‖z‖ < R₀ := by simpa [Metric.mem_ball] using hz
  have hd1 := hy.hasDerivAt_evalSeries hz_norm
  have hd2 := onOpenDisc_hasDerivAt_deriv_evalSeries hy hz
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd1.deriv, hd2.deriv, ← evalSeries_secondOrderLinearODE_eq hp₂ hp₁ hp₀ hy hz_norm, hode,
    evalSeries_zero]

/-- Equivalence form of `OnOpenDisc.isSecondOrderLinearODESolOn_evalSeries` when `0 < R₀`. -/
theorem OnOpenDisc.isSecondOrderLinearODESolOn_evalSeries_iff {R₀ : ℝ} (hR₀ : 0 < R₀)
    {p₂ p₁ p₀ y : ℂ⟦X⟧} (hp₂ : p₂.OnOpenDisc R₀) (hp₁ : p₁.OnOpenDisc R₀)
    (hp₀ : p₀.OnOpenDisc R₀) (hy : y.OnOpenDisc R₀) :
    ODE.IsSecondOrderLinearODESolOn p₂.evalSeries p₁.evalSeries p₀.evalSeries y.evalSeries
        (Metric.ball 0 R₀) ↔
      p₂ * d⁄dX (d⁄dX y) + p₁ * d⁄dX y + p₀ * y = 0 := by
  refine ⟨fun hsol ↦ ?_, fun hode ↦ hp₂.isSecondOrderLinearODESolOn_evalSeries hp₁ hp₀ hy hode⟩
  have hF : (p₂ * d⁄dX (d⁄dX y) + p₁ * d⁄dX y + p₀ * y).OnOpenDisc R₀ :=
    ((hp₂.mul hy.derivative.derivative).add (hp₁.mul hy.derivative)).add (hp₀.mul hy)
  refine hF.eq_zero_of_evalSeries_eq_zero hR₀ fun z hz ↦ ?_
  have hz_norm : ‖z‖ < R₀ := by simpa [Metric.mem_ball] using hz
  have hd1 := hy.deriv_evalSeries hz_norm
  have hd2 := (onOpenDisc_hasDerivAt_deriv_evalSeries hy hz).deriv
  rw [evalSeries_secondOrderLinearODE_eq hp₂ hp₁ hp₀ hy hz_norm, ← hd1, ← hd2]
  exact ((ODE.isSecondOrderLinearODESolOn_iff _ _ _ _ _).mp hsol z hz).2.2

/-- **Formal-to-analytic ODE bridge (real)**: if `p₂, p₁, p₀, y : ℝ⟦X⟧` lie on the open disc of
radius `R₀` and satisfy the formal second-order linear ODE `p₂ * y'' + p₁ * y' + p₀ * y = 0` in
`ℝ⟦X⟧`, then `y.evalAt` solves the corresponding second-order linear ODE on `Set.Ioo (-R₀) R₀`. -/
theorem OnOpenDisc.isSecondOrderLinearODESolOn_evalAt {R₀ : ℝ} {p₂ p₁ p₀ y : ℝ⟦X⟧}
    (hp₂ : p₂.OnOpenDisc R₀) (hp₁ : p₁.OnOpenDisc R₀) (hp₀ : p₀.OnOpenDisc R₀)
    (hy : y.OnOpenDisc R₀) (hode : p₂ * d⁄dX (d⁄dX y) + p₁ * d⁄dX y + p₀ * y = 0) :
    ODE.IsSecondOrderLinearODESolOn p₂.evalAt p₁.evalAt p₀.evalAt y.evalAt (Set.Ioo (-R₀) R₀) := by
  rw [ODE.isSecondOrderLinearODESolOn_iff]
  intro x hx
  have hx_abs : |x| < R₀ := abs_lt.mpr hx
  have hx_norm : ‖x‖ < R₀ := by rwa [Real.norm_eq_abs]
  have hd1 := PaperLib.PowerSeries.OnOpenDisc.hasDerivAt_evalAt_of_abs_lt hy hx_abs
  have hd2 := onOpenDisc_hasDerivAt_deriv_evalAt hy hx
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd1.deriv, hd2.deriv, ← evalAt_secondOrderLinearODE_eq hp₂ hp₁ hp₀ hy hx_norm, hode,
    evalAt_zero]

/-- Equivalence form of `OnOpenDisc.isSecondOrderLinearODESolOn_evalAt` when `0 < R₀`. -/
theorem OnOpenDisc.isSecondOrderLinearODESolOn_evalAt_iff {R₀ : ℝ} (hR₀ : 0 < R₀)
    {p₂ p₁ p₀ y : ℝ⟦X⟧} (hp₂ : p₂.OnOpenDisc R₀) (hp₁ : p₁.OnOpenDisc R₀)
    (hp₀ : p₀.OnOpenDisc R₀) (hy : y.OnOpenDisc R₀) :
    ODE.IsSecondOrderLinearODESolOn p₂.evalAt p₁.evalAt p₀.evalAt y.evalAt (Set.Ioo (-R₀) R₀) ↔
      p₂ * d⁄dX (d⁄dX y) + p₁ * d⁄dX y + p₀ * y = 0 := by
  refine ⟨fun hsol ↦ ?_, fun hode ↦ hp₂.isSecondOrderLinearODESolOn_evalAt hp₁ hp₀ hy hode⟩
  have hF : (p₂ * d⁄dX (d⁄dX y) + p₁ * d⁄dX y + p₀ * y).OnOpenDisc R₀ :=
    ((hp₂.mul hy.derivative.derivative).add (hp₁.mul hy.derivative)).add (hp₀.mul hy)
  refine hF.eq_zero_of_evalAt_eq_zero hR₀ fun x hx ↦ ?_
  have hx_abs : |x| < R₀ := abs_lt.mpr hx
  have hx_norm : ‖x‖ < R₀ := by rwa [Real.norm_eq_abs]
  have hd1 := PaperLib.PowerSeries.OnOpenDisc.deriv_evalAt hy hx_abs
  have hd2 := (onOpenDisc_hasDerivAt_deriv_evalAt hy hx).deriv
  rw [evalAt_secondOrderLinearODE_eq hp₂ hp₁ hp₀ hy hx_norm, ← hd1, ← hd2]
  exact ((ODE.isSecondOrderLinearODESolOn_iff _ _ _ _ _).mp hsol x hx).2.2

/-- A complex-analytic function `ψ` on `Metric.ball 0 R₀` (`0 < R₀`) solves the second-order
linear ODE with coefficients `p₂.evalSeries, p₁.evalSeries, p₀.evalSeries` if and only if its
Taylor series `TauCeti.taylorSeries ψ 0` satisfies the formal ODE in `ℂ⟦X⟧`. -/
theorem isSecondOrderLinearODESolOn_taylorSeries_zero_iff {R₀ : ℝ} (hR₀ : 0 < R₀)
    {p₂ p₁ p₀ : ℂ⟦X⟧} (hp₂ : p₂.OnOpenDisc R₀) (hp₁ : p₁.OnOpenDisc R₀)
    (hp₀ : p₀.OnOpenDisc R₀) {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ (Metric.ball 0 R₀)) :
    ODE.IsSecondOrderLinearODESolOn p₂.evalSeries p₁.evalSeries p₀.evalSeries ψ
        (Metric.ball 0 R₀) ↔
      p₂ * d⁄dX (d⁄dX (TauCeti.taylorSeries ψ 0)) + p₁ * d⁄dX (TauCeti.taylorSeries ψ 0) +
        p₀ * TauCeti.taylorSeries ψ 0 = 0 := by
  obtain ⟨htay, heq⟩ := taylorSeries_zero_onOpenDisc_of_analyticOnNhd hR₀ hψ
  rw [← hp₂.isSecondOrderLinearODESolOn_evalSeries_iff hR₀ hp₁ hp₀ htay]
  refine ⟨fun hsol ↦ hsol.congr Metric.isOpen_ball (fun z hz ↦ (heq z hz).symm),
    fun hsol ↦ hsol.congr Metric.isOpen_ball heq⟩

/-- Formal second-order differential equation satisfied by `PowerSeries.artanh R`:
`(1 - X^2) * y'' - 2 * X * y' = 0`. -/
theorem secondOrderODE_artanh (R : Type*) [CommRing R] [Algebra ℚ R] :
    (1 - (X : R⟦X⟧) ^ 2) * d⁄dX (d⁄dX (artanh R)) + (-(2 * (X : R⟦X⟧))) * d⁄dX (artanh R) +
      0 * artanh R = 0 := by
  have hd := congrArg (d⁄dX) (one_sub_X_sq_mul_derivative_artanh (R := R))
  rw [derivative.leibniz, derivative_one] at hd
  have hd12 : d⁄dX (1 - (X : R⟦X⟧) ^ 2) = -(2 * (X : R⟦X⟧)) := by
    rw [map_sub, derivative_one, derivative_pow, derivative_X, mul_one, pow_one]
    simp only [Nat.cast_ofNat, zero_sub]
  rw [smul_eq_mul, smul_eq_mul, hd12] at hd
  linear_combination hd

/-- Concrete real power-series ODE witness: `(PowerSeries.artanh ℝ).evalAt` solves
`(1 - x^2) * y''(x) - 2 * x * y'(x) = 0` on `(-1, 1)`. -/
theorem isSecondOrderLinearODESolOn_evalAt_artanh :
    ODE.IsSecondOrderLinearODESolOn (fun x : ℝ ↦ 1 - x ^ 2) (fun x ↦ -(2 * x)) (fun _ ↦ 0)
      (artanh ℝ).evalAt (Set.Ioo (-1 : ℝ) 1) := by
  have hsol := (onOpenDisc_one_sub_X_sq ℝ).isSecondOrderLinearODESolOn_evalAt
    (onOpenDisc_neg_two_mul_X ℝ) onOpenDisc_zero (onOpenDisc_one_artanh ℝ)
    (secondOrderODE_artanh ℝ)
  refine fun x hx ↦ ?_
  have hx_norm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    exact hx
  obtain ⟨hd1, hd2, heq⟩ := hsol x hx
  rw [evalAt_one_sub_X_sq hx_norm, evalAt_neg_two_mul_X hx_norm, evalAt_zero] at heq
  exact ⟨hd1, hd2, heq⟩

/-- Concrete special-function ODE witness: `Real.artanh` solves
`(1 - x^2) * y''(x) - 2 * x * y'(x) = 0` on `(-1, 1)`. -/
theorem isSecondOrderLinearODESolOn_real_artanh :
    ODE.IsSecondOrderLinearODESolOn (fun x : ℝ ↦ 1 - x ^ 2) (fun x ↦ -(2 * x)) (fun _ ↦ 0)
      Real.artanh (Set.Ioo (-1 : ℝ) 1) :=
  isSecondOrderLinearODESolOn_evalAt_artanh.congr isOpen_Ioo
    fun _ hx ↦ evalAt_artanh_eq_real_artanh hx

/-- Concrete complex power-series ODE witness: `(PowerSeries.artanh ℂ).evalSeries` solves
`(1 - z^2) * y''(z) - 2 * z * y'(z) = 0` on `Metric.ball 0 1`. -/
theorem isSecondOrderLinearODESolOn_evalSeries_artanh :
    ODE.IsSecondOrderLinearODESolOn (fun z : ℂ ↦ 1 - z ^ 2) (fun z ↦ -(2 * z)) (fun _ ↦ 0)
      (artanh ℂ).evalSeries (Metric.ball 0 1) := by
  have hsol := (onOpenDisc_one_sub_X_sq ℂ).isSecondOrderLinearODESolOn_evalSeries
    (onOpenDisc_neg_two_mul_X ℂ) onOpenDisc_zero (onOpenDisc_one_artanh ℂ)
    (secondOrderODE_artanh ℂ)
  refine fun z hz ↦ ?_
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  obtain ⟨hd1, hd2, heq⟩ := hsol z hz
  rw [evalSeries_eq_evalAt, evalSeries_eq_evalAt, evalAt_one_sub_X_sq hz_norm,
    evalAt_neg_two_mul_X hz_norm, evalSeries_zero] at heq
  exact ⟨hd1, hd2, heq⟩

end SecondOrderODEBridge

end PowerSeries
