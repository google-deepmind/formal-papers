/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.FiniteOrder

import PaperLib.Analysis.Nevanlinna.PoissonJensen
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Hadamard Quotient Factorization for Entire Functions of Finite Order

This module proves the Hadamard quotient factorization theorem for entire functions of finite
growth order: if `F, G : ℂ → ℂ` are nonzero entire functions of growth order at most `A ≥ 0`
that vanish to the same multiplicity `analyticOrderNatAt F z = analyticOrderNatAt G z` at every
point `z : ℂ`, then there exists a polynomial `P : Polynomial ℂ` of degree at most `⌊A⌋₊` such
that `F z = Complex.exp (P.eval z) * G z` for all `z : ℂ`.

Unlike canonical-product approaches, the proof requires neither `F 0 ≠ 0` nor Weierstrass
product convergence estimates: dividing out common zeros via simply connected divisor
factorization yields `F = G * exp Q` with `Q` entire, the Blaschke sums in the Poisson--Jensen
formulas for `F` and `G` cancel identically on zero-free circles, Jensen's formula controls the
circle average of `|log ‖·‖|`, and Borel--Carathéodory combined with polynomial Liouville
rigidity bounds the degree of `Q`.

## Main declarations

* `Complex.orderLE_cexp_polynomial_eval`, `Complex.isFiniteOrder_cexp_polynomial_eval`:
  for any `P : Polynomial ℂ`, `z ↦ Complex.exp (P.eval z)` has growth order at most `P.natDegree`
  and hence finite growth order.
* `Complex.analyticOrderNatAt_cexp_mul`: multiplying an entire function by `Complex.exp (Q ·)`
  preserves `analyticOrderNatAt` at every point of `ℂ`.
* `Complex.exists_circleAverage_abs_log_norm_le_rpow`: for any nonzero entire function `f` with
  `TauCeti.OrderLE f A` and `p > A` (`p > 0`), the circle average of `|Real.log ‖f ζ‖|` on
  `sphere 0 R` is `O(R ^ p)` as `R → ∞`.
* `Complex.exists_polynomial_cexp_mul_of_orderLE`: Hadamard quotient factorization at growth
  order `A ≥ 0`, yielding `P : Polynomial ℂ` with `P.natDegree ≤ ⌊A⌋₊` and
  `∀ z, F z = Complex.exp (P.eval z) * G z`.
* `Complex.exists_polynomial_cexp_mul_of_orderLE_nat`: specialization to natural-number growth
  order `n : ℕ` (`P.natDegree ≤ n`).
* `Complex.exists_polynomial_cexp_mul_of_isFiniteOrder`: finite-order Hadamard quotient
  factorization for `TauCeti.IsFiniteOrder F` and `TauCeti.IsFiniteOrder G`.
* `Complex.exists_polynomial_cexp_mul_of_orderLE_two`,
  `Complex.exists_quadratic_cexp_mul_of_orderLE_two`: order-at-most-two specializations in both
  polynomial (`P.natDegree ≤ 2`) and explicit quadratic (`q₀ + q₁ * z + q₂ * z ^ 2`) form.
* `Complex.orderLE_sin_one`, `Complex.orderLE_cexp_sq_mul_sin_two`,
  `Complex.infinite_zeros_sin`, `Complex.infinite_zeros_cexp_sq_mul_sin`,
  `Complex.analyticOrderNatAt_cexp_sq_mul_sin`: positive infinite-zero witness pair
  `F z = Complex.exp (z ^ 2) * Complex.sin z` and `G z = Complex.sin z` at order `2`.
* `Complex.analyticOrderNatAt_cexp_cexp_eq_const_one`,
  `Complex.not_exists_polynomial_cexp_mul_cexp_cexp`: sharpness witness pair
  `F z = Complex.exp (Complex.exp z)` and `G z = 1` showing that the finite-order hypothesis
  cannot be dropped.

## References

* Matthias Wellershoff, *Sampling at twice the Nyquist rate in two frequency bins guarantees
  uniqueness in Gabor phase retrieval*, arXiv:2206.03946 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Asymptotics Bornology Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators

namespace Complex

/-! ### 1. Exponential polynomials and multiplicity preservation -/

/-- For any complex polynomial `P : Polynomial ℂ`, the entire function
`z ↦ Complex.exp (P.eval z)` has growth order at most `P.natDegree`. -/
theorem orderLE_cexp_polynomial_eval (P : Polynomial ℂ) :
    TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (P.eval z)) P.natDegree := by
  have heq : (fun z : ℂ ↦ Complex.exp (P.eval z)) =
      fun z : ℂ ↦ ∏ k ∈ Finset.range (P.natDegree + 1), Complex.exp (P.coeff k * z ^ k) := by
    ext z
    rw [Polynomial.eval_eq_sum_range, Complex.exp_sum]
  rw [heq]
  refine TauCeti.OrderLE.prod fun k hk ↦ ?_
  have hle : (k : ℝ) ≤ P.natDegree := by
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (TauCeti.orderLE_cexp_mul_pow (P.coeff k) k).mono hle

/-- For any complex polynomial `P : Polynomial ℂ`, the entire function
`z ↦ Complex.exp (P.eval z)` has finite growth order. -/
theorem isFiniteOrder_cexp_polynomial_eval (P : Polynomial ℂ) :
    TauCeti.IsFiniteOrder (fun z : ℂ ↦ Complex.exp (P.eval z)) :=
  (orderLE_cexp_polynomial_eval P).isFiniteOrder

/-- Multiplying an entire function `G` by `z ↦ Complex.exp (Q z)` for an entire function `Q`
preserves `analyticOrderNatAt` at every point `z : ℂ`. -/
theorem analyticOrderNatAt_cexp_mul {Q G : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hG : Differentiable ℂ G) (z : ℂ) :
    analyticOrderNatAt (fun w ↦ Complex.exp (Q w) * G w) z = analyticOrderNatAt G z := by
  have hu : AnalyticAt ℂ (fun w ↦ Complex.exp (Q w)) z :=
    (Complex.differentiable_exp.comp hQ).analyticAt z
  have hg : AnalyticAt ℂ G z := hG.analyticAt z
  have hmul : (fun w ↦ Complex.exp (Q w) * G w) = (fun w ↦ Complex.exp (Q w)) * G := rfl
  rw [hmul, analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_mul hu hg,
    hu.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero (Q z)), zero_add]

/-! ### 2. Circle-average `L¹` bound for `log ‖f ·‖` via Jensen's formula -/

/-- For any nonzero entire function `f : ℂ → ℂ` of growth order at most `A` and any exponent
`p > A` with `0 < p`, there exist `C > 0` and `R₀ ≥ 1` such that for all `R ≥ R₀`,
`circleAverage (fun ζ ↦ |Real.log ‖f ζ‖|) 0 R ≤ C * R ^ p`. -/
theorem exists_circleAverage_abs_log_norm_le_rpow {f : ℂ → ℂ} {A p : ℝ}
    (hf : Differentiable ℂ f) (hf0 : f ≠ 0) (ho : TauCeti.OrderLE f A)
    (hpA : A < p) (hp0 : 0 < p) :
    ∃ C > 0, ∃ R₀ ≥ 1, ∀ R ≥ R₀,
      circleAverage (fun ζ ↦ |Real.log ‖f ζ‖|) 0 R ≤ C * R ^ p := by
  obtain ⟨z₀, hfz₀⟩ := Function.ne_iff.mp hf0
  have hfan : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hord0 : meromorphicOrderAt f 0 ≠ ⊤ :=
    hfan.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨z₀, Set.mem_univ z₀, hfz₀⟩ (Set.mem_univ 0)
  have htrail_ne : meromorphicTrailingCoeffAt f 0 ≠ 0 :=
    (hf.analyticAt 0).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero hord0
  have htrail_pos : 0 < ‖meromorphicTrailingCoeffAt f 0‖ := norm_pos_iff.mpr htrail_ne
  obtain ⟨c, _, hb⟩ := (ho.isBigO hpA).exists_pos
  obtain ⟨L, _, hL⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hb.bound
  let c' : ℝ := max c 1
  have hc'1 : 1 ≤ c' := le_max_right c 1
  have hlog_c' : 0 ≤ Real.log c' := Real.log_nonneg hc'1
  let C : ℝ := 2 * Real.log c' + |Real.log ‖meromorphicTrailingCoeffAt f 0‖| + 2
  have hC_pos : 0 < C := by
    dsimp [C]
    linarith [abs_nonneg (Real.log ‖meromorphicTrailingCoeffAt f 0‖)]
  refine ⟨C, hC_pos, max L 1, le_max_right L 1, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_right L 1).trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hRL : L ≤ R := (le_max_left L 1).trans hR
  let CB : Set ℂ := Metric.closedBall (0 : ℂ) |R|
  have hfan_cb : AnalyticOnNhd ℂ f CB := fun z _ ↦ hf.analyticAt z
  have hfan_sph : AnalyticOnNhd ℂ f (Metric.sphere (0 : ℂ) |R|) := fun z _ ↦ hf.analyticAt z
  -- Lower bound on `circleAverage (log ‖f ·‖) 0 R` from Jensen's formula.
  have hjensen := hfan_cb.meromorphicOn.circleAverage_log_norm hR_pos.ne'
  have hsum_nonneg :
      0 ≤ ∑ᶠ u, (MeromorphicOn.divisor f CB u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu_cb : u ∈ CB
    · by_cases hu0 : u = 0
      · simp [hu0]
      · have hdiv_nonneg : 0 ≤ (MeromorphicOn.divisor f CB u : ℝ) := by
          exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfan_cb u
        have hu_norm_pos : 0 < ‖(0 : ℂ) - u‖ := by
          simpa only [zero_sub, norm_neg, norm_pos_iff] using hu0
        have hu_norm_le : ‖(0 : ℂ) - u‖ ≤ R := by
          simpa only [CB, Metric.mem_closedBall, dist_zero_right, abs_of_pos hR_pos,
            zero_sub, norm_neg] using hu_cb
        have hlog_nonneg : 0 ≤ Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
          rw [← div_eq_mul_inv]
          exact Real.log_nonneg ((one_le_div hu_norm_pos).mpr hu_norm_le)
        exact mul_nonneg hdiv_nonneg hlog_nonneg
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu_cb]
  have hcenter_nonneg : 0 ≤ (MeromorphicOn.divisor f CB 0 : ℝ) * Real.log R := by
    have hdiv0 : 0 ≤ (MeromorphicOn.divisor f CB 0 : ℝ) := by
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfan_cb 0
    exact mul_nonneg hdiv0 (Real.log_nonneg hR1)
  have hlog_avg_ge :
      Real.log ‖meromorphicTrailingCoeffAt f 0‖ ≤
        circleAverage (fun ζ ↦ Real.log ‖f ζ‖) 0 R := by
    linarith [hjensen, hsum_nonneg, hcenter_nonneg]
  -- Upper bound on `circleAverage (posLog ‖f ·‖) 0 R` from `OrderLE f A`.
  have hInt_pos : CircleIntegrable (fun ζ ↦ Real.posLog ‖f ζ‖) 0 R :=
    hfan_sph.meromorphicOn.circleIntegrable_posLog_norm
  have hInt_log : CircleIntegrable (fun ζ ↦ Real.log ‖f ζ‖) 0 R :=
    hfan_sph.meromorphicOn.circleIntegrable_log_norm
  have hposLog_avg_le :
      circleAverage (fun ζ ↦ Real.posLog ‖f ζ‖) 0 R ≤ Real.log c' + R ^ p := by
    have hpt : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|,
        Real.posLog ‖f ζ‖ ≤ Real.log c' + R ^ p := by
      intro ζ hζ
      have hζ_norm : ‖ζ‖ = R := by
        simpa only [Metric.mem_sphere, dist_zero_right, abs_of_pos hR_pos] using hζ
      have hζL : L ≤ ‖ζ‖ := hζ_norm ▸ hRL
      have hfz_le : ‖f ζ‖ ≤ c' * Real.exp (R ^ p) := by
        have h1 : ‖f ζ‖ ≤ c * Real.exp (R ^ p) := by
          simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hζ_norm] using hL hζL
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (Real.exp_pos _).le)
      have h1_le : 1 ≤ |c' * Real.exp (R ^ p)| := by
        rw [abs_of_nonneg (by positivity)]
        exact one_le_mul_of_one_le_of_one_le hc'1
          (Real.one_le_exp (Real.rpow_nonneg hR_pos.le p))
      calc Real.posLog ‖f ζ‖
          ≤ Real.posLog (c' * Real.exp (R ^ p)) :=
            Real.posLog_le_posLog (by linarith [norm_nonneg (f ζ)]) hfz_le
        _ = Real.log (c' * Real.exp (R ^ p)) := Real.posLog_eq_log h1_le
        _ = Real.log c' + R ^ p := by
            rw [Real.log_mul ( zero_lt_one.trans_le hc'1).ne' (Real.exp_ne_zero _), Real.log_exp]
    calc circleAverage (fun ζ ↦ Real.posLog ‖f ζ‖) 0 R
        ≤ circleAverage (fun _ : ℂ ↦ Real.log c' + R ^ p) 0 R :=
          circleAverage_mono hInt_pos (circleIntegrable_const _ 0 R) hpt
      _ = Real.log c' + R ^ p := circleAverage_const _ 0 R
  -- Combine via `|log x| = 2 * posLog x - log x`.
  have habs_eq : (fun ζ : ℂ ↦ |Real.log ‖f ζ‖|) =
      (fun ζ : ℂ ↦ 2 * Real.posLog ‖f ζ‖) - (fun ζ : ℂ ↦ Real.log ‖f ζ‖) := by
    ext ζ
    simp only [Pi.sub_apply]
    linarith [Real.half_mul_log_add_log_abs (x := ‖f ζ‖)]
  have hInt_2pos : CircleIntegrable (fun ζ ↦ 2 * Real.posLog ‖f ζ‖) 0 R := by
    simpa only [CircleIntegrable] using hInt_pos.const_mul 2
  have havg_abs :
      circleAverage (fun ζ ↦ |Real.log ‖f ζ‖|) 0 R =
        2 * circleAverage (fun ζ ↦ Real.posLog ‖f ζ‖) 0 R -
          circleAverage (fun ζ ↦ Real.log ‖f ζ‖) 0 R := by
    rw [habs_eq, circleAverage_sub hInt_2pos hInt_log]
    congr 1
    simpa only [smul_eq_mul] using
      circleAverage_fun_smul (a := (2 : ℝ)) (f := fun ζ ↦ Real.posLog ‖f ζ‖)
        (c := (0 : ℂ)) (R := R)
  have hRp1 : 1 ≤ R ^ p := Real.one_le_rpow hR1 hp0.le
  have hconst_nonneg : 0 ≤ 2 * Real.log c' + |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
    linarith [abs_nonneg (Real.log ‖meromorphicTrailingCoeffAt f 0‖)]
  have hconst_mul :
      2 * Real.log c' + |Real.log ‖meromorphicTrailingCoeffAt f 0‖| ≤
        (2 * Real.log c' + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) * R ^ p :=
    le_mul_of_one_le_right hconst_nonneg hRp1
  have hneg_trail :
      -Real.log ‖meromorphicTrailingCoeffAt f 0‖ ≤
        |Real.log ‖meromorphicTrailingCoeffAt f 0‖| :=
    neg_le_abs _
  rw [havg_abs]
  dsimp [C]
  linarith [htrail_pos]

/-! ### 3. Hadamard quotient factorization -/

private lemma abs_planarPoissonIntegral_le_four_mul_circleAverage_abs {g : ℂ → ℝ} {r R : ℝ}
    {w : ℂ} (hr : 0 < r) (hrR : 4 * r < R) (hg : CircleIntegrable g 0 R)
    (hw : w ∈ Metric.ball (0 : ℂ) (2 * r)) :
    |TauCeti.planarPoissonIntegral g 0 R w| ≤ 4 * circleAverage (fun ζ ↦ |g ζ|) 0 R := by
  have hR_pos : 0 < R := by linarith
  have hw_norm : ‖w‖ < 2 * r := mem_ball_zero_iff.mp hw
  have hw_ball : w ∈ Metric.ball (0 : ℂ) |R| := by
    rw [mem_ball_zero_iff, abs_of_pos hR_pos]
    linarith
  have hw_not_sph : w ∉ Metric.sphere (0 : ℂ) |R| :=
    Set.disjoint_right.mp Metric.sphere_disjoint_ball hw_ball
  have hK_cont : ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) |R|) :=
    TauCeti.continuousOn_poissonKernel hw_not_sph
  have hInt_prod : CircleIntegrable (fun ζ ↦ |(poissonKernel 0 w • g) ζ|) 0 R :=
    (hg.continuousOn_smul hK_cont).fun_abs
  have hInt_bound : CircleIntegrable (fun ζ ↦ 4 * |g ζ|) 0 R := by
    simpa only [CircleIntegrable] using hg.fun_abs.const_mul 4
  have hpt : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|,
      |(poissonKernel 0 w • g) ζ| ≤ 4 * |g ζ| := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := by
      simpa only [Metric.mem_sphere, dist_zero_right, abs_of_pos hR_pos] using hζ
    have hK_nonneg : 0 ≤ poissonKernel 0 w ζ :=
      TauCeti.poissonKernel_nonneg (by simp only [sub_zero, hζ_norm]; linarith)
    have hdist : R / 2 ≤ dist w ζ := by
      have htri := dist_triangle (0 : ℂ) w ζ
      simp only [dist_zero_left, hζ_norm] at htri
      linarith
    have hK_le4 : poissonKernel 0 w ζ ≤ 4 := by
      calc poissonKernel 0 w ζ
          ≤ (R ^ 2 - ‖w - 0‖ ^ 2) / (R / 2) ^ 2 :=
            TauCeti.poissonKernel_le_of_le_dist (half_pos hR_pos)
              (Metric.ball_subset_closedBall hw_ball) hζ hdist
        _ ≤ R ^ 2 / (R / 2) ^ 2 :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖w - 0‖]) (by positivity)
        _ = 4 := by field_simp [hR_pos.ne']; ring
    change |poissonKernel 0 w ζ * g ζ| ≤ 4 * |g ζ|
    rw [abs_mul, abs_of_nonneg hK_nonneg]
    exact mul_le_mul_of_nonneg_right hK_le4 (abs_nonneg (g ζ))
  rw [TauCeti.planarPoissonIntegral_def]
  calc |circleAverage (poissonKernel 0 w • g) 0 R|
      ≤ circleAverage (fun ζ ↦ |(poissonKernel 0 w • g) ζ|) 0 R :=
        abs_circleAverage_le_circleAverage_abs
    _ ≤ circleAverage (fun ζ ↦ 4 * |g ζ|) 0 R :=
        circleAverage_mono hInt_prod hInt_bound hpt
    _ = 4 * circleAverage (fun ζ ↦ |g ζ|) 0 R := by
        simpa only [smul_eq_mul] using
          circleAverage_fun_smul (a := (4 : ℝ)) (f := fun ζ ↦ |g ζ|) (c := (0 : ℂ)) (R := R)

private lemma exists_polynomial_of_re_le_rpow {Q : ℂ → ℂ} {n : ℕ} {p K r₀ : ℝ}
    (hQ : Differentiable ℂ Q) (hp0 : 0 < p) (hpn : p < ((n + 1 : ℕ) : ℝ))
    (hK_pos : 0 < K) (hr₀1 : 1 ≤ r₀)
    (hQ_re_bound : ∀ r ≥ r₀, ∀ w ∈ Metric.ball (0 : ℂ) (2 * r), (Q w).re ≤ K * r ^ p) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ Q = P.eval := by
  have hQO : Q =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ p := by
    refine IsBigO.of_bound (2 * K + 2 + 3 * ‖Q 0‖) ?_
    filter_upwards [eventually_cobounded_le_norm r₀] with z hz
    have hz1 : 1 ≤ ‖z‖ := hr₀1.trans hz
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
    let M : ℝ := K * ‖z‖ ^ p + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hM_maps : Set.MapsTo Q (Metric.ball (0 : ℂ) (2 * ‖z‖)) {w : ℂ | w.re ≤ M} := by
      intro w hw
      rw [Set.mem_ofPred_eq]
      dsimp [M]
      linarith [hQ_re_bound ‖z‖ hz w hw]
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (2 * ‖z‖) := by
      rw [mem_ball_zero_iff]
      linarith
    have hbc := Complex.borelCaratheodory hM_pos hQ.differentiableOn hM_maps
      (by positivity : 0 < 2 * ‖z‖) hz_ball
    have hden : 2 * ‖z‖ - ‖z‖ = ‖z‖ := by ring
    rw [hden, mul_div_cancel_right₀ _ hz_pos.ne'] at hbc
    have hlast : ‖Q 0‖ * (2 * ‖z‖ + ‖z‖) / ‖z‖ = 3 * ‖Q 0‖ := by
      field_simp [hz_pos.ne']
      ring
    rw [hlast] at hbc
    have h1_le_zp : 1 ≤ ‖z‖ ^ p := Real.one_le_rpow hz1 hp0.le
    have hconst_le : 2 + 3 * ‖Q 0‖ ≤ (2 + 3 * ‖Q 0‖) * ‖z‖ ^ p :=
      le_mul_of_one_le_right (by positivity) h1_le_zp
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) p)]
    calc ‖Q z‖
        ≤ 2 * M + 3 * ‖Q 0‖ := hbc
      _ = 2 * K * ‖z‖ ^ p + (2 + 3 * ‖Q 0‖) := by dsimp [M]; ring
      _ ≤ 2 * K * ‖z‖ ^ p + (2 + 3 * ‖Q 0‖) * ‖z‖ ^ p := by linarith
      _ = (2 * K + 2 + 3 * ‖Q 0‖) * ‖z‖ ^ p := by ring
  have hr_real : (fun r : ℝ ↦ r ^ p) =o[atTop] fun r : ℝ ↦ r ^ (n + 1) := by
    refine (isLittleO_iff_tendsto' ?_).mpr
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hpn)).congr' ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
      exact False.elim ((pow_ne_zero (n + 1) hr.ne') h0)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [← Real.rpow_natCast, ← Real.rpow_sub hr]
      congr 1
      ring
  have hr_norm : (fun z : ℂ ↦ ‖z‖ ^ p) =o[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ (n + 1) :=
    (hr_real.comp_tendsto
      (tendsto_norm_cobounded_atTop : Tendsto (fun z : ℂ ↦ ‖z‖) (cobounded ℂ) atTop)).congr
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hQo : Q =o[cobounded ℂ] (· ^ (n + 1)) :=
    hQO.trans_isLittleO (hr_norm.trans_isBigO (isBigO_of_le _ fun z ↦ by simp [norm_pow]))
  exact hQ.exists_eq_polynomial_eval_of_isLittleO_pow hQo

/-- **Hadamard Quotient Factorization at Prescribed Growth Order**: if `F, G : ℂ → ℂ` are nonzero
entire functions of growth order at most `A ≥ 0` that vanish to the same multiplicity at every
point `z : ℂ`, then there exists a polynomial `P : Polynomial ℂ` of degree at most `⌊A⌋₊` such
that `F z = Complex.exp (P.eval z) * G z` for all `z : ℂ`. -/
theorem exists_polynomial_cexp_mul_of_orderLE {F G : ℂ → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hoF : TauCeti.OrderLE F A) (hoG : TauCeti.OrderLE G A)
    (hmult : ∀ z : ℂ, analyticOrderNatAt F z = analyticOrderNatAt G z) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊A⌋₊ ∧
      ∀ z : ℂ, F z = Complex.exp (P.eval z) * G z := by
  -- Step 1: Equal global divisors and holomorphic exponential quotient `F = G * exp Q`.
  obtain ⟨zF, hzF⟩ := Function.ne_iff.mp hF0
  obtain ⟨zG, hzG⟩ := Function.ne_iff.mp hG0
  have hFan : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ hF.analyticAt z
  have hGan : AnalyticOnNhd ℂ G Set.univ := fun z _ ↦ hG.analyticAt z
  have hdiv_univ : MeromorphicOn.divisor F Set.univ = MeromorphicOn.divisor G Set.univ := by
    ext z
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hFan.meromorphicOn
        (hF.analyticAt z) (Set.mem_univ z),
      MeromorphicOn.divisor_eq_analyticOrderNatAt hGan.meromorphicOn
        (hG.analyticAt z) (Set.mem_univ z),
      hmult z]
  obtain ⟨Q, hQ_diffOn, hFG_eqOn⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hFan hGan
    ⟨zF, Set.mem_univ zF, hzF⟩ ⟨zG, Set.mem_univ zG, hzG⟩ hdiv_univ
  have hQ : Differentiable ℂ Q := differentiableOn_univ.mp hQ_diffOn
  have hFG_eq : ∀ z : ℂ, F z = G z * Complex.exp (Q z) := fun z ↦ hFG_eqOn (Set.mem_univ z)
  -- Step 2: Intermediate exponent `p ∈ (A, ⌊A⌋₊ + 1)` and circle-average `L¹` bounds.
  set n : ℕ := ⌊A⌋₊
  have hAn : A < ((n + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one A
  let p : ℝ := (A + ((n + 1 : ℕ) : ℝ)) / 2
  have hpA : A < p := by dsimp [p]; linarith
  have hpn : p < ((n + 1 : ℕ) : ℝ) := by dsimp [p]; linarith
  have hp0 : 0 < p := lt_of_le_of_lt hA hpA
  obtain ⟨CF, hCF_pos, R₀F, hR₀F1, hCF_avg⟩ :=
    exists_circleAverage_abs_log_norm_le_rpow hF hF0 hoF hpA hp0
  obtain ⟨CG, hCG_pos, R₀G, hR₀G1, hCG_avg⟩ :=
    exists_circleAverage_abs_log_norm_le_rpow hG hG0 hoG hpA hp0
  let r₀ : ℝ := max R₀F (max R₀G 1)
  have hr₀1 : 1 ≤ r₀ := (le_max_right R₀G 1).trans (le_max_right R₀F _)
  -- Step 3: Non-infinite meromorphic orders of `F` and `G` on `ℂ`.
  have hF_ntop : ∀ u : ℂ, meromorphicOrderAt F u ≠ ⊤ := fun u ↦
    hFan.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨zF, Set.mem_univ zF, hzF⟩ (Set.mem_univ u)
  have hG_ntop : ∀ u : ℂ, meromorphicOrderAt G u ≠ ⊤ := fun u ↦
    hGan.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨zG, Set.mem_univ zG, hzG⟩ (Set.mem_univ u)
  -- Step 4: Bound `(Q w).re` on `ball 0 (2 * r)` via Poisson–Jensen Blaschke cancellation.
  let K : ℝ := 4 * (CF + CG) * 5 ^ p
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hQ_re_bound : ∀ r ≥ r₀, ∀ w ∈ Metric.ball (0 : ℂ) (2 * r), (Q w).re ≤ K * r ^ p := by
    intro r hr
    have hr1 : 1 ≤ r := hr₀1.trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hG_mero : Meromorphic G := fun z ↦ (hG.analyticAt z).meromorphicAt
    obtain ⟨R, hR_Ioo, hR_sph⟩ := ValueDistribution.exists_radius_no_divisor_on_sphere hG_mero
      (by positivity : 0 < 4 * r) (by linarith : 4 * r < 5 * r)
    have hR_pos : 0 < R := (by positivity : 0 < 4 * r).trans hR_Ioo.1
    have hRF : R₀F ≤ R := by
      have : R₀F ≤ r := (le_max_left R₀F _).trans hr
      linarith [hR_Ioo.1]
    have hRG : R₀G ≤ R := by
      have : R₀G ≤ r := ((le_max_left R₀G 1).trans (le_max_right R₀F _)).trans hr
      linarith [hR_Ioo.1]
    have hFan_cb : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) R) := fun z _ ↦ hF.analyticAt z
    have hGan_cb : AnalyticOnNhd ℂ G (Metric.closedBall (0 : ℂ) R) := fun z _ ↦ hG.analyticAt z
    have hdiv_cb :
        MeromorphicOn.divisor F (Metric.closedBall (0 : ℂ) R) =
          MeromorphicOn.divisor G (Metric.closedBall (0 : ℂ) R) := by
      ext a
      by_cases ha : a ∈ Metric.closedBall (0 : ℂ) R
      · rw [MeromorphicOn.divisor_apply hFan_cb.meromorphicOn ha,
          ← MeromorphicOn.divisor_apply hFan.meromorphicOn (Set.mem_univ a),
          hdiv_univ,
          MeromorphicOn.divisor_apply hGan.meromorphicOn (Set.mem_univ a),
          ← MeromorphicOn.divisor_apply hGan_cb.meromorphicOn ha]
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ ha]
    have hG_sph_cb : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
        MeromorphicOn.divisor G (Metric.closedBall (0 : ℂ) R) ζ = 0 := by
      intro ζ hζ
      rw [MeromorphicOn.divisor_apply hGan_cb.meromorphicOn (Metric.sphere_subset_closedBall hζ),
        ← MeromorphicOn.divisor_apply hGan.meromorphicOn (Set.mem_univ ζ)]
      exact hR_sph ζ hζ
    have hF_sph_cb : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
        MeromorphicOn.divisor F (Metric.closedBall (0 : ℂ) R) ζ = 0 := by
      intro ζ hζ
      rw [hdiv_cb]
      exact hG_sph_cb ζ hζ
    -- Bound `(Q w).re` first at points `w ∈ ball 0 (2 * r)` where `G w ≠ 0`.
    have hQ_re_ne_zero :
        ∀ w ∈ Metric.ball (0 : ℂ) (2 * r), G w ≠ 0 → (Q w).re ≤ K * r ^ p := by
      intro w hw hGw
      have hwR : w ∈ Metric.ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff] at hw ⊢
        linarith [hR_Ioo.1]
      have hFw : F w ≠ 0 := by
        rw [hFG_eq w]
        exact mul_ne_zero hGw (Complex.exp_ne_zero (Q w))
      have hQ_re_log : (Q w).re = Real.log ‖F w‖ - Real.log ‖G w‖ := by
        rw [hFG_eq w, norm_mul, Complex.norm_exp,
          Real.log_mul (norm_ne_zero_iff.mpr hGw) (Real.exp_ne_zero _), Real.log_exp]
        ring
      have hpjF := ValueDistribution.poisson_jensen_formula hR_pos hFan_cb.meromorphicOn
        (fun u _ ↦ hF_ntop u) hF_sph_cb hwR (hF.analyticAt w) hFw
      have hpjG := ValueDistribution.poisson_jensen_formula hR_pos hGan_cb.meromorphicOn
        (fun u _ ↦ hG_ntop u) hG_sph_cb hwR (hG.analyticAt w) hGw
      rw [hdiv_cb] at hpjF
      have hQ_re_pj : (Q w).re =
          TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖F ζ‖) 0 R w -
            TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖G ζ‖) 0 R w := by
        linarith [hQ_re_log, hpjF, hpjG]
      have hIntF : CircleIntegrable (fun ζ ↦ Real.log ‖F ζ‖) 0 R :=
        (hFan.mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
      have hIntG : CircleIntegrable (fun ζ ↦ Real.log ‖G ζ‖) 0 R :=
        (hGan.mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
      have hbF := abs_planarPoissonIntegral_le_four_mul_circleAverage_abs hr_pos hR_Ioo.1 hIntF hw
      have hbG := abs_planarPoissonIntegral_le_four_mul_circleAverage_abs hr_pos hR_Ioo.1 hIntG hw
      have hRp_le : R ^ p ≤ 5 ^ p * r ^ p := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hr_pos.le]
        exact Real.rpow_le_rpow hR_pos.le hR_Ioo.2.le hp0.le
      calc (Q w).re
          ≤ |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖F ζ‖) 0 R w| +
              |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖G ζ‖) 0 R w| := by
            rw [hQ_re_pj]
            exact (le_abs_self _).trans (abs_sub _ _)
        _ ≤ 4 * circleAverage (fun ζ ↦ |Real.log ‖F ζ‖|) 0 R +
              4 * circleAverage (fun ζ ↦ |Real.log ‖G ζ‖|) 0 R := add_le_add hbF hbG
        _ ≤ 4 * (CF * R ^ p) + 4 * (CG * R ^ p) := by
            gcongr
            · exact hCF_avg R hRF
            · exact hCG_avg R hRG
        _ = 4 * (CF + CG) * R ^ p := by ring
        _ ≤ 4 * (CF + CG) * (5 ^ p * r ^ p) :=
            mul_le_mul_of_nonneg_left hRp_le (by positivity)
        _ = K * r ^ p := by dsimp [K]; ring
    -- Extend across isolated zeros of `G` by continuity of `w ↦ (Q w).re`.
    intro w₀ hw₀
    have hev_ne : ∀ᶠ w in 𝓝[≠] w₀, G w ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hG.analyticAt w₀).meromorphicAt).mp
        (hG_ntop w₀)
    have hev_ball : ∀ᶠ w in 𝓝[≠] w₀, w ∈ Metric.ball (0 : ℂ) (2 * r) :=
      eventually_nhdsWithin_of_eventually_nhds (Metric.isOpen_ball.mem_nhds hw₀)
    have hev_le : ∀ᶠ w in 𝓝[≠] w₀, (Q w).re ≤ K * r ^ p := by
      filter_upwards [hev_ball, hev_ne] with w hw hGw
      exact hQ_re_ne_zero w hw hGw
    have htend : Tendsto (fun w ↦ (Q w).re) (𝓝[≠] w₀) (𝓝 (Q w₀).re) :=
      ((Complex.continuous_re.comp hQ.continuous).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    exact le_of_tendsto htend hev_le
  -- Step 5: Deduce `Q = P.eval` with `P.natDegree ≤ n` via Borel–Carathéodory and Liouville.
  obtain ⟨P, hP_deg, hQP⟩ :=
    exists_polynomial_of_re_le_rpow hQ hp0 hpn hK_pos hr₀1 hQ_re_bound
  refine ⟨P, hP_deg, fun z ↦ ?_⟩
  rw [hFG_eq z, congrFun hQP z, mul_comm]

/-- **Hadamard Quotient Factorization at Natural-Number Growth Order**: if `F, G : ℂ → ℂ` are
nonzero entire functions of growth order at most `n : ℕ` with identical vanishing multiplicity at
every point `z : ℂ`, then `F z = Complex.exp (P.eval z) * G z` for a complex polynomial `P` of
degree at most `n`. -/
theorem exists_polynomial_cexp_mul_of_orderLE_nat {F G : ℂ → ℂ} {n : ℕ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hoF : TauCeti.OrderLE F n) (hoG : TauCeti.OrderLE G n)
    (hmult : ∀ z : ℂ, analyticOrderNatAt F z = analyticOrderNatAt G z) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧
      ∀ z : ℂ, F z = Complex.exp (P.eval z) * G z := by
  obtain ⟨P, hP_deg, hP_eq⟩ := exists_polynomial_cexp_mul_of_orderLE
    (Nat.cast_nonneg n) hF hG hF0 hG0 hoF hoG hmult
  rw [Nat.floor_natCast] at hP_deg
  exact ⟨P, hP_deg, hP_eq⟩

/-- **Finite-Order Hadamard Quotient Factorization**: if `F, G : ℂ → ℂ` are nonzero entire
functions of finite growth order with identical vanishing multiplicity at every point `z : ℂ`,
then there exists a polynomial `P : Polynomial ℂ` such that `F z = Complex.exp (P.eval z) * G z`
for all `z : ℂ`. -/
theorem exists_polynomial_cexp_mul_of_isFiniteOrder {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hoF : TauCeti.IsFiniteOrder F) (hoG : TauCeti.IsFiniteOrder G)
    (hmult : ∀ z : ℂ, analyticOrderNatAt F z = analyticOrderNatAt G z) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, F z = Complex.exp (P.eval z) * G z := by
  obtain ⟨A₁, hA₁0, hoF₁⟩ := hoF.exists_nonneg
  obtain ⟨A₂, _, hoG₂⟩ := hoG.exists_nonneg
  obtain ⟨P, _, hP⟩ := exists_polynomial_cexp_mul_of_orderLE
    (hA₁0.trans (le_max_left A₁ A₂)) hF hG hF0 hG0
    (hoF₁.mono (le_max_left A₁ A₂)) (hoG₂.mono (le_max_right A₁ A₂)) hmult
  exact ⟨P, hP⟩

/-- **Order-Two Hadamard Quotient Factorization (Polynomial Form)**: if `F, G : ℂ → ℂ` are nonzero
entire functions of growth order at most `2` with identical vanishing multiplicity at every point
`z : ℂ`, then there exists a polynomial `P : Polynomial ℂ` with `P.natDegree ≤ 2` such that
`F z = Complex.exp (P.eval z) * G z` for all `z : ℂ`. -/
theorem exists_polynomial_cexp_mul_of_orderLE_two {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hoF : TauCeti.OrderLE F 2) (hoG : TauCeti.OrderLE G 2)
    (hmult : ∀ z : ℂ, analyticOrderNatAt F z = analyticOrderNatAt G z) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 2 ∧
      ∀ z : ℂ, F z = Complex.exp (P.eval z) * G z := by
  simpa using exists_polynomial_cexp_mul_of_orderLE_nat (n := 2) hF hG hF0 hG0 hoF hoG hmult

/-- **Order-Two Hadamard Quotient Factorization (Explicit Quadratic Form)**: if `F, G : ℂ → ℂ` are
nonzero entire functions of growth order at most `2` with identical vanishing multiplicity at
every point `z : ℂ`, then there exist `q₀ q₁ q₂ : ℂ` such that
`F z = Complex.exp (q₀ + q₁ * z + q₂ * z ^ 2) * G z` for all `z : ℂ`. -/
theorem exists_quadratic_cexp_mul_of_orderLE_two {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hoF : TauCeti.OrderLE F 2) (hoG : TauCeti.OrderLE G 2)
    (hmult : ∀ z : ℂ, analyticOrderNatAt F z = analyticOrderNatAt G z) :
    ∃ q₀ q₁ q₂ : ℂ, ∀ z : ℂ, F z = Complex.exp (q₀ + q₁ * z + q₂ * z ^ 2) * G z := by
  obtain ⟨P, hP_deg, hP_eq⟩ :=
    exists_polynomial_cexp_mul_of_orderLE_two hF hG hF0 hG0 hoF hoG hmult
  refine ⟨P.coeff 0, P.coeff 1, P.coeff 2, fun z ↦ ?_⟩
  rw [hP_eq z, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, mul_one, pow_one]

/-! ### 4. Non-vacuity and sharpness witnesses -/

/-- The complex sine `Complex.sin` has growth order at most `1`. -/
theorem orderLE_sin_one : TauCeti.OrderLE Complex.sin 1 := by
  rw [show Complex.sin = fun z : ℂ ↦
      (Complex.I / 2) * (Complex.exp (-Complex.I * z) - Complex.exp (Complex.I * z)) by
    ext z
    rw [Complex.sin, show -z * Complex.I = -Complex.I * z by ring,
      show z * Complex.I = Complex.I * z by ring]
    ring]
  exact ((TauCeti.orderLE_cexp_mul (-Complex.I)).sub
    (TauCeti.orderLE_cexp_mul Complex.I)).const_mul (Complex.I / 2)

/-- Positive witness growth bound: `z ↦ Complex.exp (z ^ 2) * Complex.sin z` has growth order at
most `2`. -/
theorem orderLE_cexp_sq_mul_sin_two :
    TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (z ^ 2) * Complex.sin z) 2 := by
  have hexp : TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (z ^ 2)) 2 := by simp
  exact hexp.mul (orderLE_sin_one.mono (by norm_num))

/-- The zero locus `{z : ℂ | Complex.sin z = 0}` is infinite (containing `π ℤ`). -/
theorem infinite_zeros_sin : {z : ℂ | Complex.sin z = 0}.Infinite := by
  let ι : ℤ → ℂ := fun k ↦ ((k * Real.pi : ℝ) : ℂ)
  have hinj : Function.Injective ι := by
    intro k₁ k₂ h
    have hreal : (k₁ : ℝ) * Real.pi = (k₂ : ℝ) * Real.pi := Complex.ofReal_injective h
    exact Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hreal)
  have hsub : Set.range ι ⊆ {z : ℂ | Complex.sin z = 0} := by
    rintro _ ⟨k, rfl⟩
    change Complex.sin ((k * Real.pi : ℝ) : ℂ) = 0
    rw [← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
  exact (Set.infinite_range_of_injective hinj).mono hsub

/-- Positive witness zero-locus check: `{z : ℂ | Complex.exp (z ^ 2) * Complex.sin z = 0}` is
infinite. -/
theorem infinite_zeros_cexp_sq_mul_sin :
    {z : ℂ | Complex.exp (z ^ 2) * Complex.sin z = 0}.Infinite := by
  have heq : {z : ℂ | Complex.exp (z ^ 2) * Complex.sin z = 0} =
      {z : ℂ | Complex.sin z = 0} := by
    ext z
    simp [Complex.exp_ne_zero]
  rw [heq]
  exact infinite_zeros_sin

/-- Positive witness multiplicity check: `z ↦ Complex.exp (z ^ 2) * Complex.sin z` and
`Complex.sin` have identical `analyticOrderNatAt` at every point `z : ℂ`, while neither function
is identically zero. -/
theorem analyticOrderNatAt_cexp_sq_mul_sin :
    (fun z : ℂ ↦ Complex.exp (z ^ 2) * Complex.sin z) ≠ 0 ∧
      Complex.sin ≠ 0 ∧
      ∀ z : ℂ, analyticOrderNatAt (fun w : ℂ ↦ Complex.exp (w ^ 2) * Complex.sin w) z =
        analyticOrderNatAt Complex.sin z := by
  have hsin_ne : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two]
    exact one_ne_zero
  refine ⟨fun h ↦ mul_ne_zero (Complex.exp_ne_zero _) hsin_ne (congrFun h _),
    fun h ↦ hsin_ne (congrFun h _),
    fun z ↦ analyticOrderNatAt_cexp_mul (differentiable_pow 2) Complex.differentiable_sin z⟩

/-- Sharpness witness multiplicity check: the entire zero-free functions
`z ↦ Complex.exp (Complex.exp z)` and `z ↦ (1 : ℂ)` are both nonzero and have equal
`analyticOrderNatAt` (`= 0`) at every point `z : ℂ`. -/
theorem analyticOrderNatAt_cexp_cexp_eq_const_one (z : ℂ) :
    analyticOrderNatAt (fun w : ℂ ↦ Complex.exp (Complex.exp w)) z =
      analyticOrderNatAt (fun _ : ℂ ↦ (1 : ℂ)) z := by
  have hf : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (Complex.exp w)) z :=
    (Complex.differentiable_exp.comp Complex.differentiable_exp).analyticAt z
  have hg : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) z := analyticAt_const
  rw [analyticOrderNatAt, analyticOrderNatAt,
    hf.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _),
    hg.analyticOrderAt_eq_zero.mpr one_ne_zero]

/-- **Sharpness of the Finite-Order Hypothesis**: although `F z = Complex.exp (Complex.exp z)`
and `G z = 1` are nonzero entire functions with identical `analyticOrderNatAt` everywhere on `ℂ`,
there does not exist any polynomial `P : Polynomial ℂ` such that
`F z = Complex.exp (P.eval z) * G z` for all `z : ℂ`. -/
theorem not_exists_polynomial_cexp_mul_cexp_cexp :
    ¬ ∃ P : Polynomial ℂ, ∀ z : ℂ,
      Complex.exp (Complex.exp z) = Complex.exp (P.eval z) * (1 : ℂ) := by
  rintro ⟨P, hP⟩
  have heq : (fun z : ℂ ↦ Complex.exp (Complex.exp z)) =
      fun z : ℂ ↦ Complex.exp (P.eval z) := by
    ext z
    simpa using hP z
  exact TauCeti.not_isFiniteOrder_cexp_cexp (heq ▸ isFiniteOrder_cexp_polynomial_eval P)

end Complex
