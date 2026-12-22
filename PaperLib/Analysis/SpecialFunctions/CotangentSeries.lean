/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.MittagLeffler
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Complex Cotangent Laurent Series and Finite Trigonometric Power Sums

This module develops the Laurent and Taylor power series of the complex and real cotangent
functions on $|z| < \pi$ in terms of Bernoulli numbers (on top of the regularized symbol
`Complex.mulCot` from `PaperLib.NumericalAnalysis.Approximation.PadeCotangent.MittagLeffler`),
together with exact closed-form evaluations for finite sine and cotangent power sums at $n$-th
roots of unity.

## Main declarations

* `Complex.mulCotCoeff`, `Complex.mulCotCoeff_def`, `Complex.mulCotCoeff_two_mul`,
  `Complex.mulCotCoeff_two_mul_add_one`, `Complex.hasSum_mulCot`,
  `Complex.hasFPowerSeriesOnBall_mulCot`, `Complex.analyticAt_mulCot`,
  `Complex.analyticOnNhd_mulCot_ball`, `Complex.mulCot_sub_partialSum_isBigO`,
  `Complex.hasSum_cot`: Bernoulli power series of $z \cot z$, disk analyticity on $|z| < \pi$,
  truncated Taylor error bounds, and the Laurent series of $\cot z$.
* `Real.hasSum_mul_cot`, `Real.hasSum_cot`, `Real.cot_sub_partialSum_isBigO`:
  real Bernoulli series of $x \cot x$ and $\cot x$ on $0 < |x| < \pi$ and asymptotic error bounds
  at $0$.
* `Real.sum_Ico_sin_pow_two_mul_add_one`, `Real.sum_Ico_sin_pow_two_mul`,
  `Real.sum_Ico_sin_pow_two_mul_of_lt`: exact formulas for
  $\sum_{k=1}^{n-1} \sin^{2m+1}(\pi k / n)$ and $\sum_{k=1}^{n-1} \sin^{2m}(\pi k / n)$.
* `Real.sum_Ico_cot_sq`, `Real.sum_Ico_inv_sin_sq`, `Real.sum_Ico_cot_pow_four`,
  `Real.sum_Ico_inv_sin_pow_four`: exact polynomial formulas for
  $\sum_{k=1}^{n-1} \cot^2(\pi k / n)$, $\sum_{k=1}^{n-1} \sin^{-2}(\pi k / n)$,
  $\sum_{k=1}^{n-1} \cot^4(\pi k / n)$, and $\sum_{k=1}^{n-1} \sin^{-4}(\pi k / n)$.
* `Real.sum_Ico_sin_pow_zero_ne`, `Real.sum_Ico_inv_sin_sq_three`,
  `Real.sum_Ico_inv_sin_pow_four_three`: hypothesis-sharpness and non-tautological benchmarks.

## References

* Anders Karlsson, Massimiliano Pallich, *Volumes of spheres and special values of zeta
  functions of $\mathbb{Z}$ and $\mathbb{Z}/n\mathbb{Z}$*, arXiv:2209.03590 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped BigOperators Nat Topology Real ENNReal NNReal

namespace Complex

/-! ### 1. Bernoulli Laurent and Taylor series of cotangent -/

/-- Taylor coefficients of `Complex.mulCot z = z * cot z` around `z = 0`. -/
noncomputable def mulCotCoeff (n : ℕ) : ℂ :=
  if Even n then (-1 : ℂ) ^ (n / 2) * (2 : ℂ) ^ n * (bernoulli n : ℂ) / (n ! : ℂ) else 0

/-- Definitional unfolding of `Complex.mulCotCoeff`. -/
theorem mulCotCoeff_def (n : ℕ) :
    mulCotCoeff n =
      if Even n then (-1 : ℂ) ^ (n / 2) * (2 : ℂ) ^ n * (bernoulli n : ℂ) / (n ! : ℂ) else 0 :=
  rfl

@[simp]
theorem mulCotCoeff_two_mul (k : ℕ) :
    mulCotCoeff (2 * k) =
      (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) * (bernoulli (2 * k) : ℂ) / ((2 * k)! : ℂ) := by
  simp [mulCotCoeff_def, Nat.mul_div_right k zero_lt_two]

@[simp]
theorem mulCotCoeff_two_mul_add_one (k : ℕ) : mulCotCoeff (2 * k + 1) = 0 := by
  simp [mulCotCoeff_def]

private lemma div_pi_mem_integerComplement {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) :
    z / (Real.pi : ℂ) ∈ integerComplement := by
  rw [mem_integerComplement_iff]
  rintro ⟨m, hm⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Int.cast_zero, eq_comm, div_eq_zero_iff] at hm
    rcases hm with rfl | hpi
    · exact hz0 rfl
    · exact Real.pi_ne_zero (ofReal_eq_zero.mp hpi)
  · have hnorm : (1 : ℝ) ≤ ‖z / (Real.pi : ℂ)‖ := by
      rw [← hm, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hm0
    have hlt : ‖z / (Real.pi : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        div_lt_one Real.pi_pos]
      exact hz
    linarith

private lemma cotTerm_mul_identity {x : ℂ} (hx : ‖x‖ < 1) (m : ℕ) :
    x * (1 / (x - ((m : ℂ) + 1)) + 1 / (x + ((m : ℂ) + 1))) =
      (-2 : ℂ) * (x / ((m : ℂ) + 1)) ^ 2 / (1 - (x / ((m : ℂ) + 1)) ^ 2) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmC : (m : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (m : ℝ) + 1 ≠ 0 by linarith)
  have hnorm_lt : ‖x‖ < ‖(m : ℂ) + 1‖ := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast
    linarith
  have hsub : x - ((m : ℂ) + 1) ≠ 0 := fun h ↦ by
    have : x = (m : ℂ) + 1 := sub_eq_zero.mp h
    rw [this] at hnorm_lt
    exact lt_irrefl _ hnorm_lt
  have hadd : x + ((m : ℂ) + 1) ≠ 0 := fun h ↦ by
    have : x = -((m : ℂ) + 1) := eq_neg_of_add_eq_zero_left h
    rw [this, norm_neg] at hnorm_lt
    exact lt_irrefl _ hnorm_lt
  have h1m : 1 - (x / ((m : ℂ) + 1)) ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have hnorm := congrArg norm h.symm
    rw [norm_pow, norm_div, norm_one] at hnorm
    have hq_nn : 0 ≤ ‖x‖ / ‖(m : ℂ) + 1‖ := div_nonneg (norm_nonneg x) (norm_nonneg _)
    have hq : ‖x‖ / ‖(m : ℂ) + 1‖ < 1 := (div_lt_one (by linarith [norm_nonneg x])).2 hnorm_lt
    have hq2 : (‖x‖ / ‖(m : ℂ) + 1‖) ^ 2 < 1 := by nlinarith
    linarith
  rw [div_pow, one_sub_div (pow_ne_zero 2 hmC), div_div_eq_mul_div,
    one_div_add_one_div hsub hadd]
  have hden : ((m : ℂ) + 1) ^ 2 - x ^ 2 = -((x - ((m : ℂ) + 1)) * (x + ((m : ℂ) + 1))) := by
    ring
  rw [hden]
  field_simp [hmC, hsub, hadd]
  ring

private lemma hasSum_double_cotGeom {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ (-2 : ℂ) * (x / ((p.1 : ℂ) + 1)) ^ (2 * (p.2 + 1))) := by
  have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hg1 : Summable fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
    have hp := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine (hp.mul_left 2).congr fun m ↦ ?_
    simp [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
  have hg2 : Summable fun k : ℕ ↦ (‖x‖ ^ 2) ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (sq_nonneg _) hx2)
  refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ ↦
      ((2 : ℝ) / ((p.1 : ℝ) + 1) ^ 2) * (‖x‖ ^ 2) ^ (p.2 + 1)) (hg1.mul_of_nonneg hg2
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)) ?_
  rintro ⟨m, k⟩
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm2_ge : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  have hm2_le : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ (2 * (k + 1)) := by
    rw [pow_mul]
    exact le_self_pow₀ hm2_ge (Nat.succ_ne_zero k)
  rw [norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_div,
    show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, mul_div_assoc',
    show ‖x‖ ^ (2 * (k + 1)) = (‖x‖ ^ 2) ^ (k + 1) by rw [pow_mul]]
  dsimp only
  rw [div_mul_eq_mul_div]
  gcongr

private lemma tsum_cotGeom_col {x : ℂ} (k : ℕ) :
    ∑' m : ℕ, (-2 : ℂ) * (x / ((m : ℂ) + 1)) ^ (2 * (k + 1)) =
      mulCotCoeff (2 * (k + 1)) * ((Real.pi : ℂ) * x) ^ (2 * (k + 1)) := by
  have hz := hasSum_zeta_nat (k := k + 1) (Nat.succ_ne_zero k)
  have hzC : HasSum (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) ^ (2 * (k + 1))))
      ((-1 : ℂ) ^ (k + 2) * (2 : ℂ) ^ (2 * (k + 1) - 1) * (Real.pi : ℂ) ^ (2 * (k + 1)) *
        (bernoulli (2 * (k + 1)) : ℂ) / ((2 * (k + 1))! : ℂ)) := by
    have hs := (Complex.ofRealCLM.hasSum hz)
    refine hs.congr_fun (fun n ↦ ?_) |>.trans_eq ?_
    · simp [Complex.ofRealCLM_apply]
    · simp only [Complex.ofRealCLM_apply]
      push_cast
      rfl
  have hzeta_eval :
      ∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + 1) ^ (2 * (k + 1)) =
        (-1 : ℂ) ^ (k + 2) * (2 : ℂ) ^ (2 * (k + 1) - 1) * (Real.pi : ℂ) ^ (2 * (k + 1)) *
          (bernoulli (2 * (k + 1)) : ℂ) / ((2 * (k + 1))! : ℂ) := by
    have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ (2 * (k + 1)) = 0 := by
      rw [Nat.cast_zero, zero_pow (by omega : 2 * (k + 1) ≠ 0), div_zero]
    rw [← hzC.tsum_eq, hzC.summable.tsum_eq_zero_add, h0, zero_add]
    refine tsum_congr fun m ↦ ?_
    push_cast
    rfl
  have hfac : (fun m : ℕ ↦ (-2 : ℂ) * (x / ((m : ℂ) + 1)) ^ (2 * (k + 1))) =
      fun m : ℕ ↦ ((-2 : ℂ) * x ^ (2 * (k + 1))) * (1 / ((m : ℂ) + 1) ^ (2 * (k + 1))) := by
    ext m
    rw [div_pow]
    ring
  rw [hfac, tsum_mul_left, hzeta_eval, mulCotCoeff_two_mul]
  have hpow2 : (2 : ℂ) ^ (2 * (k + 1)) = 2 * (2 : ℂ) ^ (2 * (k + 1) - 1) := by
    rw [← pow_succ']
    congr 1
  rw [hpow2, mul_pow]
  have hneg : (-1 : ℂ) ^ (k + 2) = -(-1 : ℂ) ^ (k + 1) := by
    rw [pow_succ']
    ring
  rw [hneg]
  ring

/-- **Bernoulli series expansion of `Complex.mulCot`**: on the open disk `‖z‖ < π`,
`∑' n, mulCotCoeff (2 * n) * z ^ (2 * n) = Complex.mulCot z`. -/
theorem hasSum_mulCot {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ mulCotCoeff (2 * n) * z ^ (2 * n)) (mulCot z) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [mulCot_zero]
    have h0 : mulCotCoeff (2 * 0) * (0 : ℂ) ^ (2 * 0) = 1 := by
      simp [mulCotCoeff_def, bernoulli_zero]
    rw [← h0]
    exact hasSum_single (0 : ℕ) fun n hn ↦ by rw [zero_pow (by omega : 2 * n ≠ 0), mul_zero]
  rw [mulCot_of_ne_zero hz0]
  set x : ℂ := z / (Real.pi : ℂ) with hx_def
  have hx_norm : ‖x‖ < 1 := by
    rw [hx_def, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      div_lt_one Real.pi_pos]
    exact hz
  have hx_mem : x ∈ integerComplement := div_pi_mem_integerComplement hz0 hz
  have hpiC : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hxcot : x * ((Real.pi : ℂ) * cot ((Real.pi : ℂ) * x) - 1 / x) = z * cot z - 1 := by
    have hx0 : x ≠ 0 := div_ne_zero hz0 hpiC
    simp only [hx_def]
    field_simp [hpiC, hx0]
  have hsum_m : HasSum (fun m : ℕ ↦ (-2 : ℂ) * (x / ((m : ℂ) + 1)) ^ 2 /
      (1 - (x / ((m : ℂ) + 1)) ^ 2)) (z * cot z - 1) := by
    have hs := (summable_cotTerm hx_mem).hasSum.mul_left x
    rw [← cot_series_rep' hx_mem, hxcot] at hs
    refine hs.congr_fun fun m ↦ ?_
    exact (cotTerm_mul_identity hx_norm m).symm
  let F : ℕ → ℕ → ℂ := fun m k ↦ (-2 : ℂ) * (x / ((m : ℂ) + 1)) ^ (2 * (k + 1))
  have hf_sum : Summable (Function.uncurry F) := hasSum_double_cotGeom hx_norm
  have hinner_m (m : ℕ) : HasSum (F m)
      ((-2 : ℂ) * (x / ((m : ℂ) + 1)) ^ 2 / (1 - (x / ((m : ℂ) + 1)) ^ 2)) := by
    have hwm : ‖(x / ((m : ℂ) + 1)) ^ 2‖ < 1 := by
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [norm_pow, norm_div, show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hq_nn : 0 ≤ ‖x‖ / ((m : ℝ) + 1) := div_nonneg (norm_nonneg x) (by positivity)
      have hdiv : ‖x‖ / ((m : ℝ) + 1) ≤ ‖x‖ := div_le_self (norm_nonneg x) hm_ge
      have : ‖x‖ / ((m : ℝ) + 1) < 1 := lt_of_le_of_lt hdiv hx_norm
      nlinarith
    have hg := ((hasSum_geometric_of_norm_lt_one hwm).mul_left
      ((-2 : ℂ) * (x / ((m : ℂ) + 1)) ^ 2))
    refine hg.congr_fun (fun k ↦ ?_) |>.trans_eq ?_
    · simp only [F, pow_mul, mul_assoc, pow_succ']
    · rw [← div_eq_mul_inv]
  have hcomm : ∑' k : ℕ, ∑' m : ℕ, F m k = z * cot z - 1 := by
    rw [hf_sum.tsum_comm]
    have hm_tsum : (fun m : ℕ ↦ ∑' k : ℕ, F m k) = fun m : ℕ ↦
        (-2 : ℂ) * (x / ((m : ℂ) + 1)) ^ 2 / (1 - (x / ((m : ℂ) + 1)) ^ 2) :=
      funext fun m ↦ (hinner_m m).tsum_eq
    rw [hm_tsum, hsum_m.tsum_eq]
  have hcol_summable : Summable fun k : ℕ ↦ ∑' m : ℕ, F m k :=
    (hf_sum.prod_symm).prod
  have hcol : HasSum (fun k : ℕ ↦ mulCotCoeff (2 * (k + 1)) * z ^ (2 * (k + 1)))
      (z * cot z - 1) := by
    have heq : (fun k : ℕ ↦ ∑' m : ℕ, F m k) =
        fun k : ℕ ↦ mulCotCoeff (2 * (k + 1)) * z ^ (2 * (k + 1)) := by
      ext k
      rw [tsum_cotGeom_col (x := x) k, hx_def, mul_div_cancel₀ _ hpiC]
    rw [← heq, ← hcomm]
    exact hcol_summable.hasSum
  refine (hasSum_nat_add_iff' (f := fun n : ℕ ↦ mulCotCoeff (2 * n) * z ^ (2 * n)) 1).mp ?_
  rw [Finset.sum_range_one]
  have h0 : mulCotCoeff (2 * 0) * z ^ (2 * 0) = 1 := by
    simp [mulCotCoeff_def, bernoulli_zero]
  rw [h0]
  exact hcol

private lemma hasSum_mulCotCoeff_ball {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun m : ℕ ↦ mulCotCoeff m * z ^ m) (mulCot z) := by
  have hev : HasSum ((fun m : ℕ ↦ mulCotCoeff m * z ^ m) ∘ (fun k : ℕ ↦ 2 * k)) (mulCot z) :=
    hasSum_mulCot hz
  refine (Function.Injective.hasSum_iff (g := fun k : ℕ ↦ 2 * k)
    (fun a b hab ↦ by dsimp at hab; omega) ?_).mp hev
  intro m hm
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact (hm ⟨k, by dsimp; omega⟩).elim
  · simp

/-- Power-series representation of `Complex.mulCot` on `Metric.ball (0 : ℂ) Real.pi` with
Taylor coefficients `Complex.mulCotCoeff`. -/
theorem hasFPowerSeriesOnBall_mulCot :
    HasFPowerSeriesOnBall mulCot (FormalMultilinearSeries.ofScalars ℂ mulCotCoeff) 0
      (ENNReal.ofReal Real.pi) := by
  let p := FormalMultilinearSeries.ofScalars ℂ mulCotCoeff
  have hrad : ENNReal.ofReal Real.pi ≤ p.radius := by
    refine le_of_forall_lt fun x hx ↦ ?_
    lift x to ℝ≥0 using hx.ne_top
    have hr_lt : (x : ℝ) < Real.pi := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff Real.pi_pos] at hx
    set r'' : ℝ := (2 * (x : ℝ) + Real.pi) / 3 with hr''_def
    set r' : ℝ := ((x : ℝ) + 2 * Real.pi) / 3 with hr'_def
    have hr''_pos : 0 < r'' := by rw [hr''_def]; linarith [x.coe_nonneg, Real.pi_pos]
    have hr'_pos : 0 < r' := by rw [hr'_def]; linarith [x.coe_nonneg, Real.pi_pos]
    have hr'_lt : r' < Real.pi := by rw [hr'_def]; linarith
    have hx_lt_r'' : (x : ℝ) < r'' := by rw [hr''_def]; linarith
    have hr''_lt_r' : r'' < r' := by rw [hr''_def, hr'_def]; linarith
    let r''_nn : ℝ≥0 := ⟨r'', hr''_pos.le⟩
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp
        (show (x : ℝ) < (r''_nn : ℝ) from hx_lt_r'')))
      (FormalMultilinearSeries.le_radius_of_summable_norm (r := r''_nn) p ?_)
    have hs_all : Summable fun m : ℕ ↦ mulCotCoeff m * (r' : ℂ) ^ m :=
      (hasSum_mulCotCoeff_ball
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]; exact hr'_lt)).summable
    have htend : Tendsto (fun m : ℕ ↦ ‖mulCotCoeff m * (r' : ℂ) ^ m‖) atTop (𝓝 0) :=
      norm_zero (E := ℂ) ▸ (Nat.cofinite_eq_atTop ▸ hs_all.tendsto_cofinite_zero).norm
    obtain ⟨C, hC⟩ := htend.bddAbove_range
    have hq_nn : 0 ≤ r'' / r' := div_nonneg hr''_pos.le hr'_pos.le
    have hq_lt : r'' / r' < 1 := (div_lt_one hr'_pos).2 hr''_lt_r'
    refine ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left (max C 0)).of_nonneg_of_le
      (fun m ↦ by positivity) (fun m ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hterm_le : ‖mulCotCoeff m * (r' : ℂ) ^ m‖ ≤ max C 0 :=
      (hC (Set.mem_range_self m)).trans (le_max_left C 0)
    have hdiv : r'' ^ m = r' ^ m * (r'' / r') ^ m := by
      rw [← mul_pow, mul_div_cancel₀ _ hr'_pos.ne']
    have hmul : ‖mulCotCoeff m‖ * (r''_nn : ℝ) ^ m =
        ‖mulCotCoeff m * (r' : ℂ) ^ m‖ * (r'' / r') ^ m := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le,
        show (r''_nn : ℝ) = r'' from rfl, hdiv]
      ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hterm_le (pow_nonneg hq_nn m)
  refine ⟨hrad, ENNReal.ofReal_pos.mpr Real.pi_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : ‖y‖ < Real.pi := by
    have hnn : (‖y‖₊ : ℝ≥0∞) < ENNReal.ofReal Real.pi := by
      simpa [Metric.mem_eball, edist_zero_right] using hy
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff Real.pi_pos] at hnn
  refine (hasSum_mulCotCoeff_ball hy_lt).congr_fun fun m ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Analyticity of `Complex.mulCot` at every point in `‖z‖ < π`. -/
theorem analyticAt_mulCot {z : ℂ} (hz : ‖z‖ < Real.pi) : AnalyticAt ℂ mulCot z := by
  refine hasFPowerSeriesOnBall_mulCot.analyticOnNhd z ?_
  simpa [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff Real.pi_pos] using hz

/-- Open-disk analyticity of `Complex.mulCot` on `Metric.ball 0 Real.pi`. -/
theorem analyticOnNhd_mulCot_ball : AnalyticOnNhd ℂ mulCot (Metric.ball 0 Real.pi) :=
  fun _ hz ↦ analyticAt_mulCot (by simpa [Metric.mem_ball] using hz)

private lemma partialSum_mulCotCoeff_two_mul (M : ℕ) (z : ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ mulCotCoeff).partialSum (2 * M) z =
      ∑ n ∈ Finset.range M, mulCotCoeff (2 * n) * z ^ (2 * n) := by
  induction M with
  | zero => simp [FormalMultilinearSeries.partialSum]
  | succ M ih =>
    rw [mul_add, mul_one, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      Finset.sum_range_succ, ← FormalMultilinearSeries.partialSum, ih, Finset.sum_range_succ]
    simp only [mulCotCoeff_two_mul_add_one, smul_eq_mul,
      FormalMultilinearSeries.ofScalars_apply_eq]
    ring

/-- Truncated Taylor remainder bound for `Complex.mulCot` at `0`: subtracting the first `M`
even Bernoulli terms leaves `O(‖z‖ ^ (2 * M))` as `z → 0`. -/
theorem mulCot_sub_partialSum_isBigO (M : ℕ) :
    (fun z : ℂ ↦ mulCot z - ∑ n ∈ Finset.range M,
        (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) * (bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) *
          z ^ (2 * n)) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ (2 * M) := by
  have hO := hasFPowerSeriesOnBall_mulCot.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (2 * M)
  refine hO.congr' (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [zero_add, partialSum_mulCotCoeff_two_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mulCotCoeff_two_mul]

/-- **Bernoulli Laurent series of `Complex.cot`**: for `z ≠ 0` with `‖z‖ < π`,
`∑' n : ℕ, ((-1)^n * 2^(2n) * B_{2n} / (2n)!) * z^(2n - 1) = cot z`. -/
theorem hasSum_cot {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) * (bernoulli (2 * n) : ℂ) /
        ((2 * n)! : ℂ) * z ^ (2 * (n : ℤ) - 1)) (cot z) := by
  have h := (hasSum_mulCot hz).div_const z
  rw [mulCot_of_ne_zero hz0, mul_div_cancel_left₀ _ hz0] at h
  refine h.congr_fun fun n ↦ ?_
  have hpow : z ^ (2 * (n : ℤ) - 1) = z ^ (2 * n) / z := by
    rw [zpow_sub_one₀ hz0, show (2 * (n : ℤ) : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, div_eq_mul_inv]
  rw [mulCotCoeff_two_mul, hpow, mul_div_assoc']

end Complex

namespace Real

/-- Real Bernoulli power series for `x * Real.cot x` on `0 < |x| < π`. -/
theorem hasSum_mul_cot {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < Real.pi) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) * (bernoulli (2 * n) : ℝ) /
        ((2 * n)! : ℝ) * x ^ (2 * n)) (x * cot x) := by
  have hC := Complex.hasSum_mulCot (z := (x : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx)
  have hre := Complex.reCLM.hasSum hC
  rw [Complex.mulCot_ofReal, Real.mulCot_eq_mul_cot hx0, Complex.reCLM_apply,
    Complex.ofReal_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  rw [Complex.reCLM_apply, Complex.mulCotCoeff_two_mul]
  have hterm : ((-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) * (bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) *
      (x : ℂ) ^ (2 * n)) =
      (((-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) * (bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) *
        x ^ (2 * n) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hterm, Complex.ofReal_re]

/-- **Real Bernoulli Laurent series of `Real.cot`**: for `x ≠ 0` with `|x| < π`,
`∑' n : ℕ, ((-1)^n * 2^(2n) * B_{2n} / (2n)!) * x^(2n - 1) = cot x`. -/
theorem hasSum_cot {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < Real.pi) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) * (bernoulli (2 * n) : ℝ) /
        ((2 * n)! : ℝ) * x ^ (2 * (n : ℤ) - 1)) (cot x) := by
  have h := (hasSum_mul_cot hx0 hx).div_const x
  rw [mul_div_cancel_left₀ _ hx0] at h
  refine h.congr_fun fun n ↦ ?_
  have hpow : x ^ (2 * (n : ℤ) - 1) = x ^ (2 * n) / x := by
    rw [zpow_sub_one₀ hx0, show (2 * (n : ℤ) : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, div_eq_mul_inv]
  rw [hpow, mul_div_assoc']

/-- Asymptotic error bound for truncated Bernoulli Laurent expansions of `Real.cot` as `x → 0`,
`x ≠ 0`: subtracting the first `M` terms yields `O(|x| ^ (2 * M - 1))`. -/
theorem cot_sub_partialSum_isBigO (M : ℕ) :
    (fun x : ℝ ↦ cot x - ∑ n ∈ Finset.range M,
        (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) * (bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) *
          x ^ (2 * (n : ℤ) - 1)) =O[𝓝[≠] 0] fun x : ℝ ↦ |x| ^ (2 * (M : ℤ) - 1) := by
  have htend : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hC := (Complex.mulCot_sub_partialSum_isBigO M).comp_tendsto htend
  obtain ⟨C, hC_bound⟩ := hC.bound
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC_bound, self_mem_nhdsWithin] with x hx_bound (hx0 : x ≠ 0)
  have hdiff : cot x - ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) *
        (bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) * x ^ (2 * (n : ℤ) - 1) =
      x⁻¹ * (Complex.mulCot (x : ℂ) - ∑ n ∈ Finset.range M, (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
        (bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) * (x : ℂ) ^ (2 * n)).re := by
    have hmul : Complex.mulCot (x : ℂ) = ((x * cot x : ℝ) : ℂ) := by
      rw [Complex.mulCot_ofReal, Real.mulCot_eq_mul_cot hx0]
    have hsum_cast : (∑ n ∈ Finset.range M, (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
        (bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) * (x : ℂ) ^ (2 * n)) =
        (((∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) * (bernoulli (2 * n) : ℝ) /
          ((2 * n)! : ℝ) * x ^ (2 * n)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hmul, hsum_cast, ← Complex.ofReal_sub, Complex.ofReal_re, mul_sub,
      inv_mul_cancel_left₀ hx0, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : x ^ (2 * (n : ℤ) - 1) = x⁻¹ * x ^ (2 * n) := by
      rw [zpow_sub_one₀ hx0, show (2 * (n : ℤ) : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, mul_comm]
    rw [hpow, mul_left_comm x⁻¹]
  rw [hdiff, norm_eq_abs, abs_mul, abs_inv]
  have hnorm_rhs : ‖((fun z : ℂ ↦ ‖z‖ ^ (2 * M)) ∘ Complex.ofReal) x‖ = |x| ^ (2 * M) := by
    simp [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) _)]
  calc |x|⁻¹ * |(Complex.mulCot (x : ℂ) - ∑ n ∈ Finset.range M, (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
          (bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) * (x : ℂ) ^ (2 * n)).re|
      ≤ |x|⁻¹ * ‖Complex.mulCot (x : ℂ) - ∑ n ∈ Finset.range M, (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
          (bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) * (x : ℂ) ^ (2 * n)‖ := by
        gcongr
        exact Complex.abs_re_le_norm _
    _ ≤ |x|⁻¹ * (C * (|x| ^ (2 * M))) := by
        gcongr
        simpa [Function.comp_apply, hnorm_rhs] using hx_bound
    _ = C * ‖|x| ^ (2 * (M : ℤ) - 1)‖ := by
        have hx_abs0 : |x| ≠ 0 := abs_ne_zero.mpr hx0
        rw [Real.norm_of_nonneg (zpow_nonneg (abs_nonneg x) _), ← zpow_natCast |x| (2 * M),
          ← mul_assoc, mul_comm |x|⁻¹ C, mul_assoc, ← zpow_neg_one |x|, ← zpow_add₀ hx_abs0]
        congr 2

/-! ### 3. Finite sine power sums at roots of unity -/

private lemma complex_cot_neg_symm (z : ℂ) : Complex.cot (-z) = -Complex.cot z := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cos_neg, Complex.sin_neg, div_neg,
    ← Complex.cot_eq_cos_div_sin]

private lemma complex_cot_ofReal (x : ℝ) : Complex.cot (x : ℂ) = (cot x : ℂ) := by
  rw [Complex.cot_eq_cos_div_sin, cot_eq_cos_div_sin]
  push_cast
  rfl

private lemma complex_cexp_odd_pi_mul_I (r : ℤ) (hr : Odd r) :
    Complex.exp ((r : ℂ) * (Real.pi : ℂ) * Complex.I) = -1 := by
  obtain ⟨k, rfl⟩ := hr
  have harg : (((2 * k + 1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_Ico_cexp_odd_angle {n : ℕ} (hn : 1 ≤ n) {r : ℤ} (hr : Odd r) :
    ∑ k ∈ Finset.Ico 1 n, Complex.exp (Complex.I * ((k : ℂ) * ((Real.pi : ℂ) * r / n))) =
      Complex.I * Complex.cot ((Real.pi : ℂ) * r / (2 * n)) := by
  set u : ℂ := Complex.exp (Complex.I * ((Real.pi : ℂ) * r / n)) with hu_def
  have hpow_n : u ^ n = -1 := by
    rw [hu_def, ← Complex.exp_natCast_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * (Complex.I * ((Real.pi : ℂ) * r / n)) =
        (r : ℂ) * (Real.pi : ℂ) * Complex.I := by
      field_simp [hnC]
    rw [harg]
    exact complex_cexp_odd_pi_mul_I r hr
  have hu_ne_one : u ≠ 1 := by
    intro h
    rw [h, one_pow] at hpow_n
    norm_num at hpow_n
  have hu_sub_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu_ne_one.symm
  have hsum_pow : ∑ k ∈ Finset.Ico 1 n,
      Complex.exp (Complex.I * ((k : ℂ) * ((Real.pi : ℂ) * r / n))) =
      ∑ k ∈ Finset.Ico 1 n, u ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hu_def, ← Complex.exp_natCast_mul]
    ring_nf
  rw [hsum_pow]
  have hgeom : (∑ k ∈ Finset.Ico 1 n, u ^ k) * (u - 1) = -1 - u := by
    rw [Finset.sum_Ico_eq_sub _ hn, sub_mul, geom_sum_mul u n, geom_sum_mul u 1, pow_one, hpow_n]
    ring
  have hcot : Complex.cot ((Real.pi : ℂ) * r / (2 * n)) = (u + 1) / (Complex.I * (1 - u)) := by
    have hcot0 := Complex.cot_eq_exp_ratio ((Real.pi : ℂ) * r / (2 * n))
    have harg : 2 * Complex.I * ((Real.pi : ℂ) * r / (2 * n)) =
        Complex.I * ((Real.pi : ℂ) * r / n) := by ring
    rwa [harg] at hcot0
  have hLHS : ∑ k ∈ Finset.Ico 1 n, u ^ k = (u + 1) / (1 - u) := by
    rw [eq_div_iff hu_sub_ne]
    linear_combination -hgeom
  rw [hLHS, hcot]
  field_simp [Complex.I_ne_zero, hu_sub_ne]

private lemma neg_one_pow_add_two_mul (a b : ℕ) :
    (-1 : ℂ) ^ (a + 2 * b) = (-1 : ℂ) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **Odd-power finite sine sum identity**: for `n ≥ 1` and every `m : ℕ`,
`∑ k ∈ Ico 1 n, sin (π * k / n) ^ (2 * m + 1)` equals `(1 / 4 ^ m)` times
`∑ j ∈ range (m + 1), (-1) ^ (m - j) * C(2m + 1, j) * cot ((2m + 1 - 2j) * π / (2n))`. -/
theorem sum_Ico_sin_pow_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, sin (π * k / n) ^ (2 * m + 1) =
      (1 / (4 : ℝ) ^ m) * ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * ((2 * m + 1).choose j : ℝ) *
          cot (((2 * m + 1 - 2 * (j : ℤ) : ℤ) : ℝ) * π / (2 * n)) := by
  rw [← Complex.ofReal_inj]
  have hLHS : ((∑ k ∈ Finset.Ico 1 n, sin (π * k / n) ^ (2 * m + 1) : ℝ) : ℂ) =
      ∑ k ∈ Finset.Ico 1 n, (Complex.sin ((Real.pi : ℂ) * k / n)) ^ (2 * m + 1) := by
    push_cast
    rfl
  have hsin_pow (k : ℕ) :
      (Complex.sin ((Real.pi : ℂ) * k / n)) ^ (2 * m + 1) =
        ((2 * Complex.I) ^ (2 * m + 1))⁻¹ * ∑ j ∈ Finset.range (2 * m + 2),
          (-1 : ℂ) ^ (2 * m + 1 - j) * ((2 * m + 1).choose j : ℂ) *
            Complex.exp (Complex.I * ((k : ℂ) *
              ((Real.pi : ℂ) * ((2 * (j : ℤ) - (2 * m + 1 : ℤ) : ℤ) : ℂ) / n))) := by
    set θ : ℂ := (Real.pi : ℂ) * k / n
    have hsin_rw : Complex.sin θ =
        (2 * Complex.I)⁻¹ * (Complex.exp (θ * Complex.I) - Complex.exp (-(θ * Complex.I))) := by
      rw [Complex.sin]
      have : (2 * Complex.I)⁻¹ = -Complex.I / 2 := by
        rw [mul_inv, Complex.inv_I]
        ring
      rw [this, neg_mul]
      ring
    rw [hsin_rw, mul_pow, inv_pow, sub_eq_add_neg, add_pow]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow1 : (Complex.exp (θ * Complex.I)) ^ j =
        Complex.exp ((j : ℂ) * (θ * Complex.I)) := by
      rw [← Complex.exp_natCast_mul]
    have hpow2 : (-Complex.exp (-(θ * Complex.I))) ^ (2 * m + 1 - j) =
        (-1 : ℂ) ^ (2 * m + 1 - j) *
          Complex.exp (-(((2 * m + 1 - j : ℕ) : ℂ) * (θ * Complex.I))) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_natCast_mul, mul_neg]
    have hexp : Complex.exp ((j : ℂ) * (θ * Complex.I)) *
        Complex.exp (-(((2 * m + 1 - j : ℕ) : ℂ) * (θ * Complex.I))) =
        Complex.exp (Complex.I * ((k : ℂ) *
          ((Real.pi : ℂ) * ((2 * (j : ℤ) - (2 * m + 1 : ℤ) : ℤ) : ℂ) / n))) := by
      rw [← Complex.exp_add]
      congr 1
      have hcast : ((2 * m + 1 - j : ℕ) : ℂ) = 2 * (m : ℂ) + 1 - (j : ℂ) := by
        rw [Nat.cast_sub hj_le]
        push_cast
        ring
      rw [hcast]
      dsimp only [θ]
      push_cast
      ring
    rw [hpow1, hpow2, ← hexp]
    ring
  rw [hLHS, Finset.sum_congr rfl (fun k _ ↦ hsin_pow k), ← Finset.mul_sum, Finset.sum_comm]
  let term : ℕ → ℂ := fun j ↦
    (1 / (2 : ℂ) ^ (2 * m + 1)) *
      ((-1 : ℂ) ^ (2 * m + 2 - j + m) * ((2 * m + 1).choose j : ℂ) *
        Complex.cot (((2 * m + 1 - 2 * (j : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (2 * n)))
  have hterm_eq (j : ℕ) (hj : j ∈ Finset.range (2 * m + 2)) :
      ((2 * Complex.I) ^ (2 * m + 1))⁻¹ *
        ∑ k ∈ Finset.Ico 1 n, (-1 : ℂ) ^ (2 * m + 1 - j) * ((2 * m + 1).choose j : ℂ) *
          Complex.exp (Complex.I * ((k : ℂ) *
            ((Real.pi : ℂ) * ((2 * (j : ℤ) - (2 * m + 1 : ℤ) : ℤ) : ℂ) / n))) =
        term j := by
    have hj_le : j ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum, sum_Ico_cexp_odd_angle hn ⟨(j : ℤ) - (m : ℤ) - 1, by ring⟩]
    have hpow2I : (2 * Complex.I) ^ (2 * m + 1) =
        (2 : ℂ) ^ (2 * m + 1) * (-1 : ℂ) ^ m * Complex.I := by
      rw [mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
      ring
    have hm_inv : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := by
      rw [inv_eq_iff_eq_inv]
      symm
      rw [inv_eq_one_div, div_eq_iff (pow_ne_zero _ (by norm_num)), ← mul_pow]
      norm_num
    have hcot_sign :
        Complex.cot ((Real.pi : ℂ) * ((2 * (j : ℤ) - (2 * m + 1 : ℤ) : ℤ) : ℂ) / (2 * n)) =
          -Complex.cot (((2 * m + 1 - 2 * (j : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (2 * n)) := by
      have harg : (Real.pi : ℂ) * ((2 * (j : ℤ) - (2 * m + 1 : ℤ) : ℤ) : ℂ) / (2 * n) =
          -(((2 * m + 1 - 2 * (j : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (2 * n)) := by
        push_cast
        ring
      rw [harg, complex_cot_neg_symm]
    have hpow_neg1 : -((-1 : ℂ) ^ (2 * m + 1 - j) * (-1 : ℂ) ^ m) =
        (-1 : ℂ) ^ (2 * m + 2 - j + m) := by
      have hsub : 2 * m + 2 - j + m = (2 * m + 1 - j + m) + 1 := by omega
      rw [hsub, pow_succ, pow_add]
      ring
    rw [hpow2I, mul_inv, mul_inv, hm_inv, hcot_sign]
    dsimp only [term]
    rw [← hpow_neg1]
    field_simp [Complex.I_ne_zero]
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm_eq]
  have hsplit : ∑ j ∈ Finset.range (2 * m + 2), term j =
      (∑ j ∈ Finset.range (m + 1), term j) + ∑ j ∈ Finset.range (m + 1), term (m + 1 + j) := by
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  have hrefl : ∑ j ∈ Finset.range (m + 1), term (m + 1 + j) =
      ∑ j ∈ Finset.range (m + 1), term j := by
    rw [← Finset.sum_range_reflect (fun j ↦ term (m + 1 + j)) (m + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hidx : m + 1 + (m + 1 - 1 - j) = 2 * m + 1 - j := by omega
    rw [hidx]
    simp only [term]
    rw [Nat.choose_symm (by omega : j ≤ 2 * m + 1)]
    have hcot_opp :
        Complex.cot (((2 * m + 1 - 2 * ((2 * m + 1 - j : ℕ) : ℤ) : ℤ) : ℂ) *
          (Real.pi : ℂ) / (2 * n)) =
          -Complex.cot (((2 * m + 1 - 2 * (j : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (2 * n)) := by
      have harg : ((2 * m + 1 - 2 * ((2 * m + 1 - j : ℕ) : ℤ) : ℤ) : ℂ) *
            (Real.pi : ℂ) / (2 * n) =
          -(((2 * m + 1 - 2 * (j : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (2 * n)) := by
        rw [Nat.cast_sub (by omega : j ≤ 2 * m + 1)]
        push_cast
        ring
      rw [harg, complex_cot_neg_symm]
    rw [hcot_opp]
    have hpowA : (-1 : ℂ) ^ (2 * m + 2 - (2 * m + 1 - j) + m) =
        (-1 : ℂ) ^ (j + 1 + m) := by
      congr 1
      omega
    have hpow_match : -((-1 : ℂ) ^ (j + 1 + m)) = (-1 : ℂ) ^ (2 * m + 2 - j + m) := by
      rw [show (-1 : ℂ) ^ (2 * m + 2 - j + m) = (-1 : ℂ) ^ ((m - j) + 2 * (m + 1)) by
        congr 1; omega, neg_one_pow_add_two_mul]
      rw [show -((-1 : ℂ) ^ (j + 1 + m)) = (-1 : ℂ) ^ ((j + 1 + m) + 1) by rw [pow_succ]; ring]
      rw [show (j + 1 + m) + 1 = (m - j) + 2 * (j + 1) by omega, neg_one_pow_add_two_mul]
    calc (1 / (2 : ℂ) ^ (2 * m + 1)) * ((-1 : ℂ) ^ (2 * m + 2 - (2 * m + 1 - j) + m) *
          ((2 * m + 1).choose j : ℂ) *
          -Complex.cot (((2 * m + 1 - 2 * (j : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (2 * n)))
        = (1 / (2 : ℂ) ^ (2 * m + 1)) * (-((-1 : ℂ) ^ (j + 1 + m)) *
            ((2 * m + 1).choose j : ℂ) *
            Complex.cot (((2 * m + 1 - 2 * (j : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (2 * n))) := by
          rw [hpowA]; ring
      _ = _ := by rw [hpow_match]
  rw [hsplit, hrefl, ← two_mul, Finset.mul_sum]
  have hRHS :
      (((1 / (4 : ℝ) ^ m) * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - j) * ((2 * m + 1).choose j : ℝ) *
            cot (((2 * m + 1 - 2 * (j : ℤ) : ℤ) : ℝ) * π / (2 * n)) : ℝ) : ℂ) =
        ∑ j ∈ Finset.range (m + 1),
          (1 / (4 : ℂ) ^ m) * ((-1 : ℂ) ^ (m - j) * ((2 * m + 1).choose j : ℂ) *
            Complex.cot (((2 * m + 1 - 2 * (j : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (2 * n))) := by
    push_cast
    rw [Finset.mul_sum]
  rw [hRHS]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h4 : (2 : ℂ) ^ (2 * m + 1) = 2 * (4 : ℂ) ^ m := by
    rw [pow_succ', pow_mul]
    norm_num
  have hpowB : (-1 : ℂ) ^ (2 * m + 2 - j + m) = (-1 : ℂ) ^ (m - j) := by
    rw [show 2 * m + 2 - j + m = (m - j) + 2 * (m + 1) by omega, neg_one_pow_add_two_mul]
  dsimp only [term]
  rw [h4, hpowB]
  ring

private lemma complex_sin_two_mul_pow {m : ℕ} (z : ℂ) :
    (Complex.sin z) ^ (2 * m) =
      (-1 : ℂ) ^ m * (4 : ℂ)⁻¹ ^ m *
        (Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I))) ^ (2 * m) := by
  have hsin : Complex.sin z =
      (Complex.I / 2) * (Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)) := by
    rw [Complex.sin, neg_mul]
    ring
  rw [hsin, show Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I) =
      -(Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I))) by ring,
    mul_neg, Even.neg_pow (even_two_mul m), mul_pow, pow_mul, div_pow, Complex.I_sq]
  have hquarter : (-1 / (2 : ℂ) ^ 2) ^ m = (-1 : ℂ) ^ m * (4 : ℂ)⁻¹ ^ m := by
    rw [show (-1 / (2 : ℂ) ^ 2 : ℂ) = (-1 : ℂ) * (4 : ℂ)⁻¹ by norm_num, mul_pow]
  rw [hquarter]

/-- **Even-power finite sine sum identity**: for `n ≥ 1` and `m ≥ 1`,
`4 ^ m * ∑ k ∈ Ico 1 n, sin (π * k / n) ^ (2 * m)` equals
`n * ∑ t ∈ Icc (-↑(m / n)) ↑(m / n), (-1) ^ (t * n) * C(2m, (m + t * n).toNat)`. -/
theorem sum_Ico_sin_pow_two_mul {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (4 : ℝ) ^ m * ∑ k ∈ Finset.Ico 1 n, sin (π * k / n) ^ (2 * m) =
      (n : ℝ) * ∑ t ∈ Finset.Icc (-((m / n : ℕ) : ℤ)) ((m / n : ℕ) : ℤ),
        (-1 : ℝ) ^ (t * (n : ℤ)) * ((2 * m).choose (m + t * (n : ℤ)).toNat : ℝ) := by
  have h0_term : sin (π * (0 : ℕ) / n) ^ (2 * m) = 0 := by
    simp [zero_pow (by omega : 2 * m ≠ 0)]
  have hIco_range : ∑ k ∈ Finset.Ico 1 n, sin (π * k / n) ^ (2 * m) =
      ∑ k ∈ Finset.range n, sin (π * k / n) ^ (2 * m) := by
    have hrg : Finset.range n = Finset.Ico 0 n := by ext k; simp
    rw [hrg, Finset.sum_eq_sum_Ico_succ_bot hn, h0_term, zero_add]
  rw [hIco_range, ← Complex.ofReal_inj]
  have hLHS : (((4 : ℝ) ^ m * ∑ k ∈ Finset.range n, sin (π * k / n) ^ (2 * m) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range n, (4 : ℂ) ^ m * (Complex.sin ((Real.pi : ℂ) * k / n)) ^ (2 * m) := by
    push_cast
    rw [Finset.mul_sum]
  have hsin_pow (k : ℕ) :
      (4 : ℂ) ^ m * (Complex.sin ((Real.pi : ℂ) * k / n)) ^ (2 * m) =
        (-1 : ℂ) ^ m * ∑ j ∈ Finset.range (2 * m + 1),
          (-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((j : ℤ) - (m : ℤ) : ℤ) * (k : ℂ) / (n : ℂ)) := by
    have h4 : (4 : ℂ) ^ m * ((-1 : ℂ) ^ m * (4 : ℂ)⁻¹ ^ m) = (-1 : ℂ) ^ m := by
      rw [mul_left_comm, ← mul_pow]
      norm_num
    rw [complex_sin_two_mul_pow,
      show (4 : ℂ) ^ m * ((-1 : ℂ) ^ m * (4 : ℂ)⁻¹ ^ m *
        (Complex.exp ((Real.pi : ℂ) * k / n * Complex.I) -
          Complex.exp (-((Real.pi : ℂ) * k / n * Complex.I))) ^ (2 * m)) =
        ((4 : ℂ) ^ m * ((-1 : ℂ) ^ m * (4 : ℂ)⁻¹ ^ m)) *
        (Complex.exp ((Real.pi : ℂ) * k / n * Complex.I) -
          Complex.exp (-((Real.pi : ℂ) * k / n * Complex.I))) ^ (2 * m) by ring,
      h4, sub_eq_add_neg, add_pow]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow1 : (Complex.exp ((Real.pi : ℂ) * k / n * Complex.I)) ^ j =
        Complex.exp ((j : ℂ) * ((Real.pi : ℂ) * k / n * Complex.I)) := by
      rw [← Complex.exp_natCast_mul]
    have hpow2 : (-Complex.exp (-((Real.pi : ℂ) * k / n * Complex.I))) ^ (2 * m - j) =
        (-1 : ℂ) ^ (2 * m - j) *
          Complex.exp (-(((2 * m - j : ℕ) : ℂ) * ((Real.pi : ℂ) * k / n * Complex.I))) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_natCast_mul, mul_neg]
    have hexp : Complex.exp ((j : ℂ) * ((Real.pi : ℂ) * k / n * Complex.I)) *
        Complex.exp (-(((2 * m - j : ℕ) : ℂ) * ((Real.pi : ℂ) * k / n * Complex.I))) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((j : ℤ) - (m : ℤ) : ℤ) * (k : ℂ) / (n : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hcast : ((2 * m - j : ℕ) : ℂ) = 2 * (m : ℂ) - (j : ℂ) := by
        rw [Nat.cast_sub hj_le]
        push_cast
        rfl
      rw [hcast]
      push_cast
      ring
    rw [hpow1, hpow2, ← hexp]
    ring
  rw [hLHS, Finset.sum_congr rfl (fun k _ ↦ hsin_pow k), ← Finset.mul_sum, Finset.sum_comm]
  have hroot (j : ℕ) :
      ∑ k ∈ Finset.range n,
          (-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((j : ℤ) - (m : ℤ) : ℤ) * (k : ℂ) / (n : ℂ)) =
        if (n : ℤ) ∣ ((j : ℤ) - (m : ℤ)) then
          (n : ℂ) * (-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ)
        else 0 := by
    rw [← Finset.mul_sum]
    set u : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℤ) - (m : ℤ) : ℤ) / n)
    have hsum_u : ∑ k ∈ Finset.range n,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℤ) - (m : ℤ) : ℤ) *
          (k : ℂ) / (n : ℂ)) = ∑ k ∈ Finset.range n, u ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_natCast_mul]
      congr 1
      ring
    have hu_iff : u = 1 ↔ (n : ℤ) ∣ ((j : ℤ) - (m : ℤ)) := by
      rw [Complex.exp_eq_one_iff]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      constructor
      · rintro ⟨t, ht⟩
        have ht' := congrArg (· * (n : ℂ)) ht
        field_simp [hnC] at ht'
        push_cast at ht'
        exact ⟨t, Int.cast_injective (α := ℂ) (by push_cast; exact ht')⟩
      · rintro ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [ht]
        push_cast
        field_simp [hnC]
    rw [hsum_u]
    split_ifs with hdvd
    · have hu1 : u = 1 := hu_iff.mpr hdvd
      simp [hu1]
      ring
    · have hu_ne : u ≠ 1 := mt hu_iff.mp hdvd
      have hpow_n : u ^ n = 1 := by
        rw [← Complex.exp_natCast_mul]
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I *
            (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) / n) =
            (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          field_simp [hnC]
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I _
      have hgeom : (∑ k ∈ Finset.range n, u ^ k) * (u - 1) = 0 := by
        rw [geom_sum_mul u n, hpow_n, sub_self]
      have hsum0 : ∑ k ∈ Finset.range n, u ^ k = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hu_ne)
      rw [hsum0, mul_zero]
  rw [Finset.sum_congr rfl (fun j _ ↦ hroot j), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.mul_sum]
  have hRHS :
      (((n : ℝ) * ∑ t ∈ Finset.Icc (-((m / n : ℕ) : ℤ)) ((m / n : ℕ) : ℤ),
          (-1 : ℝ) ^ (t * (n : ℤ)) *
            ((2 * m).choose (m + t * (n : ℤ)).toNat : ℝ) : ℝ) : ℂ) =
        ∑ t ∈ Finset.Icc (-((m / n : ℕ) : ℤ)) ((m / n : ℕ) : ℤ),
          (n : ℂ) * (-1 : ℂ) ^ (t * (n : ℤ)) *
            ((2 * m).choose (m + t * (n : ℤ)).toNat : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hRHS]
  refine Finset.sum_bij (fun j _ ↦ ((j : ℤ) - (m : ℤ)) / (n : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hj_le : (j : ℤ) ≤ 2 * (m : ℤ) := by omega
    obtain ⟨t, ht⟩ := hj.2
    have ht_eq : ((j : ℤ) - (m : ℤ)) / (n : ℤ) = t := by
      rw [ht, mul_comm (n : ℤ) t, Int.mul_ediv_cancel t (by omega : (n : ℤ) ≠ 0)]
    rw [ht_eq, Finset.mem_Icc]
    have hmul_le : -(m : ℤ) ≤ (n : ℤ) * t ∧ (n : ℤ) * t ≤ m := by omega
    have hle_abs : t.natAbs * n ≤ m := by
      have : ((t.natAbs * n : ℕ) : ℤ) ≤ m := by
        rw [Nat.cast_mul]
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [Int.natAbs_of_nonneg ht0]
          linarith [hmul_le.2]
        · rw [Int.ofNat_natAbs_of_nonpos ht0.le]
          linarith [hmul_le.1]
      exact_mod_cast this
    have hnat_le : (t.natAbs : ℤ) ≤ ((m / n : ℕ) : ℤ) :=
      Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le hn).2 hle_abs)
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [Int.natAbs_of_nonneg ht0] at hnat_le
      constructor <;> omega
    · rw [Int.ofNat_natAbs_of_nonpos ht0.le] at hnat_le
      constructor <;> omega
  · intro j₁ hj₁ j₂ hj₂ hdiv
    rw [Finset.mem_filter] at hj₁ hj₂
    obtain ⟨t₁, ht₁⟩ := hj₁.2
    obtain ⟨t₂, ht₂⟩ := hj₂.2
    have ht12 : t₁ = t₂ := by
      rwa [ht₁, mul_comm (n : ℤ) t₁, Int.mul_ediv_cancel t₁ (by omega : (n : ℤ) ≠ 0),
        ht₂, mul_comm (n : ℤ) t₂, Int.mul_ediv_cancel t₂ (by omega : (n : ℤ) ≠ 0)] at hdiv
    rw [ht12] at ht₁
    omega
  · intro t ht
    rw [Finset.mem_Icc] at ht
    have hmul_le : -(m : ℤ) ≤ t * (n : ℤ) ∧ t * (n : ℤ) ≤ (m : ℤ) := by
      have hdiv_mul : (((m / n : ℕ) : ℤ) * (n : ℤ)) ≤ m := by
        exact_mod_cast Nat.div_mul_le_self m n
      constructor <;> nlinarith [ht.1, ht.2]
    have hj_nn : 0 ≤ (m : ℤ) + t * (n : ℤ) := by linarith [hmul_le.1]
    have hj_cast : (((((m : ℤ) + t * (n : ℤ)).toNat : ℕ) : ℤ)) = (m : ℤ) + t * (n : ℤ) :=
      Int.toNat_of_nonneg hj_nn
    refine ⟨((m : ℤ) + t * (n : ℤ)).toNat, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ⟨t, ?_⟩⟩
      rw [hj_cast, mul_comm t (n : ℤ)]
      ring
    · rw [hj_cast, add_sub_cancel_left, Int.mul_ediv_cancel t (by omega : (n : ℤ) ≠ 0)]
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.mp hj.1
    obtain ⟨t, ht⟩ := hj.2
    have hdiv : ((j : ℤ) - (m : ℤ)) / (n : ℤ) = t := by
      rw [ht, mul_comm (n : ℤ) t, Int.mul_ediv_cancel t (by omega : (n : ℤ) ≠ 0)]
    have hj_eq : (m : ℤ) + ((j : ℤ) - (m : ℤ)) / (n : ℤ) * (n : ℤ) = (j : ℤ) := by
      rw [hdiv]
      linarith [ht]
    rw [hj_eq, Int.toNat_natCast]
    have hpow_z : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (2 * m - j) =
        (-1 : ℂ) ^ (((j : ℤ) - (m : ℤ)) / (n : ℤ) * (n : ℤ)) := by
      rw [hdiv, mul_comm t (n : ℤ), ← ht]
      have hz2 : (-1 : ℂ) ^ ((j : ℤ) - (m : ℤ)) =
          (-1 : ℂ) ^ (((m + (2 * m - j) : ℕ) : ℤ)) := by
        rw [show (j : ℤ) - (m : ℤ) = ((m + (2 * m - j) : ℕ) : ℤ) +
            2 * ((j : ℤ) - 2 * (m : ℤ)) by
          rw [Nat.cast_add, Nat.cast_sub hj_le]; push_cast; ring,
          zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
          one_zpow, mul_one]
      rw [hz2, zpow_natCast, pow_add]
    calc (-1 : ℂ) ^ m * ((n : ℂ) * (-1 : ℂ) ^ (2 * m - j) * ((2 * m).choose j : ℂ))
        = (n : ℂ) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (2 * m - j)) * ((2 * m).choose j : ℂ) := by ring
      _ = _ := by rw [hpow_z]

/-- **Subdiagonal specialization (`m < n`) of the even-power sine sum**:
for `1 ≤ m` and `m < n`, `4 ^ m * ∑ k ∈ Ico 1 n, sin (π * k / n) ^ (2 * m) = n * C(2m, m)`. -/
theorem sum_Ico_sin_pow_two_mul_of_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (4 : ℝ) ^ m * ∑ k ∈ Finset.Ico 1 n, sin (π * k / n) ^ (2 * m) =
      (n : ℝ) * ((2 * m).choose m : ℝ) := by
  have hn : 1 ≤ n := by omega
  rw [sum_Ico_sin_pow_two_mul hn hm, Nat.div_eq_of_lt hmn]
  simp

/-! ### 4. Exact cotangent and cosecant second and fourth power sums -/

private lemma sin_pi_mul_div_pos {n k : ℕ} (hk : k ∈ Finset.Ico 1 n) :
    0 < sin (π * k / n) := by
  rw [Finset.mem_Ico] at hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h0k : 0 < π * (k : ℝ) / n := by positivity
  have hkπ : π * (k : ℝ) / n < π := by
    rw [div_lt_iff₀ hn_pos]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hk.2) Real.pi_pos
  exact sin_pos_of_pos_of_lt_pi h0k hkπ

private lemma cot_injOn_Ico {n : ℕ} :
    Set.InjOn (fun k : ℕ ↦ (cot (π * k / n) : ℂ)) (Finset.Ico 1 n) := by
  intro j hj k hk hjk
  have hsj : 0 < sin (π * j / n) := sin_pi_mul_div_pos hj
  have hsk : 0 < sin (π * k / n) := sin_pi_mul_div_pos hk
  rw [Finset.coe_Ico, Set.mem_Ico] at hj hk
  have hj_real : cot (π * j / n) = cot (π * k / n) := Complex.ofReal_injective hjk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h0j : 0 < π * (j : ℝ) / n :=
    div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hj.1)) hn_pos
  have hjπ : π * (j : ℝ) / n < π := by
    rw [div_lt_iff₀ hn_pos]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hj.2) Real.pi_pos
  have h0k : 0 < π * (k : ℝ) / n :=
    div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hk.1)) hn_pos
  have hkπ : π * (k : ℝ) / n < π := by
    rw [div_lt_iff₀ hn_pos]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hk.2) Real.pi_pos
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_eq_div_iff hsj.ne' hsk.ne'] at hj_real
  have hsin_diff : sin (π * (k : ℝ) / n - π * (j : ℝ) / n) = 0 := by
    rw [sin_sub]
    linarith
  have hdiff_mem : π * (k : ℝ) / n - π * (j : ℝ) / n ∈ Set.Ioo (-π) π := ⟨by linarith, by linarith⟩
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_diff
  have hm0 : m = 0 := by
    have hlt1 : -1 < (m : ℝ) := by
      have : -π < (m : ℝ) * π := by linarith [hdiff_mem.1, hm]
      nlinarith [Real.pi_pos]
    have hlt2 : (m : ℝ) < 1 := by
      have : (m : ℝ) * π < π := by linarith [hdiff_mem.2, hm]
      nlinarith [Real.pi_pos]
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast hlt1
    have hm2 : m < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  subst hm0
  rw [Int.cast_zero, zero_mul] at hm
  have hpi_n : π / (n : ℝ) ≠ 0 := div_ne_zero Real.pi_ne_zero hn_pos.ne'
  have hjk_r : (j : ℝ) = (k : ℝ) := by
    have : (π / n) * ((k : ℝ) - (j : ℝ)) = 0 := by linear_combination -hm
    have := (mul_eq_zero.mp this).resolve_left hpi_n
    linarith
  exact_mod_cast hjk_r

private lemma cot_isRoot_complex_poly {n k : ℕ} (hk : k ∈ Finset.Ico 1 n) :
    ((Polynomial.X + Polynomial.C Complex.I) ^ n -
      (Polynomial.X - Polynomial.C Complex.I) ^ n).IsRoot ((cot (π * k / n) : ℝ) : ℂ) := by
  have hsin_pos : 0 < sin (π * k / n) := sin_pi_mul_div_pos hk
  have hsinC : (sin (π * k / n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  rw [Finset.mem_Ico] at hk
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    cot_eq_cos_div_sin]
  have hadd : ((cos (π * k / n) / sin (π * k / n) : ℝ) : ℂ) + Complex.I =
      Complex.exp ((π * (k : ℂ) / n) * Complex.I) / (sin (π * k / n) : ℂ) := by
    have hexp : Complex.exp ((π * (k : ℂ) / n) * Complex.I) =
        (cos (π * k / n) : ℂ) + (sin (π * k / n) : ℂ) * Complex.I := by
      rw [show (π * (k : ℂ) / n : ℂ) = ((Real.pi * (k : ℝ) / n : ℝ) : ℂ) by push_cast; rfl,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp, Complex.ofReal_div]
    field_simp [hsinC]
  have hsub : ((cos (π * k / n) / sin (π * k / n) : ℝ) : ℂ) - Complex.I =
      Complex.exp (-(π * (k : ℂ) / n) * Complex.I) / (sin (π * k / n) : ℂ) := by
    have hexp : Complex.exp (-(π * (k : ℂ) / n) * Complex.I) =
        (cos (π * k / n) : ℂ) - (sin (π * k / n) : ℂ) * Complex.I := by
      rw [show -(π * (k : ℂ) / n : ℂ) = ((-(Real.pi * (k : ℝ) / n) : ℝ) : ℂ) by push_cast; rfl,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [hexp, Complex.ofReal_div]
    field_simp [hsinC]
  rw [hadd, hsub, div_pow, div_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos_exp : (n : ℂ) * (π * (k : ℂ) / n * Complex.I) = (k : ℂ) * (π * Complex.I) := by
    field_simp [hnC]
  have hneg_exp : (n : ℂ) * (-(π * (k : ℂ) / n) * Complex.I) =
      (-k : ℤ) * (π * Complex.I) := by
    push_cast
    field_simp [hnC]
  have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
    rw [inv_eq_iff_eq_inv]
    symm
    rw [inv_eq_one_div, div_eq_iff (pow_ne_zero _ (by norm_num)), ← mul_pow]
    norm_num
  rw [hpos_exp, hneg_exp, Complex.exp_natCast_mul, Complex.exp_pi_mul_I,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I, zpow_neg, zpow_natCast, hinv, sub_self]

private lemma cot_poly_coeff (n d : ℕ) :
    ((Polynomial.X + Polynomial.C Complex.I) ^ n -
      (Polynomial.X - Polynomial.C Complex.I) ^ n).coeff d =
      (n.choose d : ℂ) * (Complex.I ^ (n - d) - (-Complex.I) ^ (n - d)) := by
  have hadd : (Polynomial.X + Polynomial.C Complex.I) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose j : ℂ) * Complex.I ^ (n - j)) * Polynomial.X ^ j := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.C_pow, ← map_natCast Polynomial.C (n.choose j), mul_assoc,
      ← Polynomial.C_mul, mul_comm (Complex.I ^ (n - j)), mul_comm (Polynomial.X ^ j)]
  have hsub : (Polynomial.X - Polynomial.C Complex.I) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose j : ℂ) * (-Complex.I) ^ (n - j)) * Polynomial.X ^ j := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← map_natCast Polynomial.C (n.choose j),
      mul_assoc, ← Polynomial.C_mul, mul_comm ((-Complex.I) ^ (n - j)), mul_comm (Polynomial.X ^ j)]
  have hsum_coeff (s : Finset ℕ) (f : ℕ → Polynomial ℂ) :
      (∑ j ∈ s, f j).coeff d = ∑ j ∈ s, (f j).coeff d := by
    simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℂ d) f s
  rw [Polynomial.coeff_sub, hadd, hsub, hsum_coeff, hsum_coeff, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single d]
  · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
    ring
  · intro j _ hj
    simp only [Polynomial.coeff_C_mul_X_pow, hj.symm, ↓reduceIte, sub_self]
  · intro hd
    rw [Finset.mem_range, not_lt] at hd
    rw [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      Nat.choose_eq_zero_of_lt hd]
    simp

private lemma prod_X_sub_C_monic_natDegree {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ k ∈ s, (Polynomial.X - Polynomial.C (f k))).Monic ∧
      (∏ k ∈ s, (Polynomial.X - Polynomial.C (f k))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hmon := Polynomial.monic_X_sub_C (f a)
    refine ⟨hmon.mul ih.1, ?_⟩
    rw [hmon.natDegree_mul ih.1, Polynomial.natDegree_X_sub_C, ih.2, add_comm]

private lemma reflect_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    Polynomial.reflect s.card (∏ k ∈ s, (Polynomial.X - Polynomial.C (f k))) =
      ∏ k ∈ s, (1 - Polynomial.C (f k) * Polynomial.X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      add_comm s.card 1, Polynomial.reflect_mul _ _ (Polynomial.natDegree_X_sub_C (f a)).le
        (prod_X_sub_C_monic_natDegree s f).2.le, ih]
    congr 1
    rw [Polynomial.reflect_sub, Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one, mul_comm]

private lemma one_sub_C_mul_X_mul_geom (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.mk (fun j ↦ c ^ j) = 1 := by
  ext d
  rcases d with _ | d
  · simp [PowerSeries.coeff_mul]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero d), pow_succ', sub_self]

private lemma derivative_prod_one_sub_C_mul_X {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    PowerSeries.derivative (∏ k ∈ s, (1 - PowerSeries.C (f k) * PowerSeries.X)) =
      -(∏ k ∈ s, (1 - PowerSeries.C (f k) * PowerSeries.X)) *
        ∑ k ∈ s, PowerSeries.C (f k) * PowerSeries.mk (fun j ↦ f k ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    set G := ∏ k ∈ s, (1 - PowerSeries.C (f k) * PowerSeries.X)
    set S := ∑ k ∈ s, PowerSeries.C (f k) * PowerSeries.mk (fun j ↦ f k ^ j)
    set L := 1 - PowerSeries.C (f a) * PowerSeries.X
    set u := PowerSeries.mk (fun j ↦ f a ^ j)
    have hL : PowerSeries.derivative L = -PowerSeries.C (f a) := by
      simp [L, PowerSeries.derivative_C, PowerSeries.derivative_X]
    have hLu : L * u = 1 := one_sub_C_mul_X_mul_geom (f a)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.derivative.leibniz,
      hL, ih, smul_eq_mul, smul_eq_mul]
    calc L * (-G * S) + G * -PowerSeries.C (f a)
        = -(L * G) * S - (L * u) * G * PowerSeries.C (f a) := by rw [hLu]; ring
      _ = -(L * G) * (PowerSeries.C (f a) * u + S) := by ring

private lemma powerSeries_coeff_cot_prod {n : ℕ} (hn : 1 ≤ n) :
    ∀ d : ℕ, PowerSeries.coeff d
        (∏ k ∈ Finset.Ico 1 n, (1 - PowerSeries.C ((cot (π * k / n) : ℝ) : ℂ) * PowerSeries.X)) =
      (n.choose (d + 1) : ℂ) * (Complex.I ^ (d + 1) - (-Complex.I) ^ (d + 1)) /
        (2 * Complex.I * n) := by
  set rC : ℕ → ℂ := fun k ↦ ((cot (π * k / n) : ℝ) : ℂ)
  set Q : Polynomial ℂ :=
    (Polynomial.X + Polynomial.C Complex.I) ^ n - (Polynomial.X - Polynomial.C Complex.I) ^ n
  set D : Polynomial ℂ := ∏ k ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (rC k))
  have hQ_coeff : ∀ d, Q.coeff d =
      (n.choose d : ℂ) * (Complex.I ^ (n - d) - (-Complex.I) ^ (n - d)) :=
    cot_poly_coeff n
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2In : 2 * Complex.I * (n : ℂ) ≠ 0 := by simp [Complex.I_ne_zero, hnC]
  have hcoeff_top : Q.coeff (n - 1) = 2 * Complex.I * n := by
    rw [hQ_coeff (n - 1), show n - (n - 1) = 1 by omega, pow_one, pow_one,
      Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
    ring
  have hQ_ne : Q ≠ 0 := fun h ↦ by
    rw [h, Polynomial.coeff_zero] at hcoeff_top
    exact h2In hcoeff_top.symm
  have hQ_deg : Q.natDegree = n - 1 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact h2In))
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [hQ_coeff d]
    have hnd : n ≤ d := by omega
    rcases eq_or_lt_of_le hnd with rfl | hlt
    · simp
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  have hD_dvd : D ∣ Q := by
    set S := (Finset.Ico 1 n).image rC
    have himg : D = ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
      dsimp only [D, S]
      exact (Finset.prod_image (f := fun a : ℂ ↦ Polynomial.X - Polynomial.C a)
        fun a ha b hb hab ↦ cot_injOn_Ico ha hb hab).symm
    have hD_eq : D = (S.val.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [himg, Finset.prod_eq_multiset_prod]
    rw [hD_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hQ_ne, Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ S
    · have haS : a ∈ S := ha
      rw [Finset.mem_image] at ha
      obtain ⟨k, hk, rfl⟩ := ha
      have hc1 : Multiset.count (rC k) S.val = 1 :=
        Multiset.count_eq_one_of_mem S.nodup haS
      have hr : rC k ∈ Q.roots := (Polynomial.mem_roots hQ_ne).2 (cot_isRoot_complex_poly hk)
      rw [hc1]
      exact Multiset.count_pos.mpr hr
    · have hzero : Multiset.count a S.val = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
      rw [hzero]
      exact Nat.zero_le _
  obtain ⟨E, hQE⟩ := hD_dvd
  obtain ⟨hD_monic, hD_deg⟩ := prod_X_sub_C_monic_natDegree (Finset.Ico 1 n) rC
  rw [Nat.card_Ico] at hD_deg
  have hE_ne : E ≠ 0 := fun h ↦ by rw [h, mul_zero] at hQE; exact hQ_ne hQE
  have hE_deg : E.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hQE
    rw [hQ_deg, hD_monic.natDegree_mul' hE_ne, hD_deg] at hdeg
    omega
  have hEC : E = Polynomial.C (E.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hE_deg
  have hE0 : E.coeff 0 = 2 * Complex.I * n := by
    have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (n - 1)) hQE
    rw [hcoeff_top, hEC, Polynomial.coeff_mul_C, ← hD_deg, Polynomial.coeff_natDegree,
      hD_monic.leadingCoeff, one_mul] at hcoeff
    exact hcoeff.symm
  have hQ_fac : Q = Polynomial.C (2 * Complex.I * n) * D := by
    rw [hQE, hEC, hE0, mul_comm]
  have hrefl : Polynomial.reflect (n - 1) Q =
      Polynomial.C (2 * Complex.I * n) *
        ∏ k ∈ Finset.Ico 1 n, (1 - Polynomial.C (rC k) * Polynomial.X) := by
    rw [hQ_fac, Polynomial.reflect_C_mul]
    congr 1
    simpa [Nat.card_Ico] using reflect_prod_X_sub_C (Finset.Ico 1 n) rC
  have hPS : ((Polynomial.reflect (n - 1) Q : Polynomial ℂ) : PowerSeries ℂ) =
      PowerSeries.C (2 * Complex.I * n) *
        ∏ k ∈ Finset.Ico 1 n, (1 - PowerSeries.C (rC k) * PowerSeries.X) := by
    have h := congrArg Polynomial.coeToPowerSeries.ringHom hrefl
    have hR : Polynomial.coeToPowerSeries.ringHom
        (Polynomial.C (2 * Complex.I * n) *
          ∏ k ∈ Finset.Ico 1 n, (1 - Polynomial.C (rC k) * Polynomial.X)) =
        PowerSeries.C (2 * Complex.I * n) *
          ∏ k ∈ Finset.Ico 1 n, (1 - PowerSeries.C (rC k) * PowerSeries.X) := by
      rw [map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [map_sub, map_one, map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rwa [hR, Polynomial.coeToPowerSeries.ringHom_apply] at h
  intro d
  have hcoeff := congrArg (PowerSeries.coeff d) hPS
  rw [Polynomial.coeff_coe, PowerSeries.coeff_C_mul, Polynomial.coeff_reflect] at hcoeff
  rw [eq_div_iff h2In, mul_comm _ (2 * Complex.I * (n : ℂ)), ← hcoeff]
  by_cases hd : d ≤ n - 1
  · have hrev : Polynomial.revAt (n - 1) d = n - 1 - d := Polynomial.revAt_le hd
    rw [hrev, hQ_coeff (n - 1 - d)]
    have hsub1 : n - (n - 1 - d) = d + 1 := by omega
    have hchoose : n.choose (n - 1 - d) = n.choose (d + 1) := by
      rw [← hsub1, Nat.choose_symm (by omega)]
    rw [hsub1, hchoose]
  · have hgt : n - 1 < d := Nat.lt_of_not_ge hd
    have hgt1 : n < d + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hgt1, Nat.cast_zero, zero_mul]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [hQ_deg, Polynomial.revAt_eq_self_of_lt hgt]; exact hgt)

private lemma choose_three_formula (n : ℕ) :
    6 * (n.choose 3 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) := by
  rcases n with _ | _ | _ | n
  · norm_num
  · rw [Nat.choose_eq_zero_of_lt (by decide)]; norm_num
  · norm_num
  · have h := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
    have hd : (n + 3).descFactorial 3 = (n + 3) * (n + 2) * (n + 1) := by
      simp [Nat.descFactorial_succ]
      ring
    rw [hd, show (3 : ℕ)! = 6 by decide] at h
    have hC := congrArg (Nat.cast (R := ℂ)) h
    push_cast at hC ⊢
    linear_combination -hC

private lemma choose_five_formula (n : ℕ) :
    120 * (n.choose 5 : ℂ) =
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * ((n : ℂ) - 4) := by
  rcases n with _ | _ | _ | _ | _ | n
  · norm_num
  · rw [Nat.choose_eq_zero_of_lt (by decide)]; norm_num
  · rw [Nat.choose_eq_zero_of_lt (by decide)]; norm_num
  · rw [Nat.choose_eq_zero_of_lt (by decide)]; norm_num
  · norm_num
  · have h := Nat.descFactorial_eq_factorial_mul_choose (n + 5) 5
    have hd : (n + 5).descFactorial 5 =
        (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
      simp [Nat.descFactorial_succ]
      ring
    rw [hd, show (5 : ℕ)! = 120 by decide] at h
    have hC := congrArg (Nat.cast (R := ℂ)) h
    push_cast at hC ⊢
    linear_combination -hC

private lemma cot_pow_sum_complex {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Ico 1 n, ((cot (π * k / n) : ℝ) : ℂ) ^ 2 =
        ((n : ℂ) - 1) * ((n : ℂ) - 2) / 3) ∧
      (∑ k ∈ Finset.Ico 1 n, ((cot (π * k / n) : ℝ) : ℂ) ^ 4 =
        ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) ^ 2 + 3 * (n : ℂ) - 13) / 45) := by
  set rC : ℕ → ℂ := fun k ↦ ((cot (π * k / n) : ℝ) : ℂ)
  set G : PowerSeries ℂ := ∏ k ∈ Finset.Ico 1 n, (1 - PowerSeries.C (rC k) * PowerSeries.X)
  set S : PowerSeries ℂ :=
    ∑ k ∈ Finset.Ico 1 n, PowerSeries.C (rC k) * PowerSeries.mk fun j ↦ rC k ^ j
  set p : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.Ico 1 n, rC k ^ m
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG0 : PowerSeries.coeff 0 G = 1 := by
    rw [powerSeries_coeff_cot_prod hn 0, Nat.choose_one_right, pow_one, pow_one]
    field_simp [Complex.I_ne_zero, hnC]
    ring
  have hG1 : PowerSeries.coeff 1 G = 0 := by
    rw [powerSeries_coeff_cot_prod hn 1, show (1 + 1 : ℕ) = 2 by rfl,
      show Complex.I ^ 2 - (-Complex.I) ^ 2 = 0 by ring, mul_zero, zero_div]
  have hG2 : PowerSeries.coeff 2 G = -((n.choose 3 : ℂ) / n) := by
    have hI3 : Complex.I ^ 3 - (-Complex.I) ^ 3 = -2 * Complex.I := by
      calc Complex.I ^ 3 - (-Complex.I) ^ 3 = 2 * Complex.I * Complex.I ^ 2 := by ring
        _ = -2 * Complex.I := by rw [Complex.I_sq]; ring
    rw [powerSeries_coeff_cot_prod hn 2, show (2 + 1 : ℕ) = 3 by rfl, hI3]
    field_simp [Complex.I_ne_zero, hnC]
  have hG3 : PowerSeries.coeff 3 G = 0 := by
    rw [powerSeries_coeff_cot_prod hn 3, show (3 + 1 : ℕ) = 4 by rfl,
      show Complex.I ^ 4 - (-Complex.I) ^ 4 = 0 by ring, mul_zero, zero_div]
  have hG4 : PowerSeries.coeff 4 G = (n.choose 5 : ℂ) / n := by
    have hI5 : Complex.I ^ 5 - (-Complex.I) ^ 5 = 2 * Complex.I := by
      calc Complex.I ^ 5 - (-Complex.I) ^ 5 = 2 * Complex.I * (Complex.I ^ 2) ^ 2 := by ring
        _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
    rw [powerSeries_coeff_cot_prod hn 4, show (4 + 1 : ℕ) = 5 by rfl, hI5]
    field_simp [Complex.I_ne_zero, hnC]
  have hS (j : ℕ) : PowerSeries.coeff j S = p (j + 1) := by
    simp only [S, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, p]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
  have hderiv : PowerSeries.derivative G = -(G * S) := by
    simpa [neg_mul] using derivative_prod_one_sub_C_mul_X (Finset.Ico 1 n) rC
  have hrel (m : ℕ) :
      ((m : ℂ) + 1) * PowerSeries.coeff (m + 1) G =
        -∑ a ∈ Finset.antidiagonal m, PowerSeries.coeff a.1 G * p (a.2 + 1) := by
    have hc := congrArg (PowerSeries.coeff m) hderiv
    rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_mul] at hc
    rw [mul_comm _ ((m : ℂ) + 1)] at hc
    rw [hc]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hS]
  have hc3 : (n.choose 3 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) / 6 := by
    linear_combination (choose_three_formula n) / 6
  have hc5 : (n.choose 5 : ℂ) =
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 3) * ((n : ℂ) - 4) / 120 := by
    linear_combination (choose_five_formula n) / 120
  have hp1 : p 1 = 0 := by
    have h0 := hrel 0
    have had0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    rw [had0, Finset.sum_singleton, hG0, hG1] at h0
    dsimp only at h0
    linear_combination h0
  have hp2 : p 2 = ((n : ℂ) - 1) * ((n : ℂ) - 2) / 3 := by
    have h1 := hrel 1
    have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [had1, Finset.sum_pair (by decide), hG0, hG1, hG2, hp1] at h1
    dsimp only at h1
    simp only [Nat.reduceAdd] at h1
    have hp2_eq : p 2 = 2 * (n.choose 3 : ℂ) / n := by linear_combination h1
    rw [hp2_eq, hc3]
    field_simp [hnC]
    ring
  have hp3 : p 3 = 0 := by
    have h2 := hrel 2
    have had2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [had2, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hG0, hG1, hG3, hp1] at h2
    dsimp only at h2
    simp only [Nat.reduceAdd] at h2
    linear_combination h2
  have hp4 : p 4 = ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) ^ 2 + 3 * (n : ℂ) - 13) / 45 := by
    have h3 := hrel 3
    have had3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    rw [had3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hG0, hG1, hG2, hG3, hG4, hp1, hp3] at h3
    dsimp only at h3
    simp only [Nat.reduceAdd] at h3
    have hp4_eq : p 4 = -4 * ((n.choose 5 : ℂ) / n) + ((n.choose 3 : ℂ) / n) * p 2 := by
      linear_combination h3
    rw [hp4_eq, hp2, hc3, hc5]
    field_simp [hnC]
    ring
  exact ⟨hp2, hp4⟩

/-- **Exact sum of squares of `cot (π * k / n)`** for `n ≥ 1`:
`∑ k ∈ Ico 1 n, cot (π * k / n) ^ 2 = (n - 1) * (n - 2) / 3`. -/
theorem sum_Ico_cot_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, cot (π * k / n) ^ 2 = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3 := by
  rw [← Complex.ofReal_inj]
  simpa [Complex.ofReal_sum] using (cot_pow_sum_complex hn).1

/-- **Exact sum of `1 / sin^2 (π * k / n)`** for `n ≥ 1`:
`∑ k ∈ Ico 1 n, 1 / sin (π * k / n) ^ 2 = (n ^ 2 - 1) / 3`. -/
theorem sum_Ico_inv_sin_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, 1 / sin (π * k / n) ^ 2 = ((n : ℝ) ^ 2 - 1) / 3 := by
  have heq (k : ℕ) (hk : k ∈ Finset.Ico 1 n) :
      1 / sin (π * k / n) ^ 2 = 1 + cot (π * k / n) ^ 2 := by
    have hsin : sin (π * k / n) ≠ 0 := (sin_pi_mul_div_pos hk).ne'
    rw [cot_eq_cos_div_sin]
    field_simp [hsin]
    linarith [sin_sq_add_cos_sq (π * k / n)]
  rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one, sum_Ico_cot_sq hn]
  ring

/-- **Exact sum of fourth powers of `cot (π * k / n)`** for `n ≥ 1`:
`∑ k ∈ Ico 1 n, cot (π * k / n) ^ 4 = (n - 1) * (n - 2) * (n ^ 2 + 3 * n - 13) / 45`. -/
theorem sum_Ico_cot_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, cot (π * k / n) ^ 4 =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) ^ 2 + 3 * (n : ℝ) - 13) / 45 := by
  rw [← Complex.ofReal_inj]
  simpa [Complex.ofReal_sum] using (cot_pow_sum_complex hn).2

/-- **Exact sum of `1 / sin^4 (π * k / n)`** for `n ≥ 1`:
`∑ k ∈ Ico 1 n, 1 / sin (π * k / n) ^ 4 = (n ^ 4 + 10 * n ^ 2 - 11) / 45`. -/
theorem sum_Ico_inv_sin_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, 1 / sin (π * k / n) ^ 4 =
      ((n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 2 - 11) / 45 := by
  have heq (k : ℕ) (hk : k ∈ Finset.Ico 1 n) :
      1 / sin (π * k / n) ^ 4 = (1 + cot (π * k / n) ^ 2) ^ 2 := by
    have hsin : sin (π * k / n) ≠ 0 := (sin_pi_mul_div_pos hk).ne'
    have htrig := sin_sq_add_cos_sq (π * k / n)
    calc 1 / sin (π * k / n) ^ 4
        = (sin (π * k / n) ^ 2 + cos (π * k / n) ^ 2) ^ 2 / sin (π * k / n) ^ 4 := by
          rw [htrig, one_pow]
      _ = (1 + cot (π * k / n) ^ 2) ^ 2 := by
          rw [cot_eq_cos_div_sin]
          field_simp [hsin]
  have hexp (k : ℕ) (hk : k ∈ Finset.Ico 1 n) :
      1 / sin (π * k / n) ^ 4 = 1 + 2 * cot (π * k / n) ^ 2 + cot (π * k / n) ^ 4 := by
    rw [heq k hk]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one,
    ← Finset.mul_sum, sum_Ico_cot_sq hn, sum_Ico_cot_pow_four hn]
  ring

/-! ### 5. Hypothesis-sharpness and concrete benchmark witnesses -/

/-- **Sharpness witness (`m = 0` exclusion)**: the subdiagonal even-power sine identity fails
at `m = 0` for every `n ≥ 1`, because `∑ k ∈ Ico 1 n, 1 = n - 1 ≠ n * C(0, 0) = n`. -/
theorem sum_Ico_sin_pow_zero_ne {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℝ) ^ 0 * ∑ k ∈ Finset.Ico 1 n, sin (π * k / n) ^ (2 * 0) ≠
      (n : ℝ) * ((2 * 0).choose 0 : ℝ) := by
  simp [Nat.cast_sub hn]

/-- Concrete evaluation at `n = 3`: `∑ k ∈ Ico 1 3, 1 / sin (π * k / 3) ^ 2 = 8 / 3`. -/
theorem sum_Ico_inv_sin_sq_three :
    ∑ k ∈ Finset.Ico (1 : ℕ) 3, 1 / sin (π * (k : ℝ) / 3) ^ 2 = 8 / 3 := by
  have h := sum_Ico_inv_sin_sq (n := 3) (by decide)
  norm_num at h
  simpa [one_div] using h

/-- Concrete evaluation at `n = 3`: `∑ k ∈ Ico 1 3, 1 / sin (π * k / 3) ^ 4 = 32 / 9`. -/
theorem sum_Ico_inv_sin_pow_four_three :
    ∑ k ∈ Finset.Ico (1 : ℕ) 3, 1 / sin (π * (k : ℝ) / 3) ^ 4 = 32 / 9 := by
  have h := sum_Ico_inv_sin_pow_four (n := 3) (by decide)
  norm_num at h
  simpa [one_div] using h

end Real
