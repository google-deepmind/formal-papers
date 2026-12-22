/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.ZetaDerivativeMoments.AnalyticBounds
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.DiscreteMomentBound
import PaperLib.NumberTheory.ZetaDerivativeMoments.GonekLandauPillar
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.PrimeSquareCutoff
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Perm
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Kirila's Sharp Upper Bound for Discrete Zeta Derivative Moments

This module proves Kirila's conditional upper bound for the $2k$-th discrete moments of
$\zeta'(\rho)$ over nontrivial zeros of the Riemann zeta function under standard Lean axioms
(via the unconditionally proved Gonek–Landau explicit formula) and proves Kirila's pointwise
smoothed Dirichlet-polynomial upper bound on $\lvert \zeta'(\rho) \rvert^2$ under standard Lean
axioms, derives the unnormalized eighth-moment bound, prime-square cutoff shift, and initial-block
large-values exceptional zero-count bound, and establishes the unconditional $k = 0$ base case and
vertical-line $\mathrm{Re}(s) = 2$ sharpness under standard Lean axioms.

## Main declarations

* `RiemannZeta.DerivativeMoments.kirila_zetaDerivMoment_upper_bound`:
  proving Kirila's sharp conditional upper bound $J_k(T) \ll_k (\log T)^{k(k+2)}$ for all $k > 0$
  via `DiscreteMomentBound.kirila_zetaDerivMoment_upper_bound_proof`.
* `RiemannZeta.DerivativeMoments.kirila_deriv_riemannZeta_upper_bound`: Kirila's pointwise upper
  bound on $\lvert \zeta'(\rho) \rvert^2$ via smoothed dyadic Dirichlet polynomials, proved under
  standard Lean axioms via `PrimeSquareCutoff.kirila_pointwise_deriv_bound`.
* `RiemannZeta.DerivativeMoments.kirila_zetaDerivMomentSum_eighth_le`:
  deducing the unnormalized eighth-moment bound $S_4(T) \ll T (\log T)^{25}$ from the $k = 4$
  normalized moment bound and the Riemann–von Mangoldt zero-counting remainder bound.
* `RiemannZeta.DerivativeMoments.kirila_deriv_riemannZeta_upper_bound_sub_log_two_pi`:
  transferring the prime-square cutoff in the pointwise derivative bound from $\log T$ to
  $\log(T / (2\pi))$ using Mertens interval prime reciprocal bounds (standard Lean axioms).
* `RiemannZeta.DerivativeMoments.kirila_large_values_zero_count_bound`:
  proving Kirila's initial-block large-values zero-count estimate from the Gonek–Landau rational
  zero exponential sum bound and Mertens prime reciprocal bounds.
* `RiemannZeta.DerivativeMoments.zetaDerivMoment_zero_upper_bound`: unconditional $k = 0$ upper
  bound $J_0(T) \le C (\log T)^0$ proved under standard Lean axioms.
* `RiemannZeta.DerivativeMoments.not_vertical_line_two_moment_super_poly`: sharpness theorem on the
  vertical line $\mathrm{Re}(s) = 2$ showing that discrete averages of
  $\lvert \zeta'(2 + in) \rvert^{2k}$ remain $O_k(1)$ and never grow as $(\log T)^{k(k+2)}$,
  proved under standard Lean axioms.

## References

* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology

namespace RiemannZeta.DerivativeMoments

/-! ## Section 1: Kirila's Main Upper Bounds -/

/-- **Kirila's sharp upper bound for discrete moments of `deriv riemannZeta`**: assuming the
Riemann hypothesis, for every real `k > 0`, the normalized `2k`-th discrete derivative moment
satisfies `zetaDerivMoment k T ≤ C * (Real.log T) ^ (k * (k + 2))` for all sufficiently large
`T` (Kirila, 2020). -/
theorem kirila_zetaDerivMoment_upper_bound (hRH : RiemannHypothesis)
    {k : ℝ} (hk : 0 < k) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      zetaDerivMoment k T ≤ C * (Real.log T) ^ (k * (k + 2)) :=
  PaperLib.ZetaDerivativeMoments.kirila_zetaDerivMoment_upper_bound_proof hRH hk

/-- **Kirila's pointwise upper bound for `‖deriv riemannZeta ρ‖ ^ 2`**: assuming the Riemann
hypothesis, there exist absolute constants `C₁, C₂ > 0` such that for every integer `M ≥ 1` and
all sufficiently large `T`, every critical-strip zero `ρ` with `T < Im ρ ≤ 2 * T` and every
dyadic index `1 ≤ j ≤ kirilaJ M T` satisfies the smoothed Dirichlet-polynomial upper bound with
prime-square cutoff `Real.log T` (Kirila, 2020). -/
theorem kirila_deriv_riemannZeta_upper_bound (hRH : RiemannHypothesis) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (M : ℕ), 1 ≤ M →
      ∃ T₀ ≥ Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))), ∀ {T : ℝ}, T₀ ≤ T →
        ∀ {j : ℕ}, 1 ≤ j → j ≤ kirilaJ M T →
          ∀ {ρ : ℂ}, ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
              RiemannZeta.PairCorrelation.zetaZerosIoc T →
            ‖deriv riemannZeta ρ‖ ^ 2 ≤
              C₂ * (Real.log T) ^ 2 *
                Real.exp (C₁ / kirilaAlpha j T +
                  2 * ∑ l ∈ Finset.Icc 1 j,
                    kirilaDirichletSum (Real.log T) l j T ρ.im) :=
  PaperLib.ZetaDerivativeMoments.kirila_pointwise_deriv_bound hRH

/-! ## Section 2: Corollaries and Large-Values Estimate -/

private lemma zeroCount_le_three_mul_log {T : ℝ} (hT : 10 ≤ T) :
    RiemannZeta.PairCorrelation.zeroCount T ≤ 3 * T * Real.log T := by
  have hexp2 : Real.exp 2 < 10 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlog_gt2 : 2 < Real.log T := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) (hexp2.trans_le hT)
  have habs := (abs_le.mp (RiemannZeta.PairCorrelation.abs_zeroCount_sub_main_le hT)).2
  have h2pie : 1 ≤ 2 * Real.pi * Real.exp 1 := by
    nlinarith [Real.pi_gt_d2, Real.exp_one_gt_two]
  have hlog_div : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ Real.log T :=
    Real.log_le_log (by positivity) (div_le_self (by linarith) h2pie)
  have hmain : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
      T * Real.log T := by
    have h1 : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
        (T / (2 * Real.pi)) * Real.log T :=
      mul_le_mul_of_nonneg_left hlog_div (by positivity)
    have h2 : (T / (2 * Real.pi)) * Real.log T ≤ T * Real.log T :=
      mul_le_mul_of_nonneg_right (div_le_self (by linarith) (by linarith [Real.pi_gt_d2]))
        (by linarith)
    exact h1.trans h2
  have hrem : 4 * Real.log T + 22 ≤ 2 * T * Real.log T := by
    have h15 : 4 * Real.log T + 22 ≤ 15 * Real.log T := by linarith
    have h2T : 15 * Real.log T ≤ (2 * T) * Real.log T :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  linarith

/-- **Unnormalized eighth discrete moment bound**: under the Riemann hypothesis, the unnormalized
eighth moment sum `zetaDerivMomentSum 4 T` is `O(T * (Real.log T) ^ 25)`. -/
theorem kirila_zetaDerivMomentSum_eighth_le (hRH : RiemannHypothesis) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      zetaDerivMomentSum 4 T ≤ C * T * (Real.log T) ^ 25 := by
  obtain ⟨C₁, hC₁, T₁, _, hmom⟩ :=
    kirila_zetaDerivMoment_upper_bound hRH (by norm_num : (0 : ℝ) < 4)
  obtain ⟨T₂, hT₂⟩ :=
    Filter.eventually_atTop.mp RiemannZeta.PairCorrelation.eventually_zeroCount_pos
  refine ⟨3 * C₁, by positivity, max (max T₁ 10) T₂, ?_, fun T hT ↦ ?_⟩
  · exact le_trans (by norm_num) ((le_max_right T₁ 10).trans (le_max_left _ T₂))
  have hT_T₁ : T₁ ≤ T := (le_max_left T₁ 10).trans ((le_max_left _ T₂).trans hT)
  have hT_10 : 10 ≤ T := (le_max_right T₁ 10).trans ((le_max_left _ T₂).trans hT)
  have hT_T₂ : T₂ ≤ T := (le_max_right _ T₂).trans hT
  have hzc_pos : 0 < RiemannZeta.PairCorrelation.zeroCount T := hT₂ T hT_T₂
  have hmom_le : zetaDerivMoment 4 T ≤ C₁ * (Real.log T) ^ 24 := by
    have h := hmom T hT_T₁
    rwa [show (4 : ℝ) * (4 + 2) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hzc_le := zeroCount_le_three_mul_log hT_10
  have hsum_eq :
      zetaDerivMomentSum 4 T = zetaDerivMoment 4 T * RiemannZeta.PairCorrelation.zeroCount T := by
    rw [zetaDerivMoment_def, div_mul_cancel₀ _ hzc_pos.ne']
  calc
    zetaDerivMomentSum 4 T
      = zetaDerivMoment 4 T * RiemannZeta.PairCorrelation.zeroCount T := hsum_eq
    _ ≤ (C₁ * (Real.log T) ^ 24) * (3 * T * Real.log T) :=
          mul_le_mul hmom_le hzc_le (RiemannZeta.PairCorrelation.zeroCount_nonneg T)
            (by positivity)
    _ = (3 * C₁) * T * (Real.log T) ^ 25 := by ring

private lemma log_lt_rpow_kirilaAlpha_one {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T) :
    Real.log T < T ^ kirilaAlpha 1 T := by
  have hlogT_ge : Real.exp 25 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 25) hlogT_ge
  set u : ℝ := Real.log (Real.log T)
  have hu_ge : 25 ≤ u := by
    simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos 25) hlogT_ge
  have hu_pos : 0 < u := by linarith
  have hexp_u : u ^ 4 / 24 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
    have hsingle : u ^ 4 / ((4 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 5, u ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    linarith
  have hu3_lt : u ^ 3 < Real.log T := by
    have hexp_eq : Real.exp u = Real.log T := Real.exp_log hlogT_pos
    have hu_diff : 0 < u ^ 3 * (u - 24) := mul_pos (pow_pos hu_pos 3) (by linarith)
    have hpoly : u ^ 3 < u ^ 4 / 24 := by linarith
    linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have halpha_eq : kirilaAlpha 1 T = 1 / u ^ 2 := by
    rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero]
  have hu_lt_mul : u < kirilaAlpha 1 T * Real.log T := by
    rw [halpha_eq, one_div_mul_eq_div, lt_div_iff₀ (sq_pos_of_pos hu_pos)]
    linarith
  calc
    Real.log T = Real.exp u := (Real.exp_log hlogT_pos).symm
    _ < Real.exp (kirilaAlpha 1 T * Real.log T) := Real.exp_strictMono hu_lt_mul
    _ = T ^ kirilaAlpha 1 T := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]

private lemma sqrt_log_sub_two_pi_bounds {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T) :
    let Y₁ := Real.log T
    let Y₂ := Real.log (T / (2 * Real.pi))
    Y₂ ≤ Y₁ ∧ 2 ≤ Real.sqrt Y₂ ∧ Real.sqrt Y₂ ≤ Real.sqrt Y₁ ∧
      Real.log (Real.sqrt Y₁) ≤ 20 * Real.log (Real.sqrt Y₂) := by
  intro Y₁ Y₂
  have hlogT_ge25 : 25 ≤ Y₁ := by
    have h1 : Real.exp 25 ≤ Y₁ := by
      simpa [Y₁, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
    linarith [Real.add_one_le_exp (25 : ℝ)]
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have h2pi_gt1 : 1 < 2 * Real.pi := by linarith [Real.pi_gt_d2]
  have h2pi_lt_exp3 : 2 * Real.pi < Real.exp 3 := by
    have h8 : (8 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_one_gt_two]
    linarith [Real.pi_lt_d2]
  have hlog2pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos h2pi_gt1
  have hlog2pi_lt3 : Real.log (2 * Real.pi) < 3 := by
    simpa [Real.log_exp] using Real.log_lt_log (by positivity) h2pi_lt_exp3
  have hY₂_eq : Y₂ = Y₁ - Real.log (2 * Real.pi) :=
    Real.log_div hT_pos.ne' (by positivity)
  have hY₂_le : Y₂ ≤ Y₁ := by linarith
  have hY₂_ge4 : 4 ≤ Y₂ := by linarith
  have hsqrt_ge2 : 2 ≤ Real.sqrt Y₂ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt_le : Real.sqrt Y₂ ≤ Real.sqrt Y₁ := Real.sqrt_le_sqrt hY₂_le
  have hY₁_le_sq : Y₁ ≤ Y₂ ^ 2 := by
    have hhalf : (1 / 2 : ℝ) * Y₁ ≤ Y₂ := by linarith
    have hsq1 : ((1 / 2 : ℝ) * Y₁) ^ 2 ≤ Y₂ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hhalf 2
    have hsq2 : Y₁ ≤ ((1 / 2 : ℝ) * Y₁) ^ 2 := by nlinarith
    linarith
  have hsqrt_sq : Real.sqrt Y₁ ≤ (Real.sqrt Y₂) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), ← Real.sqrt_sq (by linarith : 0 ≤ Y₂)]
    exact Real.sqrt_le_sqrt hY₁_le_sq
  have hlog_sqrt : Real.log (Real.sqrt Y₁) ≤ 20 * Real.log (Real.sqrt Y₂) := by
    have h1 : Real.log (Real.sqrt Y₁) ≤ Real.log ((Real.sqrt Y₂) ^ 2) :=
      Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsqrt_sq
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog_nn : 0 ≤ Real.log (Real.sqrt Y₂) := Real.log_nonneg (by linarith)
    linarith
  exact ⟨hY₂_le, hsqrt_ge2, hsqrt_le, hlog_sqrt⟩

private lemma kirilaDirichletSum_eq_of_two_le {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T)
    {l j : ℕ} (hl : 2 ≤ l) (t : ℝ) :
    kirilaDirichletSum (Real.log T) l j T t =
      kirilaDirichletSum (Real.log (T / (2 * Real.pi))) l j T t := by
  have hT1 : 1 < T := lt_of_lt_of_le
    (lt_trans one_lt_two (lt_trans Real.exp_one_gt_two (Real.exp_lt_exp.mpr
      (lt_trans one_lt_two (lt_trans Real.exp_one_gt_two (Real.exp_lt_exp.mpr (by norm_num))))))) hT
  have hY₂_le : Real.log (T / (2 * Real.pi)) ≤ Real.log T :=
    (sqrt_log_sub_two_pi_bounds hT).1
  have hlog_lt : Real.log T < T ^ kirilaAlpha 1 T := log_lt_rpow_kirilaAlpha_one hT
  rw [kirilaDirichletSum_def, kirilaDirichletSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_gt : T ^ kirilaAlpha (l - 1) T < (n : ℝ) :=
    Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hn).1
  have hpow_le : T ^ kirilaAlpha 1 T ≤ T ^ kirilaAlpha (l - 1) T :=
    Real.rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono (by omega) T)
  have hY₁_lt_n : Real.log T < (n : ℝ) := hlog_lt.trans (hpow_le.trans_lt hn_gt)
  have hY₂_lt_n : Real.log (T / (2 * Real.pi)) < (n : ℝ) := hY₂_le.trans_lt hY₁_lt_n
  have hlam : kirilaLambda (Real.log T) n = kirilaLambda (Real.log (T / (2 * Real.pi))) n := by
    by_cases hp : n.Prime
    · rw [kirilaLambda_prime hp, kirilaLambda_prime hp]
    · have hfalse : ∀ Y : ℝ, Y < (n : ℝ) →
          ¬ (n.Prime ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2 ∧ (n : ℝ) ≤ Y) := by
        rintro Y hYn (hp' | ⟨p, _, _, hle⟩)
        · exact hp hp'
        · linarith
      rw [kirilaLambda_def, kirilaLambda_def,
        ite_eq_right (hfalse _ hY₁_lt_n), ite_eq_right (hfalse _ hY₂_lt_n)]
  rw [kirilaWeight_def, kirilaWeight_def, hlam]

private lemma kirilaDirichletSum_one_sub_le_five {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T)
    {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    kirilaDirichletSum (Real.log T) 1 j T t -
        kirilaDirichletSum (Real.log (T / (2 * Real.pi))) 1 j T t ≤ 5 := by
  have hT_exp1 : Real.exp 1 < T := lt_of_lt_of_le
    (Real.exp_lt_exp.mpr (lt_trans one_lt_two (lt_trans Real.exp_one_gt_two
      (Real.exp_lt_exp.mpr (by norm_num))))) hT
  have hT1 : 1 < T := lt_trans (lt_trans one_lt_two Real.exp_one_gt_two) hT_exp1
  set Y₁ : ℝ := Real.log T
  set Y₂ : ℝ := Real.log (T / (2 * Real.pi))
  obtain ⟨hY₂_le, hsqrt_ge2, hsqrt_le, hlog_sqrt⟩ := sqrt_log_sub_two_pi_bounds hT
  have hY₂_nn : 0 ≤ Y₂ := by
    have : (0 : ℝ) ≤ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg Y₂, Real.sq_sqrt (by
      by_contra hneg; push Not at hneg
      have h0 : Real.sqrt Y₂ = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
      linarith)]
  rw [kirilaDirichletSum_eq_sum_prime_add_sum_prime_sq Y₁ 1 j hT1 t,
    kirilaDirichletSum_eq_sum_prime_add_sum_prime_sq Y₂ 1 j hT1 t]
  set A : ℕ := ⌊T ^ kirilaAlpha (1 - 1) T⌋₊
  set B : ℕ := ⌊T ^ kirilaAlpha 1 T⌋₊
  have hprime_eq :
      (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        (kirilaWeight Y₁ j T p / Real.sqrt p) * Real.cos (t * Real.log p)) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        (kirilaWeight Y₂ j T p / Real.sqrt p) * Real.cos (t * Real.log p) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    rw [kirilaWeight_def, kirilaWeight_def, kirilaLambda_prime hpp, kirilaLambda_prime hpp]
  set S₁ : Finset ℕ := (Finset.Iic B).filter
    (fun p ↦ p.Prime ∧ p ^ 2 ∈ Finset.Ioc A B ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y₁)
  set S₂ : Finset ℕ := (Finset.Iic B).filter
    (fun p ↦ p.Prime ∧ p ^ 2 ∈ Finset.Ioc A B ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y₂)
  set g : ℝ → ℕ → ℝ := fun Y p ↦
    (kirilaWeight Y j T (p ^ 2) / (p : ℝ)) * Real.cos (t * Real.log ((p ^ 2 : ℕ) : ℝ))
  have hS_sub : S₂ ⊆ S₁ := fun p hp ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hY₂_le⟩
  have hS₂_eq : ∑ p ∈ S₂, g Y₂ p = ∑ p ∈ S₂, g Y₁ p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp2_Y₂ : ((p ^ 2 : ℕ) : ℝ) ≤ Y₂ := (Finset.mem_filter.mp hp).2.2.2
    have hp2_Y₁ : ((p ^ 2 : ℕ) : ℝ) ≤ Y₁ := hp2_Y₂.trans hY₂_le
    dsimp only [g]
    rw [kirilaWeight_def, kirilaWeight_def, kirilaLambda_prime_sq hpp, kirilaLambda_prime_sq hpp,
      ite_eq_left hp2_Y₁, ite_eq_left hp2_Y₂]
  have hsdiff : (∑ p ∈ S₁, g Y₁ p) - ∑ p ∈ S₂, g Y₁ p = ∑ p ∈ S₁ \ S₂, g Y₁ p :=
    (eq_sub_of_add_eq (Finset.sum_sdiff hS_sub)).symm
  have hsub_ioc : S₁ \ S₂ ⊆
      (Finset.Ioc ⌊Real.sqrt Y₂⌋₊ ⌊Real.sqrt Y₁⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
    simp only [S₁, Finset.mem_filter] at hp1
    have hp_prime : p.Prime := hp1.2.1
    have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ Y₁ := hp1.2.2.2
    have hp2_gt : Y₂ < ((p ^ 2 : ℕ) : ℝ) := by
      by_contra hle; push Not at hle
      exact hp2 (Finset.mem_filter.mpr ⟨hp1.1, hp_prime, hp1.2.2.1, hle⟩)
    have hlo : ⌊Real.sqrt Y₂⌋₊ < p := by
      by_contra hle; push Not at hle
      have h1 : (p : ℝ) ≤ Real.sqrt Y₂ :=
        (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.sqrt_nonneg Y₂))
      have h2 : ((p ^ 2 : ℕ) : ℝ) ≤ Y₂ := by
        rw [Nat.cast_pow, ← Real.sq_sqrt hY₂_nn]
        exact pow_le_pow_left₀ (Nat.cast_nonneg p) h1 2
      linarith
    have hhi : p ≤ ⌊Real.sqrt Y₁⌋₊ := by
      refine Nat.le_floor ?_
      rw [← Real.sqrt_sq (Nat.cast_nonneg p), ← Nat.cast_pow]
      exact Real.sqrt_le_sqrt hp2_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hp_prime⟩
  have hterm_le : ∀ p ∈ S₁ \ S₂, g Y₁ p ≤ (1 / 2 : ℝ) * (1 / (p : ℝ)) := by
    intro p hp
    have hp1 := (Finset.mem_sdiff.mp hp).1
    simp only [S₁, Finset.mem_filter] at hp1
    have hpp : p.Prime := hp1.2.1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    have hp2_le_pow : ((p ^ 2 : ℕ) : ℝ) ≤ T ^ kirilaAlpha j T := by
      have h1 : ((p ^ 2 : ℕ) : ℝ) ≤ T ^ kirilaAlpha 1 T :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp1.2.2.1).2).trans (Nat.floor_le (by positivity))
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono hj T))
    have hw_nn : 0 ≤ kirilaWeight Y₁ j T (p ^ 2) := kirilaWeight_nonneg hT1 hp2_le_pow
    have hw_le : kirilaWeight Y₁ j T (p ^ 2) ≤ 1 / 2 :=
      kirilaWeight_prime_sq_le_half hj hT_exp1 hpp
    have hcos : Real.cos (t * Real.log ((p ^ 2 : ℕ) : ℝ)) ≤ 1 := Real.cos_le_one _
    calc
      g Y₁ p ≤ (kirilaWeight Y₁ j T (p ^ 2) / (p : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hcos (div_nonneg hw_nn hp_pos.le)
      _ = kirilaWeight Y₁ j T (p ^ 2) / (p : ℝ) := mul_one _
      _ ≤ (1 / 2 : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hw_le hp_pos.le
      _ = (1 / 2 : ℝ) * (1 / (p : ℝ)) := by ring
  have hmertens := sum_Ioc_prime_one_div_le_ten hsqrt_ge2 hsqrt_le hlog_sqrt
  have hsum_bd : ∑ p ∈ S₁ \ S₂, g Y₁ p ≤ 5 := calc
    ∑ p ∈ S₁ \ S₂, g Y₁ p
      ≤ ∑ p ∈ S₁ \ S₂, (1 / 2 : ℝ) * (1 / (p : ℝ)) := Finset.sum_le_sum hterm_le
    _ ≤ ∑ p ∈ (Finset.Ioc ⌊Real.sqrt Y₂⌋₊ ⌊Real.sqrt Y₁⌋₊).filter Nat.Prime,
          (1 / 2 : ℝ) * (1 / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_ioc fun _ _ _ ↦ by positivity
    _ = (1 / 2 : ℝ) * ∑ p ∈ (Finset.Ioc ⌊Real.sqrt Y₂⌋₊ ⌊Real.sqrt Y₁⌋₊).filter Nat.Prime,
          (1 / (p : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℝ) * 10 := mul_le_mul_of_nonneg_left hmertens (by norm_num)
    _ = 5 := by norm_num
  linarith

/-- **Kirila's pointwise derivative upper bound with `log (T / (2 * π))` prime-square cutoff**:
assuming the Riemann hypothesis, the prime-square truncation in
`kirila_deriv_riemannZeta_upper_bound` may be lowered from `Real.log T` to
`Real.log (T / (2 * Real.pi))` at the cost of a constant factor absorbed into `C₂`. -/
theorem kirila_deriv_riemannZeta_upper_bound_sub_log_two_pi (hRH : RiemannHypothesis) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (M : ℕ), 1 ≤ M →
      ∃ T₀ ≥ Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))), ∀ {T : ℝ}, T₀ ≤ T →
        ∀ {j : ℕ}, 1 ≤ j → j ≤ kirilaJ M T →
          ∀ {ρ : ℂ}, ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
              RiemannZeta.PairCorrelation.zetaZerosIoc T →
            ‖deriv riemannZeta ρ‖ ^ 2 ≤
              C₂ * (Real.log T) ^ 2 *
                Real.exp (C₁ / kirilaAlpha j T +
                  2 * ∑ l ∈ Finset.Icc 1 j,
                    kirilaDirichletSum (Real.log (T / (2 * Real.pi))) l j T ρ.im) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ := kirila_deriv_riemannZeta_upper_bound hRH
  refine ⟨C₁, hC₁, C₂ * Real.exp 10, mul_pos hC₂ (Real.exp_pos 10), fun M hM ↦ ?_⟩
  obtain ⟨T₁, hT₁, hbound⟩ := hmain M hM
  refine ⟨max T₁ (Real.exp (Real.exp 25)), hT₁.trans (le_max_left _ _), ?_⟩
  intro T hT j hj1 hjJ ρ hρ
  have hT_T₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT_exp25 : Real.exp (Real.exp 25) ≤ T := (le_max_right _ _).trans hT
  have hbase := hbound hT_T₁ hj1 hjJ hρ
  set S₁ : ℝ := ∑ l ∈ Finset.Icc 1 j, kirilaDirichletSum (Real.log T) l j T ρ.im
  set S₂ : ℝ := ∑ l ∈ Finset.Icc 1 j,
    kirilaDirichletSum (Real.log (T / (2 * Real.pi))) l j T ρ.im
  have h1_mem : 1 ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨le_rfl, hj1⟩
  have herase_eq :
      (∑ l ∈ (Finset.Icc 1 j).erase 1, kirilaDirichletSum (Real.log T) l j T ρ.im) =
      ∑ l ∈ (Finset.Icc 1 j).erase 1,
        kirilaDirichletSum (Real.log (T / (2 * Real.pi))) l j T ρ.im := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_ne : l ≠ 1 := (Finset.mem_erase.mp hl).1
    have hl_ge1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_erase.mp hl).2).1
    exact kirilaDirichletSum_eq_of_two_le hT_exp25 (by omega) ρ.im
  have hS₁_split : S₁ = kirilaDirichletSum (Real.log T) 1 j T ρ.im +
      ∑ l ∈ (Finset.Icc 1 j).erase 1, kirilaDirichletSum (Real.log T) l j T ρ.im :=
    (Finset.add_sum_erase _ _ h1_mem).symm
  have hS₂_split : S₂ = kirilaDirichletSum (Real.log (T / (2 * Real.pi))) 1 j T ρ.im +
      ∑ l ∈ (Finset.Icc 1 j).erase 1,
        kirilaDirichletSum (Real.log (T / (2 * Real.pi))) l j T ρ.im :=
    (Finset.add_sum_erase _ _ h1_mem).symm
  have hS_le : S₁ ≤ S₂ + 5 := by
    linarith [kirilaDirichletSum_one_sub_le_five hT_exp25 hj1 ρ.im]
  have hexp_le : Real.exp (C₁ / kirilaAlpha j T + 2 * S₁) ≤
      Real.exp (C₁ / kirilaAlpha j T + 2 * S₂) * Real.exp 10 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    ‖deriv riemannZeta ρ‖ ^ 2
      ≤ C₂ * (Real.log T) ^ 2 * Real.exp (C₁ / kirilaAlpha j T + 2 * S₁) := hbase
    _ ≤ C₂ * (Real.log T) ^ 2 * (Real.exp (C₁ / kirilaAlpha j T + 2 * S₂) * Real.exp 10) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (C₂ * Real.exp 10) * (Real.log T) ^ 2 * Real.exp (C₁ / kirilaAlpha j T + 2 * S₂) := by
          ring

private lemma factorial_le_exp_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
    rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne']
  | succ k ih =>
    have ihk := ih (by omega : 1 ≤ k + 1)
    set x : ℝ := ((k + 1 : ℕ) : ℝ)
    have hx_pos : 0 < x := by positivity
    have hx1_pos : 0 < x + 1 := by positivity
    have hexp_step : Real.exp 1 ≤ ((x + 1) / x) ^ (k + 2) := by
      have h1 : x / (x + 1) ≤ Real.exp (-1 / (x + 1)) := by
        have h := Real.add_one_le_exp (-1 / (x + 1))
        have heq : -1 / (x + 1) + 1 = x / (x + 1) := by field_simp [hx1_pos.ne']; ring
        linarith
      have h2 : Real.exp (1 / (x + 1)) ≤ (x + 1) / x := by
        rw [neg_div, Real.exp_neg] at h1
        rw [le_div_iff₀ hx_pos]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (1 / (x + 1)))
        rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
        have hmul2 := mul_le_mul_of_nonneg_right hmul hx1_pos.le
        have heq : Real.exp (1 / (x + 1)) * (x / (x + 1)) * (x + 1) =
            Real.exp (1 / (x + 1)) * x := by field_simp [hx1_pos.ne']
        linarith
      have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) h2 (k + 2)
      rwa [← Real.exp_natCast_mul, show ((k + 2 : ℕ) : ℝ) * (1 / (x + 1)) = 1 by
        have hx_eq : ((k + 2 : ℕ) : ℝ) = x + 1 := by dsimp only [x]; push_cast; ring
        rw [hx_eq, mul_one_div_cancel hx1_pos.ne'] ] at hpow
    have hstep_pow : x * (x / Real.exp 1) ^ (k + 1) ≤
        ((x + 1) / Real.exp 1) ^ (k + 2) := by
      rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hexp_step (pow_nonneg hx_pos.le (k + 2))
      have hcancel : ((x + 1) / x) ^ (k + 2) * x ^ (k + 2) = (x + 1) ^ (k + 2) := by
        rw [← mul_pow, div_mul_cancel₀ _ hx_pos.ne']
      rw [hcancel] at hmul
      calc
        x * x ^ (k + 1) * (Real.exp 1) ^ (k + 2)
          = (Real.exp 1 * x ^ (k + 2)) * (Real.exp 1) ^ (k + 1) := by
              rw [pow_succ, pow_succ]; ring
        _ ≤ (x + 1) ^ (k + 2) * (Real.exp 1) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
    have hcast_succ : ((k + 1 + 1 : ℕ) : ℝ) = x + 1 := by dsimp only [x]; push_cast; ring
    rw [Nat.factorial_succ, Nat.cast_mul, hcast_succ]
    calc
      (x + 1) * ((k + 1).factorial : ℝ)
        ≤ (x + 1) * (Real.exp 1 * x * (x / Real.exp 1) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left ihk hx1_pos.le
      _ = Real.exp 1 * (x + 1) * (x * (x / Real.exp 1) ^ (k + 1)) := by ring
      _ ≤ Real.exp 1 * (x + 1) * ((x + 1) / Real.exp 1) ^ (k + 2) :=
            mul_le_mul_of_nonneg_left hstep_pow (by positivity)

private lemma exists_perm_of_prod_prime_eq {r : ℕ} {q₁ q₂ : Fin r → ℕ}
    (hq₁ : ∀ i, (q₁ i).Prime) (hq₂ : ∀ i, (q₂ i).Prime)
    (hprod : ∏ i, q₁ i = ∏ i, q₂ i) :
    ∃ σ : Equiv.Perm (Fin r), q₁ = q₂ ∘ σ := by
  induction r with
  | zero => exact ⟨1, funext fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    have hdvd_prod : q₁ 0 ∣ ∏ i : Fin (m + 1), q₂ i :=
      hprod ▸ Finset.dvd_prod_of_mem q₁ (Finset.mem_univ 0)
    obtain ⟨j, _, hj_dvd⟩ := (hq₁ 0).prime.exists_mem_finset_dvd hdvd_prod
    have hqj_eq : q₁ 0 = q₂ j :=
      ((Nat.dvd_prime (hq₂ j)).mp hj_dvd).resolve_left (hq₁ 0).ne_one
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
    let q₂' : Fin (m + 1) → ℕ := q₂ ∘ τ
    have hq₂'_zero : q₂' 0 = q₁ 0 := by simp [q₂', τ, hqj_eq]
    have hq₂'_prime : ∀ i, (q₂' i).Prime := fun i ↦ hq₂ (τ i)
    have hprod' : ∏ i, q₁ i = ∏ i, q₂' i := hprod.trans (Equiv.prod_comp τ q₂).symm
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hq₂'_zero] at hprod'
    have hprod_tail : (∏ i : Fin m, q₁ i.succ) = ∏ i : Fin m, q₂' i.succ :=
      mul_left_cancel₀ (hq₁ 0).ne_zero hprod'
    obtain ⟨σ', hσ'⟩ := ih (fun i ↦ hq₁ i.succ) (fun i ↦ hq₂'_prime i.succ) hprod_tail
    let σ₀ : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.cases 0 (fun i ↦ (σ' i).succ)
        invFun := Fin.cases 0 (fun i ↦ (σ'.symm i).succ)
        left_inv := fun i ↦ Fin.cases rfl (fun k ↦ by simp) i
        right_inv := fun i ↦ Fin.cases rfl (fun k ↦ by simp) i }
    refine ⟨τ * σ₀, funext fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i⟩
    · change q₁ 0 = q₂' (σ₀ 0)
      simp [σ₀, hq₂'_zero]
    · simpa [σ₀, q₂'] using congr_fun hσ' k

private lemma prod_natCast_cpow_eq {r : ℕ} (q : Fin r → ℕ) (z : ℂ) :
    (∏ i : Fin r, ((q i : ℂ) ^ z)) = ((∏ i : Fin r, q i : ℕ) : ℂ) ^ z := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ih (fun i ↦ q i.succ), Nat.cast_mul,
      ← Complex.ofReal_natCast (q 0),
      ← Complex.ofReal_mul_cpow (Nat.cast_nonneg (q 0)) _ z, Complex.ofReal_natCast]

private lemma exists_prime_dirichlet_pow_expansion {P : Finset ℕ} {B r : ℕ}
    (hP_prime : ∀ p ∈ P, p.Prime) (hP_le : ∀ p ∈ P, p ≤ B)
    {a : ℕ → ℝ} (ha_nn : ∀ p ∈ P, 0 ≤ a p) :
    ∃ c : ℕ → ℝ,
      (∀ n ∈ Finset.Icc 1 (B ^ r), 0 ≤ c n) ∧
      (∀ t : ℝ, (∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ r =
        ∑ n ∈ Finset.Icc 1 (B ^ r), ((c n : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) ∧
      (∑ n ∈ Finset.Icc 1 (B ^ r), (c n) ^ 2 ≤
        (r.factorial : ℝ) * (∑ p ∈ P, (a p) ^ 2) ^ r) := by
  let F : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ P
  let c : ℕ → ℝ := fun n ↦ ∑ q ∈ F.filter (fun q ↦ ∏ i, q i = n), ∏ i, a (q i)
  have hmaps : ∀ q ∈ F, (∏ i, q i) ∈ Finset.Icc 1 (B ^ r) := fun q hq ↦ by
    have hqP : ∀ i, q i ∈ P := Fintype.mem_piFinset.mp hq
    have hlo : 1 ≤ ∏ i, q i :=
      Finset.one_le_prod fun i _ ↦ (hP_prime _ (hqP i)).one_le
    have hhi : ∏ i, q i ≤ B ^ r :=
      (Finset.prod_le_prod fun i _ ↦ hP_le _ (hqP i)).trans_eq (by simp)
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro n _
    exact Finset.sum_nonneg fun q hq ↦
      Finset.prod_nonneg fun i _ ↦
        ha_nn _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hq).1 i)
  · intro t
    rw [Finset.sum_pow' P (fun p ↦ ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) r]
    change (∑ q ∈ F, ∏ i : Fin r, (((a (q i) : ℝ) : ℂ) * (q i : ℂ) ^ (-(t : ℂ) * Complex.I))) = _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [c]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod, prod_natCast_cpow_eq,
      (Finset.mem_filter.mp hq).2]
  · have hcard_le : ∀ n : ℕ, (F.filter (fun q ↦ ∏ i, q i = n)).card ≤ r.factorial := fun n ↦ by
      set Fn := F.filter (fun q ↦ ∏ i, q i = n)
      by_cases hne : Fn.Nonempty
      · obtain ⟨q₀, hq₀⟩ := hne
        obtain ⟨hq₀F, hq₀_prod⟩ := Finset.mem_filter.mp hq₀
        have hq₀_prime : ∀ i, (q₀ i).Prime :=
          fun i ↦ hP_prime _ (Fintype.mem_piFinset.mp hq₀F i)
        have hsub : Fn ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin r) ↦ q₀ ∘ σ) :=
          fun q hq ↦ by
            obtain ⟨hqF, hq_prod⟩ := Finset.mem_filter.mp hq
            have hq_prime : ∀ i, (q i).Prime :=
              fun i ↦ hP_prime _ (Fintype.mem_piFinset.mp hqF i)
            obtain ⟨σ, hσ⟩ := exists_perm_of_prod_prime_eq hq_prime hq₀_prime
              (hq_prod.trans hq₀_prod.symm)
            exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ.symm⟩
        calc
          Fn.card ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin r) ↦ q₀ ∘ σ)).card :=
            Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin r))).card := Finset.card_image_le
          _ = r.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hterm_sq : ∀ n ∈ Finset.Icc 1 (B ^ r),
        (c n) ^ 2 ≤ (r.factorial : ℝ) *
          ∑ q ∈ F.filter (fun q ↦ ∏ i, q i = n), ∏ i, (a (q i)) ^ 2 := fun n _ ↦ by
      set Fn := F.filter (fun q ↦ ∏ i, q i = n)
      have hcs : (∑ q ∈ Fn, ∏ i, a (q i)) ^ 2 ≤
          (Fn.card : ℝ) * ∑ q ∈ Fn, (∏ i, a (q i)) ^ 2 := sq_sum_le_card_mul_sum_sq
      have hsq_prod : (∑ q ∈ Fn, (∏ i, a (q i)) ^ 2) = ∑ q ∈ Fn, ∏ i, (a (q i)) ^ 2 :=
        Finset.sum_congr rfl fun q _ ↦ (Finset.prod_pow _ 2 _).symm
      rw [hsq_prod] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard_le n))
        (Finset.sum_nonneg fun q _ ↦ Finset.prod_nonneg fun i _ ↦ sq_nonneg _))
    calc
      ∑ n ∈ Finset.Icc 1 (B ^ r), (c n) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 (B ^ r), (r.factorial : ℝ) *
            ∑ q ∈ F.filter (fun q ↦ ∏ i, q i = n), ∏ i, (a (q i)) ^ 2 :=
              Finset.sum_le_sum hterm_sq
      _ = (r.factorial : ℝ) * ∑ n ∈ Finset.Icc 1 (B ^ r),
            ∑ q ∈ F.filter (fun q ↦ ∏ i, q i = n), ∏ i, (a (q i)) ^ 2 :=
              (Finset.mul_sum _ _ _).symm
      _ = (r.factorial : ℝ) * ∑ q ∈ F, ∏ i, (a (q i)) ^ 2 := by
            rw [Finset.sum_fiberwise_of_maps_to hmaps]
      _ = (r.factorial : ℝ) * (∑ p ∈ P, (a p) ^ 2) ^ r := by
            rw [← Finset.sum_pow' P (fun p ↦ (a p) ^ 2) r]

private lemma natCast_cpow_mul_star_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (t : ℝ) :
    (b : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((a : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      ((a : ℂ) / (b : ℂ)) ^ (Complex.I * (t : ℂ)) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hx : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos ha_pos hb_pos
  have hb_eq : (b : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (((-(t * Real.log b)) : ℝ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hb_pos.le]
    congr 1; push_cast; ring
  have ha_eq : (a : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (((-(t * Real.log a)) : ℝ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log ha_pos.le]
    congr 1; push_cast; ring
  have hdiv_eq : ((a : ℂ) / (b : ℂ)) ^ (Complex.I * (t : ℂ)) =
      Complex.exp (((Real.log ((a : ℝ) / (b : ℝ)) * t) : ℝ) * Complex.I) := by
    rw [← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b, ← Complex.ofReal_div,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le]
    congr 1; push_cast; ring
  rw [hb_eq, ha_eq, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, hdiv_eq,
    Real.log_div ha_pos.ne' hb_pos.ne']
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma exists_sum_zetaZeros_norm_dirichletPoly_sq_le (hRH : RiemannHypothesis) :
    ∃ C_MV > 0, ∀ {T : ℝ}, 10 ≤ T → ∀ {U : ℕ}, 1 ≤ U →
      (U : ℝ) ^ 2 * Real.log T ≤ T → ∀ {c : ℕ → ℝ}, (∀ n ∈ Finset.Icc 1 U, 0 ≤ c n) →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖∑ n ∈ Finset.Icc 1 U,
              ((c n : ℝ) : ℂ) * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)‖ ^ 2 ≤
          C_MV * T * Real.log T * ∑ n ∈ Finset.Icc 1 U, (c n) ^ 2 := by
  obtain ⟨C_GL, hC_GL, hGL⟩ := gonek_kirila_landau_zero_exp_sum hRH
  refine ⟨12 + C_GL, by positivity, fun {T} hT {U} _hU hUT {c} hc ↦ ?_⟩
  set Z := RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
    RiemannZeta.PairCorrelation.zetaZerosIoc T
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hzc_diff_le : RiemannZeta.PairCorrelation.zeroCount (2 * T) -
      RiemannZeta.PairCorrelation.zeroCount T ≤ 12 * T * Real.log T := by
    have h2T_ge10 : 10 ≤ 2 * T := by linarith
    have hzc2T := zeroCount_le_three_mul_log h2T_ge10
    have hzcT_nn := RiemannZeta.PairCorrelation.zeroCount_nonneg T
    have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T :=
      (Real.log_le_log (by positivity) (by nlinarith : 2 * T ≤ T ^ 2)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    have hmul : 3 * (2 * T) * Real.log (2 * T) ≤ 12 * T * Real.log T :=
      (mul_le_mul_of_nonneg_left hlog2T (by positivity)).trans_eq (by ring)
    linarith
  have hpt_expand : ∀ t : ℝ,
      ‖∑ n ∈ Finset.Icc 1 U, ((c n : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 =
        ∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc 1 U,
          c b * c a * (((a : ℂ) / (b : ℂ)) ^ (Complex.I * (t : ℂ))).re := fun t ↦ by
    set D : ℂ := ∑ n ∈ Finset.Icc 1 U, ((c n : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
    have hnorm_re : ‖D‖ ^ 2 = (D * star D).re := by
      have h1 : ((‖D‖ ^ 2 : ℝ) : ℂ) = D * star D := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      exact (Complex.ofReal_re (‖D‖ ^ 2)).symm.trans (congrArg Complex.re h1)
    rw [hnorm_re]
    dsimp only [D]
    rw [star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hmul_eq : (((c b : ℝ) : ℂ) * (b : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          (((c a : ℝ) : ℂ) * (starRingEnd ℂ) ((a : ℂ) ^ (-(t : ℂ) * Complex.I))) =
        ((c b * c a : ℝ) : ℂ) *
          ((b : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((a : ℂ) ^ (-(t : ℂ) * Complex.I))) := by
      rw [Complex.star_def]; push_cast; ring
    rw [hmul_eq, natCast_cpow_mul_star_eq ha1 hb1 t, Complex.re_ofReal_mul]
  have hswap :
      (∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖∑ n ∈ Finset.Icc 1 U, ((c n : ℝ) : ℂ) * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)‖ ^ 2) =
        ∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc 1 U,
          c b * c a * (∑ ρ ∈ Z,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
              ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)).re := by
    simp_rw [hpt_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hre : ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
        ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)).re =
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          (((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)).re := by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [hre]; ring
  have hexp_re_le : ∀ a ∈ Finset.Icc 1 U, ∀ b ∈ Finset.Icc 1 U,
      (∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
          ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)).re ≤
        (if a = b then 12 * T * Real.log T else 0) +
          C_GL * (U : ℝ) * (Real.log T) ^ 2 := fun a ha b hb ↦ by
    obtain ⟨ha1, haU⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hbU⟩ := Finset.mem_Icc.mp hb
    have hbd := hGL (by linarith : 2 ≤ T) ha1 hb1
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte] at hbd ⊢
      have heq0 : (∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
            ((b : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)) -
          ((RiemannZeta.PairCorrelation.zeroCount (2 * T) -
            RiemannZeta.PairCorrelation.zeroCount T : ℝ) : ℂ) = 0 :=
        norm_le_zero_iff.mp hbd
      have hre_eq : (∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
          ((b : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)).re =
          RiemannZeta.PairCorrelation.zeroCount (2 * T) -
            RiemannZeta.PairCorrelation.zeroCount T := by
        rw [sub_eq_zero.mp heq0, Complex.ofReal_re]
      rw [hre_eq]
      linarith [show 0 ≤ C_GL * (U : ℝ) * (Real.log T) ^ 2 by positivity]
    · simp only [hab, ↓reduceIte, zero_add] at hbd ⊢
      set m_ab : ℝ := if b < a then
          -(T / (2 * Real.pi)) *
            (vonMangoldtReal ((a : ℝ) / (b : ℝ)) / Real.sqrt ((a : ℝ) / (b : ℝ)))
        else
          -(T / (2 * Real.pi)) *
            (vonMangoldtReal ((b : ℝ) / (a : ℝ)) / Real.sqrt ((b : ℝ) / (a : ℝ)))
      have hm_le0 : m_ab ≤ 0 := by
        dsimp only [m_ab]
        split_ifs <;> exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by positivity))
          (div_nonneg (vonMangoldtReal_nonneg _) (Real.sqrt_nonneg _))
      have hbd' : ‖(∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
          ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)) - ((m_ab : ℝ) : ℂ)‖ ≤
          C_GL * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by
        simpa only [m_ab, apply_ite Complex.ofReal] using hbd
      have hre_diff : (∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
          ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)).re - m_ab ≤
          C_GL * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 := by
        have h1 := Complex.re_le_norm
          ((∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
            ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)) - ((m_ab : ℝ) : ℂ))
        simpa using h1.trans hbd'
      have hsqrt_le : Real.sqrt ((a : ℝ) * b) ≤ (U : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg U)]
        refine Real.sqrt_le_sqrt ?_
        have haU' : (a : ℝ) ≤ U := Nat.cast_le.mpr haU
        have hbU' : (b : ℝ) ≤ U := Nat.cast_le.mpr hbU
        exact (mul_le_mul haU' hbU' (Nat.cast_nonneg b) (Nat.cast_nonneg U)).trans_eq (sq _).symm
      have hmul_le : C_GL * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 ≤
          C_GL * (U : ℝ) * (Real.log T) ^ 2 := by gcongr
      linarith
  rw [hswap]
  have hstep1 :
      (∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc 1 U,
          c b * c a * (∑ ρ ∈ Z,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) *
              ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)).re) ≤
        ∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc 1 U,
          c b * c a * ((if a = b then 12 * T * Real.log T else 0) +
            C_GL * (U : ℝ) * (Real.log T) ^ 2) :=
    Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun a ha ↦
      mul_le_mul_of_nonneg_left (hexp_re_le a ha b hb) (mul_nonneg (hc b hb) (hc a ha))
  have hdiag_eval :
      (∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc 1 U,
          c b * c a * (if a = b then 12 * T * Real.log T else 0)) =
        12 * T * Real.log T * ∑ n ∈ Finset.Icc 1 U, (c n) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hinner : (∑ a ∈ Finset.Icc 1 U,
        c b * c a * (if a = b then 12 * T * Real.log T else 0)) =
        ∑ a ∈ Finset.Icc 1 U, if a = b then 12 * T * Real.log T * (c b) ^ 2 else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by split_ifs with h <;> [subst h; skip] <;> ring
    rw [hinner, Finset.sum_ite_eq', ite_eq_left hb]
  have hoff_eval :
      (∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc 1 U,
          c b * c a * (C_GL * (U : ℝ) * (Real.log T) ^ 2)) =
        C_GL * (U : ℝ) * (Real.log T) ^ 2 * (∑ n ∈ Finset.Icc 1 U, c n) ^ 2 := by
    have h1 : ∀ b ∈ Finset.Icc 1 U,
        (∑ a ∈ Finset.Icc 1 U, c b * c a * (C_GL * (U : ℝ) * (Real.log T) ^ 2)) =
          c b * (C_GL * (U : ℝ) * (Real.log T) ^ 2) * ∑ a ∈ Finset.Icc 1 U, c a := fun b _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    have h2 : (∑ b ∈ Finset.Icc 1 U, c b * (C_GL * (U : ℝ) * (Real.log T) ^ 2)) =
        (C_GL * (U : ℝ) * (Real.log T) ^ 2) * ∑ b ∈ Finset.Icc 1 U, c b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h2]; ring
  have hcs_c : (∑ n ∈ Finset.Icc 1 U, c n) ^ 2 ≤ (U : ℝ) * ∑ n ∈ Finset.Icc 1 U, (c n) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 U) (f := c)
    simpa [Nat.card_Icc] using h
  have hoff_le : C_GL * (U : ℝ) * (Real.log T) ^ 2 * (∑ n ∈ Finset.Icc 1 U, c n) ^ 2 ≤
      C_GL * T * Real.log T * ∑ n ∈ Finset.Icc 1 U, (c n) ^ 2 := by
    calc
      C_GL * (U : ℝ) * (Real.log T) ^ 2 * (∑ n ∈ Finset.Icc 1 U, c n) ^ 2
        ≤ C_GL * (U : ℝ) * (Real.log T) ^ 2 * ((U : ℝ) * ∑ n ∈ Finset.Icc 1 U, (c n) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs_c (by positivity)
      _ = C_GL * ((U : ℝ) ^ 2 * Real.log T) * Real.log T * ∑ n ∈ Finset.Icc 1 U, (c n) ^ 2 := by
            ring
      _ ≤ C_GL * T * Real.log T * ∑ n ∈ Finset.Icc 1 U, (c n) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUT hC_GL.le) hlogT_pos.le)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsplit_sum :
      (∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc 1 U,
          c b * c a * ((if a = b then 12 * T * Real.log T else 0) +
            C_GL * (U : ℝ) * (Real.log T) ^ 2)) =
        (∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc 1 U,
            c b * c a * (if a = b then 12 * T * Real.log T else 0)) +
          ∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc 1 U,
            c b * c a * (C_GL * (U : ℝ) * (Real.log T) ^ 2) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  linarith

private lemma kirilaJ_le_two_mul_log_log_sq {M : ℕ} (hM : 1 ≤ M) {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T)
    (hu1 : 1 ≤ Real.log (Real.log T)) :
    (kirilaJ M T : ℝ) ≤ 2 * (Real.log (Real.log T)) ^ 2 := by
  have hj2 : 2 ≤ kirilaJ M T := two_le_kirilaJ hT
  have halpha_bd : kirilaAlpha (kirilaJ M T) T ≤ 2 := by
    have h1 := kirilaAlpha_le_twenty_mul hT le_rfl
    have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 10 := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM))
    linarith
  rw [kirilaAlpha_of_pos (by omega) T, div_le_iff₀ (by positivity)] at halpha_bd
  have hpow20 : ∀ k : ℕ, 1 ≤ k → ((k + 1 : ℕ) : ℝ) ≤ (20 : ℝ) ^ k := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction d with
    | zero => norm_num
    | succ d ih =>
      have ihd := ih (by omega : 1 ≤ d + 1)
      rw [pow_succ']
      push_cast at ihd ⊢
      linarith
  have hk_eq : kirilaJ M T - 1 + 1 = kirilaJ M T := by omega
  have hcast_le := hpow20 (kirilaJ M T - 1) (by omega)
  rw [hk_eq] at hcast_le
  exact hcast_le.trans halpha_bd

private lemma kirila_block_one_prime_and_sq_bounds {T Y : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hT_u0 : Real.exp (Real.exp
      (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))) ≤ T)
    (hY : Y ≤ Real.log T) :
    let u := Real.log (Real.log T)
    let B := ⌊T ^ kirilaAlpha 1 T⌋₊
    let P₁ := (Finset.Ioc 1 B).filter Nat.Prime
    10 ≤ T ∧ 600 ≤ u ∧ 1 ≤ B ∧
      (∀ p ∈ P₁, 0 ≤ kirilaWeight Y m T p / Real.sqrt p) ∧
      (∑ p ∈ P₁, (kirilaWeight Y m T p / Real.sqrt p) ^ 2 ≤ (5 / 4 : ℝ) * u) ∧
      (∀ t : ℝ, kirilaAlpha 1 T ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y 1 m T t| →
        (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ) <
          ‖∑ p ∈ P₁, ((kirilaWeight Y m T p / Real.sqrt p : ℝ) : ℂ) *
            (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖) := by
  intro u B P₁
  set u₀ : ℝ := max 600 (4 * |EulerProduct.meisselMertensConstant| + 100)
  have hu₀_ge600 : 600 ≤ u₀ := le_max_left _ _
  have hu₀_b : 4 * |EulerProduct.meisselMertensConstant| + 100 ≤ u₀ := le_max_right _ _
  have hlogT_ge_exp : Real.exp u₀ ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_u0
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge_exp
  have hu_ge_u₀ : u₀ ≤ u := by
    simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT_ge_exp
  have hu_ge600 : 600 ≤ u := hu₀_ge600.trans hu_ge_u₀
  have hu_pos : 0 < u := by linarith
  have hb_le : |EulerProduct.meisselMertensConstant| + 16 ≤ u / 4 := by linarith
  have hlogT_ge600 : 600 ≤ Real.log T := by
    linarith [Real.add_one_le_exp u₀]
  have hT_ge10 : 10 ≤ T := by
    have he3 : (10 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    have hexp_le : Real.exp 3 ≤ Real.exp (Real.exp u₀) :=
      Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp u₀])
    linarith
  have hT_exp1 : Real.exp 1 < T := by linarith [Real.exp_one_lt_d9]
  have hT1 : 1 < T := by linarith
  have halpha1 : kirilaAlpha 1 T = 1 / u ^ 2 := by
    rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero]
  set z : ℝ := T ^ kirilaAlpha 1 T
  have hz_log : Real.log z = Real.log T / u ^ 2 := by
    dsimp only [z]; rw [Real.log_rpow (by linarith), halpha1, one_div_mul_eq_div]
  have hexp_u_cubic : u ^ 3 / 6 ≤ Real.log T := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 4
    have hsingle : u ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
    have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    have hexp_eq : Real.exp u = Real.log T := Real.exp_log hlogT_pos
    linarith
  have hz_log_ge100 : 100 ≤ Real.log z := by
    rw [hz_log, le_div_iff₀ (sq_pos_of_pos hu_pos)]
    nlinarith
  have hz_ge2 : 2 ≤ z := by
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hz_pos : 0 < z := Real.rpow_pos_of_pos (by linarith) _
    by_contra hlt; push Not at hlt
    have := Real.log_le_log hz_pos hlt.le
    linarith
  have hB1 : 1 ≤ B := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ z))
  have hP₁_eq_Icc : P₁ = (Finset.Icc 1 B).filter Nat.Prime := by
    ext p
    simp only [P₁, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h1.le, h2⟩, hp⟩,
      fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.one_lt, h2⟩, hp⟩⟩
  have ha_nn : ∀ p ∈ P₁, 0 ≤ kirilaWeight Y m T p / Real.sqrt p := fun p hp ↦ by
    have hpB : p ≤ B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp_le_pow : (p : ℝ) ≤ T ^ kirilaAlpha m T :=
      ((Nat.cast_le.mpr hpB).trans (Nat.floor_le (by positivity))).trans
        (Real.rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono hm T))
    exact div_nonneg (kirilaWeight_nonneg hT1 hp_le_pow) (Real.sqrt_nonneg _)
  have hsum_sq_le : ∑ p ∈ P₁, (kirilaWeight Y m T p / Real.sqrt p) ^ 2 ≤ (5 / 4 : ℝ) * u := by
    have hterm : ∀ p ∈ P₁, (kirilaWeight Y m T p / Real.sqrt p) ^ 2 ≤ 1 / (p : ℝ) :=
      fun p hp ↦ by
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hw_nn : 0 ≤ kirilaWeight Y m T p := by
          have hpB : p ≤ B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
          have hp_le_pow : (p : ℝ) ≤ T ^ kirilaAlpha m T :=
            ((Nat.cast_le.mpr hpB).trans (Nat.floor_le (by positivity))).trans
              (Real.rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono hm T))
          exact kirilaWeight_nonneg hT1 hp_le_pow
        have hw_le1 : kirilaWeight Y m T p ≤ 1 := kirilaWeight_prime_le_one hm hT_exp1 hpp
        have hdiv_le : kirilaWeight Y m T p / Real.sqrt p ≤ 1 / Real.sqrt p :=
          div_le_div_of_nonneg_right hw_le1 (Real.sqrt_nonneg _)
        have hsq := pow_le_pow_left₀ (ha_nn p hp) hdiv_le 2
        rwa [div_pow (1 : ℝ), one_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at hsq
    have hmert_z := (abs_le.mp
      (EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hz_ge2)).2
    have hz_log_le : Real.log z ≤ Real.log T := by
      rw [hz_log]; exact div_le_self hlogT_pos.le (by nlinarith)
    have hllz_le : Real.log (Real.log z) ≤ u :=
      Real.log_le_log (by linarith) hz_log_le
    have herr_z : 15 / Real.log z ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hmert_b : EulerProduct.meisselMertensConstant ≤
        |EulerProduct.meisselMertensConstant| := le_abs_self _
    calc
      ∑ p ∈ P₁, (kirilaWeight Y m T p / Real.sqrt p) ^ 2
        ≤ ∑ p ∈ P₁, (1 / (p : ℝ)) := Finset.sum_le_sum hterm
      _ = ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ)) := by rw [hP₁_eq_Icc]
      _ ≤ (5 / 4 : ℝ) * u := by linarith
  refine ⟨hT_ge10, hu_ge600, hB1, ha_nn, hsum_sq_le, fun t hlarge ↦ ?_⟩
  have hthresh : kirilaAlpha 1 T ^ (-(3 / 4 : ℝ)) = u ^ (3 / 2 : ℝ) := by
    rw [halpha1, one_div, ← Real.rpow_natCast u 2, ← Real.rpow_neg hu_pos.le,
      ← Real.rpow_mul hu_pos.le]
    congr 1; norm_num
  rw [hthresh] at hlarge
  have hfl0 : ⌊T ^ kirilaAlpha (1 - 1) T⌋₊ = 1 := by
    rw [Nat.sub_self, kirilaAlpha_zero_left, Real.rpow_zero, Nat.floor_one]
  have hdecomp := kirilaDirichletSum_eq_sum_prime_add_sum_prime_sq Y 1 m hT1 t
  rw [hfl0] at hdecomp
  set primePart : ℝ := ∑ p ∈ P₁,
    (kirilaWeight Y m T p / Real.sqrt p) * Real.cos (t * Real.log p)
  set S_sq : Finset ℕ := (Finset.Iic B).filter
    (fun p ↦ p.Prime ∧ p ^ 2 ∈ Finset.Ioc 1 B ∧ ((p ^ 2 : ℕ) : ℝ) ≤ Y)
  set sqPart : ℝ := ∑ p ∈ S_sq,
    (kirilaWeight Y m T (p ^ 2) / (p : ℝ)) * Real.cos (t * Real.log ((p ^ 2 : ℕ) : ℝ))
  have hsq_abs_le : |sqPart| ≤ (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ) := by
    set x : ℝ := Real.sqrt (Real.log T)
    have hx_ge2 : 2 ≤ x := by
      dsimp only [x]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsub_x : S_sq ⊆ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := fun p hp ↦ by
      simp only [S_sq, Finset.mem_filter] at hp
      have hpp : p.Prime := hp.2.1
      have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ Real.log T := hp.2.2.2.trans hY
      have hp_le_fl : p ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        dsimp only [x]
        rw [← Real.sqrt_sq (Nat.cast_nonneg p), ← Nat.cast_pow]
        exact Real.sqrt_le_sqrt hp2_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hp_le_fl⟩, hpp⟩
    have hsq_term : ∀ p ∈ S_sq,
        |(kirilaWeight Y m T (p ^ 2) / (p : ℝ)) *
          Real.cos (t * Real.log ((p ^ 2 : ℕ) : ℝ))| ≤ (1 / 2 : ℝ) * (1 / (p : ℝ)) :=
      fun p hp ↦ by
        simp only [S_sq, Finset.mem_filter] at hp
        have hpp : p.Prime := hp.2.1
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
        have hp2_le_pow : ((p ^ 2 : ℕ) : ℝ) ≤ T ^ kirilaAlpha m T :=
          ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hp.2.2.1).2).trans
            (Nat.floor_le (by positivity))).trans
            (Real.rpow_le_rpow_of_exponent_le hT1.le (kirilaAlpha_mono hm T))
        have hw_nn : 0 ≤ kirilaWeight Y m T (p ^ 2) := kirilaWeight_nonneg hT1 hp2_le_pow
        have hw_le : kirilaWeight Y m T (p ^ 2) ≤ 1 / 2 :=
          kirilaWeight_prime_sq_le_half hm hT_exp1 hpp
        rw [abs_mul, abs_of_nonneg (div_nonneg hw_nn hp_pos.le)]
        calc
          (kirilaWeight Y m T (p ^ 2) / (p : ℝ)) *
              |Real.cos (t * Real.log ((p ^ 2 : ℕ) : ℝ))|
            ≤ (kirilaWeight Y m T (p ^ 2) / (p : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (div_nonneg hw_nn hp_pos.le)
          _ ≤ ((1 / 2 : ℝ) / (p : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hw_le hp_pos.le) zero_le_one
          _ = (1 / 2 : ℝ) * (1 / (p : ℝ)) := by ring
    have hx_log : Real.log x = u / 2 := by
      dsimp only [x, u]; rw [Real.log_sqrt hlogT_pos.le]
    have hmert_x := (abs_le.mp
      (EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hx_ge2)).2
    have hllx_le : Real.log (Real.log x) ≤ u := by
      rw [hx_log]
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < u / 2)
      linarith
    have herr_x : 15 / Real.log x ≤ 1 := by
      rw [hx_log, div_le_one (by linarith)]; linarith
    have hmert_b : EulerProduct.meisselMertensConstant ≤
        |EulerProduct.meisselMertensConstant| := le_abs_self _
    have hsum_x_le : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤ 2 * u := by
      linarith
    have hsq_le_u : |sqPart| ≤ u := calc
      |sqPart|
        ≤ ∑ p ∈ S_sq, |(kirilaWeight Y m T (p ^ 2) / (p : ℝ)) *
            Real.cos (t * Real.log ((p ^ 2 : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S_sq, (1 / 2 : ℝ) * (1 / (p : ℝ)) := Finset.sum_le_sum hsq_term
      _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / 2 : ℝ) * (1 / (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_x fun _ _ _ ↦ by positivity
      _ = (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * (2 * u) := mul_le_mul_of_nonneg_left hsum_x_le (by norm_num)
      _ = u := by ring
    have hu_le_u32 : u ≤ (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ) := by
      have h32 : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu_pos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      have hsqrt_ge4 : 4 ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [h32]; nlinarith
    exact hsq_le_u.trans hu_le_u32
  have hprime_gt : (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ) < |primePart| := by
    have habs_add : |kirilaDirichletSum Y 1 m T t| ≤ |primePart| + |sqPart| := by
      rw [hdecomp]; exact abs_add_le _ _
    linarith
  have hprime_re : primePart =
      (∑ p ∈ P₁, ((kirilaWeight Y m T p / Real.sqrt p : ℝ) : ℂ) *
        (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hcpow : (p : ℂ) ^ (-(t : ℂ) * Complex.I) =
        Complex.exp (((-(t * Real.log p) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpp.ne_zero),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
      congr 1; push_cast; ring
    rw [hcpow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  exact hprime_gt.trans_le (hprime_re ▸ Complex.abs_re_le_norm _)

/-- **Kirila's initial-block large-values zero-count bound**: assuming the Riemann hypothesis,
there exists an absolute constant `C > 0` such that for every integer `M ≥ 1`, all sufficiently
large `T`, and all `0 ≤ Y ≤ Real.log T`, the multiplicity-weighted count of zeros `ρ` with
`T < Im ρ ≤ 2 * T` where `|kirilaDirichletSum Y 1 l T ρ.im| > kirilaAlpha 1 T ^ (-3/4)` for some
`1 ≤ l ≤ kirilaJ M T` is bounded by
`C * T * Real.log T * Real.exp (-(Real.log (Real.log T)) ^ 2 / 10)` (Kirila, 2020). -/
theorem kirila_large_values_zero_count_bound (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ (M : ℕ), 1 ≤ M →
      ∃ T₀ ≥ Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))), ∀ {T Y : ℝ}, T₀ ≤ T →
        0 ≤ Y → Y ≤ Real.log T →
          ((RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
              RiemannZeta.PairCorrelation.zetaZerosIoc T).filter
            (fun (ρ : ℂ) ↦ ∃ l ∈ Finset.Icc (1 : ℕ) (kirilaJ M T),
              kirilaAlpha 1 T ^ (-(3 / 4 : ℝ)) <
                |kirilaDirichletSum Y 1 l T ρ.im|)).sum
            (fun (ρ : ℂ) ↦ (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ)) ≤
            C * T * Real.log T * Real.exp (-(Real.log (Real.log T)) ^ 2 / 10) := by
  obtain ⟨C_MV, hC_MV, hMV⟩ := exists_sum_zetaZeros_norm_dirichletPoly_sq_le hRH
  set u₀ : ℝ := max 600 (4 * |EulerProduct.meisselMertensConstant| + 100)
  refine ⟨C_MV, hC_MV, fun M hM ↦ ?_⟩
  refine ⟨max (Real.exp (Real.exp (10 ^ ((M : ℝ) / 2)))) (Real.exp (Real.exp u₀)),
    le_max_left _ _, fun {T Y} hT _hY0 hY ↦ ?_⟩
  have hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := (le_max_left _ _).trans hT
  have hT_u₀ : Real.exp (Real.exp u₀) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT10, hu_ge600, hB1, _, _, _⟩ :=
    kirila_block_one_prime_and_sq_bounds (le_rfl : 1 ≤ 1) hT_u₀ hY
  set u : ℝ := Real.log (Real.log T)
  have hu_pos : 0 < u := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  set B : ℕ := ⌊T ^ kirilaAlpha 1 T⌋₊
  set P₁ : Finset ℕ := (Finset.Ioc 1 B).filter Nat.Prime
  set r : ℕ := Nat.ceil (u ^ 2 / 4)
  have hr_ge : u ^ 2 / 4 ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by nlinarith
    exact_mod_cast this
  have hr_le : (r : ℝ) ≤ (26 / 100 : ℝ) * u ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ u ^ 2 / 4 by positivity)
    nlinarith
  set U : ℕ := B ^ r
  have hU1 : 1 ≤ U := one_le_pow₀ hB1
  have hUT : (U : ℝ) ^ 2 * Real.log T ≤ T := by
    have hT_pos : 0 < T := by linarith
    have halpha1 : kirilaAlpha 1 T = 1 / u ^ 2 := by
      rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero]
    have hB_le : (B : ℝ) ≤ T ^ kirilaAlpha 1 T := Nat.floor_le (by positivity)
    have hU_le : (U : ℝ) ≤ T ^ (3 / 10 : ℝ) := by
      calc
        (U : ℝ) = (B : ℝ) ^ r := by dsimp only [U]; push_cast; rfl
        _ ≤ (T ^ kirilaAlpha 1 T) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le r
        _ = T ^ (kirilaAlpha 1 T * (r : ℝ)) := by
              rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hT_pos.le]
        _ ≤ T ^ (3 / 10 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              rw [halpha1, one_div_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hu_pos)]
              nlinarith
    have hU2_le : (U : ℝ) ^ 2 ≤ T ^ (3 / 5 : ℝ) := by
      calc
        (U : ℝ) ^ 2 ≤ (T ^ (3 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg U) hU_le 2
        _ = T ^ (3 / 5 : ℝ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]
              congr 1; norm_num
    have hlogT_ge400 : 400 ≤ Real.log T := by
      have h1 : Real.exp u₀ ≤ Real.log T := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_u₀
      have h2 : 600 ≤ u₀ := le_max_left _ _
      linarith [Real.add_one_le_exp u₀]
    have hlog_le_rpow : Real.log T ≤ T ^ (2 / 5 : ℝ) := by
      rw [Real.rpow_def_of_pos hT_pos]
      have hquad := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log T * (2 / 5) by positivity)
      nlinarith
    calc
      (U : ℝ) ^ 2 * Real.log T ≤ T ^ (3 / 5 : ℝ) * T ^ (2 / 5 : ℝ) :=
        mul_le_mul hU2_le hlog_le_rpow hlogT_pos.le (by positivity)
      _ = T := by
        rw [← Real.rpow_add hT_pos, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one]
  set Z := RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
    RiemannZeta.PairCorrelation.zetaZerosIoc T
  let D : ℕ → ℝ → ℂ := fun m t ↦
    ∑ p ∈ P₁, ((kirilaWeight Y m T p / Real.sqrt p : ℝ) : ℂ) *
      (p : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hρ_indicator : ∀ ρ ∈ Z.filter (fun (ρ : ℂ) ↦ ∃ l ∈ Finset.Icc (1 : ℕ) (kirilaJ M T),
        kirilaAlpha 1 T ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y 1 l T ρ.im|),
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) ≤
        ∑ m ∈ Finset.Icc (1 : ℕ) (kirilaJ M T),
          (4 / u ^ 3) ^ r *
            ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D m ρ.im) ^ r‖ ^ 2) := by
    intro ρ hρ
    obtain ⟨_, m, hm_mem, hm_gt⟩ := Finset.mem_filter.mp hρ
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem).1
    have hnorm_gt := (kirila_block_one_prime_and_sq_bounds hm1 hT_u₀ hY).2.2.2.2.2 ρ.im hm_gt
    have hpow_r : ((1 / 2 : ℝ) * u ^ (3 / 2 : ℝ)) ^ r < ‖D m ρ.im‖ ^ r :=
      pow_lt_pow_left₀ hnorm_gt (by positivity) (by omega)
    have hpow_2r : (((1 / 2 : ℝ) * u ^ (3 / 2 : ℝ)) ^ r) ^ 2 < (‖D m ρ.im‖ ^ r) ^ 2 :=
      pow_lt_pow_left₀ hpow_r (by positivity) (by decide)
    have hlhs_eq : (((1 / 2 : ℝ) * u ^ (3 / 2 : ℝ)) ^ r) ^ 2 = (u ^ 3 / 4) ^ r := by
      rw [pow_right_comm, mul_pow]
      congr 1
      have hsq : (u ^ (3 / 2 : ℝ)) ^ 2 = u ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu_pos.le,
          show (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hsq]; ring
    rw [hlhs_eq, ← norm_pow] at hpow_2r
    have h1_le : 1 ≤ (4 / u ^ 3) ^ r * ‖(D m ρ.im) ^ r‖ ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left hpow_2r (show 0 < (4 / u ^ 3) ^ r by positivity)
      have hcancel : (4 / u ^ 3) ^ r * (u ^ 3 / 4) ^ r = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ (by positivity), div_self (by norm_num), one_pow]
      linarith
    have hsingle : (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) ≤
        (4 / u ^ 3) ^ r *
          ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D m ρ.im) ^ r‖ ^ 2) := by
      have hm_nn : 0 ≤ (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) := Nat.cast_nonneg _
      calc
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ)
          = 1 * (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) := (one_mul _).symm
        _ ≤ ((4 / u ^ 3) ^ r * ‖(D m ρ.im) ^ r‖ ^ 2) *
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) :=
                mul_le_mul_of_nonneg_right h1_le hm_nn
        _ = (4 / u ^ 3) ^ r *
              ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D m ρ.im) ^ r‖ ^ 2) := by
                ring
    exact hsingle.trans (Finset.single_le_sum (f := fun l : ℕ ↦ (4 / u ^ 3) ^ r *
      ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D l ρ.im) ^ r‖ ^ 2))
      (fun l _ ↦ by positivity) hm_mem)
  have hm_bound : ∀ m ∈ Finset.Icc (1 : ℕ) (kirilaJ M T),
      (4 / u ^ 3) ^ r *
        ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D m ρ.im) ^ r‖ ^ 2 ≤
      C_MV * T * Real.log T * (Real.exp 1 * (r : ℝ) * (1 / 2 : ℝ) ^ r) := fun m hm_mem ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem).1
    obtain ⟨_, _, _, ha_nn, hsum_sq_le, _⟩ := kirila_block_one_prime_and_sq_bounds hm1 hT_u₀ hY
    have hP₁_prime : ∀ p ∈ P₁, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hP₁_le : ∀ p ∈ P₁, p ≤ B := fun p hp ↦ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    obtain ⟨c, hc_nn, hc_exp, hc_sq_le⟩ :=
      exists_prime_dirichlet_pow_expansion (r := r) hP₁_prime hP₁_le ha_nn
    have hZ_le :
        ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D m ρ.im) ^ r‖ ^ 2 ≤
          C_MV * T * Real.log T * ((r.factorial : ℝ) * ((5 / 4 : ℝ) * u) ^ r) := by
      have hcongr : (∑ ρ ∈ Z,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D m ρ.im) ^ r‖ ^ 2) =
          ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖∑ n ∈ Finset.Icc 1 U,
              ((c n : ℝ) : ℂ) * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)‖ ^ 2 :=
        Finset.sum_congr rfl fun ρ _ ↦ by dsimp only [D, U]; rw [hc_exp ρ.im]
      rw [hcongr]
      have hmv_c := hMV hT10 hU1 hUT hc_nn
      have hcsq_54 : ∑ n ∈ Finset.Icc 1 U, (c n) ^ 2 ≤
          (r.factorial : ℝ) * ((5 / 4 : ℝ) * u) ^ r :=
        hc_sq_le.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_sq_le r)
          (Nat.cast_nonneg _))
      exact hmv_c.trans (mul_le_mul_of_nonneg_left hcsq_54 (by positivity))
    have hratio_le : (4 / u ^ 3) ^ r * ((r.factorial : ℝ) * ((5 / 4 : ℝ) * u) ^ r) ≤
        Real.exp 1 * (r : ℝ) * (1 / 2 : ℝ) ^ r := by
      have hfac := factorial_le_exp_mul_pow hr_pos
      have hbase_le : (4 / u ^ 3) * ((r : ℝ) / Real.exp 1) * ((5 / 4 : ℝ) * u) ≤ 1 / 2 := by
        have hsimpl : (4 / u ^ 3) * ((r : ℝ) / Real.exp 1) * ((5 / 4 : ℝ) * u) =
            (5 * (r : ℝ)) / (Real.exp 1 * u ^ 2) := by
          field_simp [hu_pos.ne', (Real.exp_pos 1).ne']
        rw [hsimpl, div_le_div_iff₀ (by positivity) two_pos]
        have he_gt : (26 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        nlinarith [sq_pos_of_pos hu_pos]
      calc
        (4 / u ^ 3) ^ r * ((r.factorial : ℝ) * ((5 / 4 : ℝ) * u) ^ r)
          ≤ (4 / u ^ 3) ^ r *
              ((Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) * ((5 / 4 : ℝ) * u) ^ r) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)
        _ = Real.exp 1 * (r : ℝ) *
              ((4 / u ^ 3) * ((r : ℝ) / Real.exp 1) * ((5 / 4 : ℝ) * u)) ^ r := by
                rw [mul_pow, mul_pow]; ring
        _ ≤ Real.exp 1 * (r : ℝ) * (1 / 2 : ℝ) ^ r :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le r)
                (by positivity)
    calc
      (4 / u ^ 3) ^ r *
          ∑ ρ ∈ Z, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D m ρ.im) ^ r‖ ^ 2
        ≤ (4 / u ^ 3) ^ r *
            (C_MV * T * Real.log T * ((r.factorial : ℝ) * ((5 / 4 : ℝ) * u) ^ r)) :=
              mul_le_mul_of_nonneg_left hZ_le (by positivity)
      _ = C_MV * T * Real.log T *
            ((4 / u ^ 3) ^ r * ((r.factorial : ℝ) * ((5 / 4 : ℝ) * u) ^ r)) := by ring
      _ ≤ C_MV * T * Real.log T * (Real.exp 1 * (r : ℝ) * (1 / 2 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hratio_le (by positivity)
  have hhalf_pow_le : (1 / 2 : ℝ) ^ r ≤ Real.exp (-(3 / 20 : ℝ) * u ^ 2) := by
    have hhalf_exp : (1 / 2 : ℝ) ≤ Real.exp (-(3 / 5 : ℝ)) := by
      have he3_lt32 : (Real.exp (3 / 5 : ℝ)) ^ 5 < (2 : ℝ) ^ 5 := by
        rw [← Real.exp_natCast_mul]; norm_num
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
        have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos 1]
      have he35_lt2 : Real.exp (3 / 5 : ℝ) < 2 :=
        lt_of_pow_lt_pow_left₀ 5 (by norm_num) he3_lt32
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) he35_lt2.le
    calc
      (1 / 2 : ℝ) ^ r ≤ (Real.exp (-(3 / 5 : ℝ))) ^ r :=
        pow_le_pow_left₀ (by norm_num) hhalf_exp r
      _ = Real.exp ((r : ℝ) * (-(3 / 5 : ℝ))) := (Real.exp_natCast_mul r _).symm
      _ ≤ Real.exp (-(3 / 20 : ℝ) * u ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hprefac_le :
      (kirilaJ M T : ℝ) * (Real.exp 1 * (r : ℝ) * (1 / 2 : ℝ) ^ r) ≤
        Real.exp (-u ^ 2 / 10) := by
    have hJ_le : (kirilaJ M T : ℝ) ≤ 2 * u ^ 2 :=
      kirilaJ_le_two_mul_log_log_sq hM hT_M (by linarith)
    have her_le : Real.exp 1 * (r : ℝ) ≤ 3 * u ^ 2 := by
      have he_le3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      nlinarith
    set w : ℝ := u ^ 2 / 20
    have hw_ge : 18000 ≤ w := by dsimp only [w]; nlinarith
    have hw_exp : 6 * u ^ 4 ≤ Real.exp w := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ w by positivity) 4
      have hsingle : w ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 4, w ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ w ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
      have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
      have h6u4 : 6 * u ^ 4 = 2400 * w ^ 2 := by dsimp only [w]; ring
      have hw_cub : 2400 * w ^ 2 ≤ w ^ 3 / 6 := by nlinarith
      linarith
    calc
      (kirilaJ M T : ℝ) * (Real.exp 1 * (r : ℝ) * (1 / 2 : ℝ) ^ r)
        = ((kirilaJ M T : ℝ) * (Real.exp 1 * (r : ℝ))) * (1 / 2 : ℝ) ^ r := by ring
      _ ≤ ((2 * u ^ 2) * (3 * u ^ 2)) * Real.exp (-(3 / 20 : ℝ) * u ^ 2) :=
            mul_le_mul (mul_le_mul hJ_le her_le (by positivity) (by positivity))
              hhalf_pow_le (by positivity) (by positivity)
      _ = (6 * u ^ 4) * Real.exp (-(3 / 20 : ℝ) * u ^ 2) := by ring
      _ ≤ Real.exp w * Real.exp (-(3 / 20 : ℝ) * u ^ 2) :=
            mul_le_mul_of_nonneg_right hw_exp (Real.exp_nonneg _)
      _ = Real.exp (-u ^ 2 / 10) := by
            rw [← Real.exp_add]; congr 1; dsimp only [w]; ring
  set Z_exc := Z.filter (fun (ρ : ℂ) ↦ ∃ l ∈ Finset.Icc (1 : ℕ) (kirilaJ M T),
    kirilaAlpha 1 T ^ (-(3 / 4 : ℝ)) < |kirilaDirichletSum Y 1 l T ρ.im|)
  calc
    ∑ ρ ∈ Z_exc, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ)
      ≤ ∑ ρ ∈ Z_exc, ∑ m ∈ Finset.Icc (1 : ℕ) (kirilaJ M T),
          (4 / u ^ 3) ^ r *
            ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D m ρ.im) ^ r‖ ^ 2) :=
              Finset.sum_le_sum hρ_indicator
    _ = ∑ m ∈ Finset.Icc (1 : ℕ) (kirilaJ M T),
          (4 / u ^ 3) ^ r * ∑ ρ ∈ Z_exc,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D m ρ.im) ^ r‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (kirilaJ M T),
          (4 / u ^ 3) ^ r * ∑ ρ ∈ Z,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖(D m ρ.im) ^ r‖ ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Z)
              fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ ∑ _ ∈ Finset.Icc (1 : ℕ) (kirilaJ M T),
          C_MV * T * Real.log T * (Real.exp 1 * (r : ℝ) * (1 / 2 : ℝ) ^ r) :=
          Finset.sum_le_sum hm_bound
    _ = C_MV * T * Real.log T *
          ((kirilaJ M T : ℝ) * (Real.exp 1 * (r : ℝ) * (1 / 2 : ℝ) ^ r)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    _ ≤ C_MV * T * Real.log T * Real.exp (-u ^ 2 / 10) :=
          mul_le_mul_of_nonneg_left hprefac_le (by positivity)

/-! ## Section 3: Unconditional Base Case and Vertical-Line Sharpness -/

/-- **Unconditional `k = 0` discrete derivative moment upper bound**: for all sufficiently large
`T`, `zetaDerivMoment 0 T = 1 = (Real.log T) ^ (0 * (0 + 2))`. -/
theorem zetaDerivMoment_zero_upper_bound :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      zetaDerivMoment 0 T ≤ C * (Real.log T) ^ ((0 : ℝ) * (0 + 2)) := by
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp eventually_zetaDerivMoment_zero_left
  refine ⟨1, zero_lt_one, max T₁ 2, le_max_right _ _, fun T hT ↦ ?_⟩
  rw [hT₁ T ((le_max_left _ _).trans hT)]
  simp

private lemma exists_norm_deriv_riemannZeta_two_add_mul_I_le :
    ∃ B > 0, ∀ n : ℕ, ‖deriv riemannZeta (2 + (n : ℂ) * Complex.I)‖ ≤ B := by
  obtain ⟨B, hB_pos, hB⟩ := exists_tsum_log_pow_div_rpow_le 1
  obtain ⟨_, hB_le⟩ := hB 2 (by norm_num) (by norm_num)
  have hB_eq : (∑' m : ℕ, (Real.log m) ^ 1 / (m : ℝ) ^ (2 : ℝ)) ≤ B := by
    convert hB_le using 1
    norm_num
  refine ⟨B, hB_pos, fun n ↦ ?_⟩
  set s : ℂ := 2 + (n : ℂ) * Complex.I
  have hs_re : 1 < s.re := by simp [s]
  have heq : LSeries (1 : ℕ → ℂ) =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs_re] with z hz
    exact LSeries_one_eq_riemannZeta hz
  have habs : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < s.re := by
    have hle : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) ≤ 1 :=
      LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun _ _ ↦ by simp⟩
    exact lt_of_le_of_lt hle (by exact_mod_cast hs_re)
  have hderiv : deriv riemannZeta s = -LSeries (LSeries.logMul 1) s := by
    rw [← heq.deriv_eq, LSeries_deriv habs]
  have hsum : Summable (fun m : ℕ ↦ ‖LSeries.term (LSeries.logMul 1) s m‖) :=
    (LSeriesSummable_logMul_of_lt_re habs).norm
  have hterm_eq : ∀ m : ℕ,
      ‖LSeries.term (LSeries.logMul 1) s m‖ = (Real.log m) ^ 1 / (m : ℝ) ^ (2 : ℝ) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hs_re2 : s.re = 2 := by simp [s]
      rw [LSeries.term_of_ne_zero hm, LSeries.logMul, Pi.one_apply, mul_one, norm_div,
        ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg m),
        Complex.norm_of_nonneg (Real.log_natCast_nonneg m),
        Complex.ofReal_natCast, Complex.norm_natCast_cpow_of_pos hm_pos s, hs_re2, pow_one]
  calc
    ‖deriv riemannZeta s‖
      = ‖∑' m : ℕ, LSeries.term (LSeries.logMul 1) s m‖ := by
          rw [hderiv, norm_neg, LSeries]
    _ ≤ ∑' m : ℕ, ‖LSeries.term (LSeries.logMul 1) s m‖ := norm_tsum_le_tsum_norm hsum
    _ = ∑' m : ℕ, (Real.log m) ^ 1 / (m : ℝ) ^ (2 : ℝ) := tsum_congr hterm_eq
    _ ≤ B := hB_eq

/-- **Sharpness of the critical strip on the vertical line `Re s = 2`**: for every real `k > 0`,
discrete averages of `‖deriv riemannZeta (2 + n * I)‖ ^ (2 * k)` remain uniformly bounded and
never grow as `(Real.log T) ^ (k * (k + 2))`. -/
theorem not_vertical_line_two_moment_super_poly {k : ℝ} (hk : 0 < k) :
    ¬ (∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      C * (Real.log T) ^ (k * (k + 2)) ≤
        (1 / T) * ∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
          ‖deriv riemannZeta (2 + (n : ℂ) * Complex.I)‖ ^ (2 * k)) := by
  rintro ⟨C, hC_pos, T₀, hT₀, hbound⟩
  obtain ⟨B, hB_pos, hderiv⟩ := exists_norm_deriv_riemannZeta_two_add_mul_I_le
  set p : ℝ := k * (k + 2)
  have hp_pos : 0 < p := mul_pos hk (by linarith)
  set A : ℝ := (B ^ (2 * k) + 1) / C
  have hA_pos : 0 < A := div_pos (by positivity) hC_pos
  set M : ℝ := max 1 (A ^ (1 / p))
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hA_le_Mp : A ≤ M ^ p := by
    have h1 : A = (A ^ (1 / p)) ^ p := by
      rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) (le_max_right _ _) hp_pos.le
  set T : ℝ := max T₀ (Real.exp (M + 1))
  have hT_T₀ : T₀ ≤ T := le_max_left _ _
  have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) (hT₀.trans hT_T₀)
  have hM_lt_logT : M < Real.log T := by
    have hexp_le : Real.exp (M + 1) ≤ T := le_max_right _ _
    have hlog_ge : M + 1 ≤ Real.log T := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
    linarith
  have hMp_lt : M ^ p < (Real.log T) ^ p :=
    Real.rpow_lt_rpow (by linarith) hM_lt_logT hp_pos
  have hB_lt_lhs : B ^ (2 * k) < C * (Real.log T) ^ p := by
    have hCA : C * A = B ^ (2 * k) + 1 := mul_div_cancel₀ _ hC_pos.ne'
    have h1 : C * A ≤ C * M ^ p := mul_le_mul_of_nonneg_left hA_le_Mp hC_pos.le
    have h2 : C * M ^ p < C * (Real.log T) ^ p := mul_lt_mul_of_pos_left hMp_lt hC_pos
    linarith
  have hrhs_le_B : (1 / T) * ∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
      ‖deriv riemannZeta (2 + (n : ℂ) * Complex.I)‖ ^ (2 * k) ≤ B ^ (2 * k) := by
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊T⌋₊,
        ‖deriv riemannZeta (2 + (n : ℂ) * Complex.I)‖ ^ (2 * k) ≤ B ^ (2 * k) := fun n _ ↦
      Real.rpow_le_rpow (norm_nonneg _) (hderiv n) (by positivity)
    have hsum_le : (∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
        ‖deriv riemannZeta (2 + (n : ℂ) * Complex.I)‖ ^ (2 * k)) ≤
        (⌊T⌋₊ : ℝ) * B ^ (2 * k) := by
      calc
        (∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
            ‖deriv riemannZeta (2 + (n : ℂ) * Complex.I)‖ ^ (2 * k))
          ≤ ∑ _ ∈ Finset.Icc 1 ⌊T⌋₊, B ^ (2 * k) := Finset.sum_le_sum hterm
        _ = (⌊T⌋₊ : ℝ) * B ^ (2 * k) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hdiv_le : (⌊T⌋₊ : ℝ) / T ≤ 1 :=
      (div_le_one hT_pos).mpr (Nat.floor_le hT_pos.le)
    calc
      (1 / T) * ∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
          ‖deriv riemannZeta (2 + (n : ℂ) * Complex.I)‖ ^ (2 * k)
        ≤ (1 / T) * ((⌊T⌋₊ : ℝ) * B ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((⌊T⌋₊ : ℝ) / T) * B ^ (2 * k) := by ring
      _ ≤ 1 * B ^ (2 * k) := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = B ^ (2 * k) := one_mul _
  linarith [hbound T hT_T₀]

end RiemannZeta.DerivativeMoments
