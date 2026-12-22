/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Explicit Stechkin Zero-Free Region for the Riemann Zeta Function

This module establishes an explicit classical zero-free region for `riemannZeta` via Stechkin's
differencing trick with `σ₁ = 13 / 8` and the degree-4 nonnegative trigonometric polynomial
`2 * (12 + 19 cos θ + 8 cos 2θ)^2 = 713 + 1216 cos θ + 745 cos 2θ + 304 cos 3θ + 64 cos 4θ`.

## Main Results

* `Complex.re_neg_logDeriv_riemannZeta_lt_inv_sub_one` — for `1 < σ < 4`,
  `(-logDeriv riemannZeta σ).re < (σ - 1)⁻¹`.
* `Complex.zetaZeroVal_re_lt_stechkin` — every nontrivial zero `ρ` with `20 ≤ |Im ρ|` satisfies
  `Re ρ < 1 - 1 / ((97 / 10) * Real.log |Im ρ|)`.
-/

public section

open Complex Filter Set

namespace Complex

/-! ### Elementary Rational and Logarithmic Inequalities -/

private lemma log_two_pi_ge : (11 : ℝ) / 6 ≤ Real.log (2 * Real.pi) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : Real.exp 11 < (2 * Real.pi) ^ (6 : ℕ) := by
    calc Real.exp 11 = (Real.exp 1) ^ (11 : ℕ) := by
          rw [← Real.exp_natCast_mul]; norm_num
      _ < (2.7182818286 : ℝ) ^ (11 : ℕ) :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < (2 * (3.1415 : ℝ)) ^ (6 : ℕ) := by norm_num
      _ < (2 * Real.pi) ^ (6 : ℕ) :=
          pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have hlog : (11 : ℝ) < Real.log ((2 * Real.pi) ^ (6 : ℕ)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 11) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_two_le : Real.log 2 ≤ 7 / 10 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (2 : ℝ) ^ (10 : ℕ) < Real.exp 7 := by
    calc (2 : ℝ) ^ (10 : ℕ) < (2.7182818283 : ℝ) ^ (7 : ℕ) := by norm_num
      _ < (Real.exp 1) ^ (7 : ℕ) := pow_lt_pow_left₀ he (by positivity) (by norm_num)
      _ = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlog : Real.log ((2 : ℝ) ^ (10 : ℕ)) < 7 := by
    simpa [Real.log_exp] using Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_three_le : Real.log 3 ≤ 11 / 10 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (3 : ℝ) ^ (10 : ℕ) < Real.exp 11 := by
    calc (3 : ℝ) ^ (10 : ℕ) < (2.7182818283 : ℝ) ^ (11 : ℕ) := by norm_num
      _ < (Real.exp 1) ^ (11 : ℕ) := pow_lt_pow_left₀ he (by positivity) (by norm_num)
      _ = Real.exp 11 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlog : Real.log ((3 : ℝ) ^ (10 : ℕ)) < 11 := by
    simpa [Real.log_exp] using Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_four_le : Real.log 4 ≤ 14 / 10 := by
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [h4, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_le]

private lemma log_twenty_ge : (14 : ℝ) / 5 ≤ Real.log 20 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : Real.exp 14 < (20 : ℝ) ^ (5 : ℕ) := by
    calc Real.exp 14 = (Real.exp 1) ^ (14 : ℕ) := by
          rw [← Real.exp_natCast_mul]; norm_num
      _ < (2.7182818286 : ℝ) ^ (14 : ℕ) :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < (20 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog : (14 : ℝ) < Real.log ((20 : ℝ) ^ (5 : ℕ)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 14) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Elementary algebraic Stechkin inequality for a paired zero contribution at `σ ∈ (1, 47/42]`
versus `σ₁ = 13 / 8` with multiplier `κ = (8 * σ - 4) / 9`. -/
private lemma stechkin_pair_nonneg {σ β d : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 47 / 42) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ((8 * σ - 4) / 9) *
        ((13 / 8 - β) / ((13 / 8 - β) ^ 2 + d ^ 2) +
          (13 / 8 - (1 - β)) / ((13 / 8 - (1 - β)) ^ 2 + d ^ 2)) ≤
      (σ - β) / ((σ - β) ^ 2 + d ^ 2) +
        (σ - (1 - β)) / ((σ - (1 - β)) ^ 2 + d ^ 2) := by
  set u : ℝ := σ - 1 / 2
  set U : ℝ := 9 / 8
  set x : ℝ := β - 1 / 2
  set D : ℝ := d ^ 2
  have hu1 : (1 : ℝ) / 2 < u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  have huU : u < U := by dsimp [u, U]; linarith
  have hx1 : -(1 : ℝ) / 2 < x := by dsimp [x]; linarith
  have hx2 : x < 1 / 2 := by dsimp [x]; linarith
  have hx2_lt : x ^ 2 < 1 / 4 := by nlinarith
  have hD : 0 ≤ D := sq_nonneg d
  set tu : ℝ := u ^ 2 - x ^ 2 + D
  set tU : ℝ := U ^ 2 - x ^ 2 + D
  have htu_pos : 0 < tu := by dsimp [tu]; nlinarith
  have htU_pos : 0 < tU := by dsimp [tU, U]; nlinarith
  have hden_u1 : 0 < (σ - β) ^ 2 + d ^ 2 := by nlinarith [sq_nonneg d]
  have hden_u2 : 0 < (σ - (1 - β)) ^ 2 + d ^ 2 := by nlinarith [sq_nonneg d]
  have hden_U1 : 0 < (13 / 8 - β) ^ 2 + d ^ 2 := by nlinarith [sq_nonneg d]
  have hden_U2 : 0 < (13 / 8 - (1 - β)) ^ 2 + d ^ 2 := by nlinarith [sq_nonneg d]
  have hFu : (σ - β) / ((σ - β) ^ 2 + d ^ 2) +
      (σ - (1 - β)) / ((σ - (1 - β)) ^ 2 + d ^ 2) =
      2 * u * tu / (tu ^ 2 + 4 * x ^ 2 * D) := by
    have hd : 0 < tu ^ 2 + 4 * x ^ 2 * D := by positivity
    rw [div_add_div _ _ hden_u1.ne' hden_u2.ne',
      div_eq_div_iff (mul_pos hden_u1 hden_u2).ne' hd.ne']
    dsimp [u, x, D, tu]
    ring
  have hFU : (13 / 8 - β) / ((13 / 8 - β) ^ 2 + d ^ 2) +
      (13 / 8 - (1 - β)) / ((13 / 8 - (1 - β)) ^ 2 + d ^ 2) =
      2 * U * tU / (tU ^ 2 + 4 * x ^ 2 * D) := by
    have hd : 0 < tU ^ 2 + 4 * x ^ 2 * D := by positivity
    rw [div_add_div _ _ hden_U1.ne' hden_U2.ne',
      div_eq_div_iff (mul_pos hden_U1 hden_U2).ne' hd.ne']
    dsimp [U, x, D, tU]
    ring
  rw [hFu, hFU]
  have hκ : (8 * σ - 4) / 9 * (2 * U * tU / (tU ^ 2 + 4 * x ^ 2 * D)) =
      2 * u * tU / (tU ^ 2 + 4 * x ^ 2 * D) := by
    dsimp [u, U]; ring
  rw [hκ]
  have hd_u : 0 < tu ^ 2 + 4 * x ^ 2 * D := by positivity
  have hd_U : 0 < tU ^ 2 + 4 * x ^ 2 * D := by positivity
  rw [div_le_div_iff₀ hd_U hd_u]
  have hdiff : 0 < tU - tu := by dsimp [tu, tU]; nlinarith only [hu1, huU]
  have hprod : 0 < tu * tU - 4 * x ^ 2 * D := by
    have hcoeff : 0 < u ^ 2 + U ^ 2 - 6 * x ^ 2 := by
      dsimp [U]; nlinarith only [hu1, hx2_lt]
    have hident : tu * tU - 4 * x ^ 2 * D =
        D ^ 2 + (u ^ 2 + U ^ 2 - 6 * x ^ 2) * D + (u ^ 2 - x ^ 2) * (U ^ 2 - x ^ 2) := by
      dsimp [tu, tU]; ring
    rw [hident]
    have h1 : 0 < u ^ 2 - x ^ 2 := by nlinarith only [hu1, hx2_lt]
    have h2 : 0 < U ^ 2 - x ^ 2 := by dsimp [U]; nlinarith only [hx2_lt]
    have h3 : 0 ≤ (u ^ 2 + U ^ 2 - 6 * x ^ 2) * D := mul_nonneg hcoeff.le hD
    have h4 : 0 < (u ^ 2 - x ^ 2) * (U ^ 2 - x ^ 2) := mul_pos h1 h2
    linarith only [h3, h4, sq_nonneg D]
  have hfactor : 2 * u * tu * (tU ^ 2 + 4 * x ^ 2 * D) -
      2 * u * tU * (tu ^ 2 + 4 * x ^ 2 * D) =
      2 * u * (tU - tu) * (tu * tU - 4 * x ^ 2 * D) := by ring
  have hpos : 0 < 2 * u * (tU - tu) * (tu * tU - 4 * x ^ 2 * D) := by positivity
  linarith only [hfactor, hpos]

private lemma trig_poly_nonneg (θ : ℝ) :
    0 ≤ 713 + 1216 * Real.cos θ + 745 * Real.cos (2 * θ) +
      304 * Real.cos (3 * θ) + 64 * Real.cos (4 * θ) := by
  have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    simpa [show (4 : ℝ) * θ = 2 * (2 * θ) by ring] using Real.cos_two_mul (2 * θ)
  have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hid : 713 + 1216 * Real.cos θ + 745 * Real.cos (2 * θ) +
      304 * Real.cos (3 * θ) + 64 * Real.cos (4 * θ) =
      2 * (12 + 19 * Real.cos θ + 8 * Real.cos (2 * θ)) ^ 2 := by
    rw [h4, h3, h2]
    ring
  rw [hid]
  positivity

/-! ### Dirichlet Series Positivity and Real-Axis Bound -/

/-- For `1 < σ < 4`, `(-ζ'/ζ)(σ)` is strictly bounded above by `1 / (σ - 1)`. -/
theorem re_neg_logDeriv_riemannZeta_lt_inv_sub_one {σ : ℝ} (hσ1 : 1 < σ) (hσ4 : σ < 4) :
    (-logDeriv riemannZeta (σ : ℂ)).re < (σ - 1)⁻¹ := by
  have hre : 1 < ((σ : ℂ)).re := by simpa using hσ1
  rw [re_neg_logDeriv_riemannZeta_eq_tsum hre]
  have htsum_nonneg : 0 ≤ ∑' i : ZetaZeroIdx, (((σ : ℂ) - zetaZeroVal i)⁻¹).re := by
    refine tsum_nonneg fun i ↦ ?_
    rw [Complex.inv_re]
    have hpos : 0 < ((σ : ℂ) - zetaZeroVal i).re := by
      simp only [sub_re, ofReal_re]; linarith [(zetaZeroVal_mem_criticalStrip i).2.1]
    exact div_nonneg hpos.le (Complex.normSq_nonneg _)
  have hsub1 : ((((σ : ℂ) - 1)⁻¹)).re = (σ - 1)⁻¹ := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, ofReal_re]
  have hinv : (((σ : ℂ)⁻¹)).re = σ⁻¹ := by
    rw [← ofReal_inv, ofReal_re]
  have hdig_re : (digamma ((σ : ℂ) / 2)).re = Real.digamma (σ / 2) := by
    rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; ring, Complex.digamma_ofReal, ofReal_re]
  have hne_neg : ∀ m : ℕ, σ / 2 ≠ -(m : ℝ) := fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hshift := Real.digamma_apply_add_one hne_neg
  have hdig_le : Real.digamma (σ / 2 + 1) ≤ Real.log (σ / 2 + 1) :=
    (Real.digamma_le_log_le (by linarith)).1
  have hlog_lt : Real.log (σ / 2 + 1) < Real.log Real.pi :=
    Real.log_lt_log (by linarith) (by linarith [Real.pi_gt_three])
  have hdig_eq : Real.digamma (σ / 2) = Real.digamma (σ / 2 + 1) - 2 / σ := by
    have : 1 / (σ / 2) = 2 / σ := by field_simp
    linarith
  have hcancel : σ⁻¹ - Real.log Real.pi / 2 + Real.digamma (σ / 2) / 2 =
      (Real.digamma (σ / 2 + 1) - Real.log Real.pi) / 2 := by
    rw [hdig_eq]; ring
  rw [hsub1, hinv, hdig_re]
  linarith

private lemma re_LSeries_term_vonMangoldt (x y : ℝ) (n : ℕ) :
    (LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
      ((x : ℂ) + (y : ℂ) * I) n).re =
      if n = 0 then (0 : ℝ) else
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-x) * Real.cos (y * Real.log n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hdiv : (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((x : ℂ) + (y : ℂ) * I) =
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp ((-(Real.log n * x) : ℝ) + (-(Real.log n * y) : ℝ) * I) := by
      rw [div_eq_mul_inv, cpow_def_of_ne_zero hn_ne, ← Complex.exp_neg]
      congr 2
      have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [Complex.ofReal_log hn_pos.le, Complex.ofReal_natCast]
      rw [hlog]
      push_cast
      ring
    rw [hdiv, re_ofReal_mul, Complex.exp_re]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    rw [Real.cos_neg, Real.rpow_def_of_pos hn_pos]
    ring_nf

private lemma re_neg_logDeriv_riemannZeta_eq_tsum_cos {x y : ℝ} (hx : 1 < x) :
    (-logDeriv riemannZeta ((x : ℂ) + (y : ℂ) * I)).re =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-x) * Real.cos (y * Real.log n) := by
  open scoped LSeries.notation in
  have hre : 1 < ((x : ℂ) + (y : ℂ) * I).re := by simp [hx]
  open scoped LSeries.notation in
  have hL : -logDeriv riemannZeta ((x : ℂ) + (y : ℂ) * I) =
      LSeries (↗ArithmeticFunction.vonMangoldt) ((x : ℂ) + (y : ℂ) * I) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, logDeriv_apply,
      neg_div]
  open scoped LSeries.notation in
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  rw [hL, LSeries, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum]
  exact tsum_congr (re_LSeries_term_vonMangoldt x y)

private lemma summable_vonMangoldt_cos {x y : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-x) * Real.cos (y * Real.log n)) := by
  open scoped LSeries.notation in
  have hre : 1 < ((x : ℂ) + (y : ℂ) * I).re := by simp [hx]
  open scoped LSeries.notation in
  have hsum := Complex.reCLM.summable (ArithmeticFunction.LSeriesSummable_vonMangoldt hre)
  exact hsum.congr (re_LSeries_term_vonMangoldt x y)

private lemma re_neg_logDeriv_riemannZeta_nonneg {x : ℝ} (hx : 1 < x) :
    0 ≤ (-logDeriv riemannZeta (x : ℂ)).re := by
  have heq := re_neg_logDeriv_riemannZeta_eq_tsum_cos (y := 0) hx
  simp only [ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one] at heq
  rw [heq]
  refine tsum_nonneg fun n ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

private lemma stechkin_trig_combination_nonneg {σ σ₁ κ γ : ℝ}
    (hσ : 1 < σ) (hσσ₁ : σ ≤ σ₁) (hκ : κ ≤ 1) :
    0 ≤ 713 * ((-logDeriv riemannZeta (σ : ℂ)).re -
          κ * (-logDeriv riemannZeta (σ₁ : ℂ)).re) +
        1216 * ((-logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re -
          κ * (-logDeriv riemannZeta ((σ₁ : ℂ) + (γ : ℂ) * I)).re) +
        745 * ((-logDeriv riemannZeta ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re -
          κ * (-logDeriv riemannZeta ((σ₁ : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re) +
        304 * ((-logDeriv riemannZeta ((σ : ℂ) + ((3 * γ : ℝ) : ℂ) * I)).re -
          κ * (-logDeriv riemannZeta ((σ₁ : ℂ) + ((3 * γ : ℝ) : ℂ) * I)).re) +
        64 * ((-logDeriv riemannZeta ((σ : ℂ) + ((4 * γ : ℝ) : ℂ) * I)).re -
          κ * (-logDeriv riemannZeta ((σ₁ : ℂ) + ((4 * γ : ℝ) : ℂ) * I)).re) := by
  have hσ₁ : 1 < σ₁ := lt_of_lt_of_le hσ hσσ₁
  let f : ℝ → ℕ → ℝ := fun y n ↦ if n = 0 then 0 else
    ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
      Real.cos (y * Real.log n)
  have hdiff : ∀ y : ℝ,
      (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)).re -
        κ * (-logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * I)).re = ∑' n : ℕ, f y n := by
    intro y
    rw [re_neg_logDeriv_riemannZeta_eq_tsum_cos hσ, re_neg_logDeriv_riemannZeta_eq_tsum_cos hσ₁,
      ← tsum_mul_left, ← (summable_vonMangoldt_cos (y := y) hσ).tsum_sub
        ((summable_vonMangoldt_cos (y := y) hσ₁).mul_left κ)]
    refine tsum_congr fun n ↦ ?_
    dsimp [f]
    split_ifs <;> ring
  have hsum_f : ∀ y : ℝ, Summable (f y) := by
    intro y
    refine ((summable_vonMangoldt_cos (y := y) hσ).sub
      ((summable_vonMangoldt_cos (y := y) hσ₁).mul_left κ)).congr fun n ↦ ?_
    dsimp [f]
    split_ifs <;> ring
  have h0_eq : (-logDeriv riemannZeta (σ : ℂ)).re -
      κ * (-logDeriv riemannZeta (σ₁ : ℂ)).re = ∑' n : ℕ, f 0 n := by
    simpa using hdiff 0
  rw [h0_eq, hdiff γ, hdiff (2 * γ), hdiff (3 * γ), hdiff (4 * γ)]
  simp_rw [← tsum_mul_left]
  rw [← ((hsum_f 0).mul_left 713).tsum_add ((hsum_f γ).mul_left 1216),
    ← (((hsum_f 0).mul_left 713).add ((hsum_f γ).mul_left 1216)).tsum_add
      ((hsum_f (2 * γ)).mul_left 745),
    ← ((((hsum_f 0).mul_left 713).add ((hsum_f γ).mul_left 1216)).add
      ((hsum_f (2 * γ)).mul_left 745)).tsum_add ((hsum_f (3 * γ)).mul_left 304),
    ← (((((hsum_f 0).mul_left 713).add ((hsum_f γ).mul_left 1216)).add
      ((hsum_f (2 * γ)).mul_left 745)).add ((hsum_f (3 * γ)).mul_left 304)).tsum_add
      ((hsum_f (4 * γ)).mul_left 64)]
  refine tsum_nonneg fun n ↦ ?_
  dsimp [f]
  split_ifs with hn
  · norm_num
  · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    have hpow : (n : ℝ) ^ (-σ₁) ≤ (n : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hpow_nn : 0 ≤ (n : ℝ) ^ (-σ₁) := by positivity
    have hweight : 0 ≤ (n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁) := by nlinarith
    have htrig := trig_poly_nonneg (γ * Real.log n)
    have hcomb :
        713 * (ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
            Real.cos (0 * Real.log n)) +
          1216 * (ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
            Real.cos (γ * Real.log n)) +
          745 * (ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
            Real.cos (2 * γ * Real.log n)) +
          304 * (ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
            Real.cos (3 * γ * Real.log n)) +
          64 * (ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
            Real.cos (4 * γ * Real.log n)) =
        ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - κ * (n : ℝ) ^ (-σ₁)) *
          (713 + 1216 * Real.cos (γ * Real.log n) + 745 * Real.cos (2 * (γ * Real.log n)) +
            304 * Real.cos (3 * (γ * Real.log n)) + 64 * Real.cos (4 * (γ * Real.log n))) := by
      rw [zero_mul, Real.cos_zero]
      have h2 : 2 * γ * Real.log n = 2 * (γ * Real.log n) := by ring
      have h3 : 3 * γ * Real.log n = 3 * (γ * Real.log n) := by ring
      have h4 : 4 * γ * Real.log n = 4 * (γ * Real.log n) := by ring
      rw [h2, h3, h4]
      ring
    rw [hcomb]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hweight) htrig

/-! ### Archimedean Bounds via Sectorial Digamma Asymptotics -/

private lemma archimedean_upper {σ t : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 47 / 42) (ht : 20 ≤ t) :
    ((((σ : ℂ) + (t : ℂ) * I - 1)⁻¹)).re + ((((σ : ℂ) + (t : ℂ) * I)⁻¹)).re -
        Real.log Real.pi / 2 + (digamma (((σ : ℂ) + (t : ℂ) * I) / 2)).re / 2 ≤
      Real.log t / 2 - Real.log (2 * Real.pi) / 2 + 1 / 50 := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set w : ℂ := s / 2
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hw_re : 0 < w.re := by simp [w, hs_re]; linarith
  have hw_arg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr hw_re.le
  have hdig := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    (s := w) (δ := Real.pi / 2) (by positivity) hw_arg
  have h2w : (2 * w)⁻¹ = s⁻¹ := by dsimp [w]; ring
  rw [h2w] at hdig
  have hs_norm_ge : t ≤ ‖s‖ := by
    calc t = |s.im| := by rw [hs_im, abs_of_pos (by linarith)]
      _ ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hw_norm : ‖w‖ = ‖s‖ / 2 := by
    dsimp [w]; rw [norm_div, Complex.norm_ofNat]
  have hw_pos : 0 < ‖w‖ := by linarith
  have hsin : Real.sin (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hpow : (1 / 2 : ℝ) ^ 3 ≤ (Real.sqrt 2 / 2) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hdig2 : ‖digamma w - Complex.log w + s⁻¹‖ ≤ 2 / ‖w‖ ^ 2 := by
    refine hdig.trans ?_
    rw [hsin, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖w‖]
  have hre_dig : (digamma w).re - (Complex.log w).re + (s⁻¹).re ≤ 2 / ‖w‖ ^ 2 := by
    calc (digamma w).re - (Complex.log w).re + (s⁻¹).re
        = (digamma w - Complex.log w + s⁻¹).re := by simp
      _ ≤ ‖digamma w - Complex.log w + s⁻¹‖ := Complex.re_le_norm _
      _ ≤ 2 / ‖w‖ ^ 2 := hdig2
  have hs_pos : 0 < ‖s‖ := by linarith
  have h2w_bd : 2 / ‖w‖ ^ 2 ≤ 1 / 50 := by
    rw [hw_norm]
    have hsq : (20 : ℝ) ^ 2 ≤ ‖s‖ ^ 2 := by nlinarith
    have hpos : 0 < (‖s‖ / 2) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith
  have hlogw : (Complex.log w).re = Real.log ‖s‖ - Real.log 2 := by
    rw [Complex.log_re, hw_norm, Real.log_div hs_pos.ne' (by norm_num)]
  have hlog_s : Real.log ‖s‖ ≤ Real.log t + 1 / 600 := by
    have hsq : ‖s‖ ^ 2 = σ ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im]; ring
    have hdiv : ‖s‖ ^ 2 / t ^ 2 = 1 + σ ^ 2 / t ^ 2 := by
      rw [hsq]; field_simp; ring
    have hlog_sq : Real.log (‖s‖ ^ 2 / t ^ 2) ≤ σ ^ 2 / t ^ 2 := by
      rw [hdiv]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + σ ^ 2 / t ^ 2)]
    have hlog_expand : Real.log (‖s‖ ^ 2 / t ^ 2) = 2 * (Real.log ‖s‖ - Real.log t) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hrat : σ ^ 2 / t ^ 2 ≤ 1 / 300 := by
      rw [div_le_iff₀ (by positivity : 0 < t ^ 2)]
      nlinarith
    linarith
  have hs1_re : ((s - 1)⁻¹).re ≤ 1 / 2000 := by
    rw [Complex.inv_re, Complex.normSq_apply]
    have h1 : (s - 1).re = σ - 1 := by simp [hs_re]
    have h2 : (s - 1).im = t := by simp [hs_im]
    rw [h1, h2]
    rw [div_le_iff₀ (by nlinarith : 0 < (σ - 1) * (σ - 1) + t * t)]
    nlinarith
  have hs_inv_re : (s⁻¹).re ≤ 1 / 300 := by
    rw [Complex.inv_re, Complex.normSq_apply, hs_re, hs_im]
    rw [div_le_iff₀ (by nlinarith : 0 < σ * σ + t * t)]
    nlinarith
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  linarith

private lemma archimedean_lower {t : ℝ} (ht : 20 ≤ t) :
    Real.log t / 2 - Real.log (2 * Real.pi) / 2 - 1 / 100 ≤
      (((((13 / 8 : ℝ) : ℂ) + (t : ℂ) * I - 1)⁻¹)).re +
        (((((13 / 8 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹)).re -
        Real.log Real.pi / 2 + (digamma ((((13 / 8 : ℝ) : ℂ) + (t : ℂ) * I) / 2)).re / 2 := by
  set s : ℂ := ((13 / 8 : ℝ) : ℂ) + (t : ℂ) * I
  set w : ℂ := s / 2
  have hs_re : s.re = 13 / 8 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hw_re : 0 < w.re := by simp [w, hs_re]
  have hw_arg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr hw_re.le
  have hdig := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    (s := w) (δ := Real.pi / 2) (by positivity) hw_arg
  have h2w : (2 * w)⁻¹ = s⁻¹ := by dsimp [w]; ring
  rw [h2w] at hdig
  have hs_norm_ge : t ≤ ‖s‖ := by
    calc t = |s.im| := by rw [hs_im, abs_of_pos (by linarith)]
      _ ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hw_norm : ‖w‖ = ‖s‖ / 2 := by
    dsimp [w]; rw [norm_div, Complex.norm_ofNat]
  have hw_pos : 0 < ‖w‖ := by linarith
  have hsin : Real.sin (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hpow : (1 / 2 : ℝ) ^ 3 ≤ (Real.sqrt 2 / 2) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hdig2 : ‖digamma w - Complex.log w + s⁻¹‖ ≤ 2 / ‖w‖ ^ 2 := by
    refine hdig.trans ?_
    rw [hsin, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖w‖]
  have hre_dig : -(2 / ‖w‖ ^ 2) ≤ (digamma w).re - (Complex.log w).re + (s⁻¹).re := by
    have habs : |(digamma w - Complex.log w + s⁻¹).re| ≤ 2 / ‖w‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans hdig2
    have h1 := (abs_le.mp habs).1
    simp only [sub_re, add_re] at h1
    linarith
  have hs_pos : 0 < ‖s‖ := by linarith
  have h2w_bd : 2 / ‖w‖ ^ 2 ≤ 1 / 50 := by
    rw [hw_norm]
    have hsq : (20 : ℝ) ^ 2 ≤ ‖s‖ ^ 2 := by nlinarith
    have hpos : 0 < (‖s‖ / 2) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith
  have hlogw : (Complex.log w).re = Real.log ‖s‖ - Real.log 2 := by
    rw [Complex.log_re, hw_norm, Real.log_div hs_pos.ne' (by norm_num)]
  have hlog_s : Real.log t ≤ Real.log ‖s‖ := Real.log_le_log (by linarith) hs_norm_ge
  have hs1_nn : 0 ≤ ((s - 1)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_nonneg (by simp [hs_re]; norm_num) (Complex.normSq_nonneg _)
  have hs_inv_nn : 0 ≤ (s⁻¹).re := by
    rw [Complex.inv_re]
    exact div_nonneg (by simp [hs_re]; norm_num) (Complex.normSq_nonneg _)
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  linarith

private lemma stechkin_diff_upper_drop {σ t : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 47 / 42) (ht : 20 ≤ t) :
    (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re -
        ((8 * σ - 4) / 9) *
          (-logDeriv riemannZeta (((13 / 8 : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
      (1 - (8 * σ - 4) / 9) / 2 * (Real.log t - 11 / 6) + 3 / 100 := by
  set κ : ℝ := (8 * σ - 4) / 9
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hκ_lt : κ < 1 := by dsimp [κ]; linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set s₁ : ℂ := ((13 / 8 : ℝ) : ℂ) + (t : ℂ) * I
  have hs_re : 1 < s.re := by simp [s, hσ1]
  have hs₁_re : 1 < s₁.re := by simp [s₁]; norm_num
  rw [re_neg_logDeriv_riemannZeta_eq_stechkin hs_re,
    re_neg_logDeriv_riemannZeta_eq_stechkin hs₁_re]
  have hsum_s : Summable (fun i : ZetaZeroIdx ↦
      ((s - zetaZeroVal i)⁻¹).re + ((s - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re) :=
    (summable_re_inv_sub_zetaZeroVal hs_re).add
      (((summable_re_inv_sub_zetaZeroVal hs_re).comp_injective
        zetaZeroOneSubConj.injective).congr fun i ↦ by simp [zetaZeroVal_zetaZeroOneSubConj])
  have hsum_s₁ : Summable (fun i : ZetaZeroIdx ↦
      ((s₁ - zetaZeroVal i)⁻¹).re + ((s₁ - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re) :=
    (summable_re_inv_sub_zetaZeroVal hs₁_re).add
      (((summable_re_inv_sub_zetaZeroVal hs₁_re).comp_injective
        zetaZeroOneSubConj.injective).congr fun i ↦ by simp [zetaZeroVal_zetaZeroOneSubConj])
  have hzero_nn :
      κ * (∑' i : ZetaZeroIdx,
          (((s₁ - zetaZeroVal i)⁻¹).re + ((s₁ - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re)) ≤
        ∑' i : ZetaZeroIdx,
          (((s - zetaZeroVal i)⁻¹).re + ((s - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re) := by
    rw [← tsum_mul_left]
    refine (hsum_s₁.mul_left κ).tsum_le_tsum (fun i ↦ ?_) hsum_s
    have hstrip := zetaZeroVal_mem_criticalStrip i
    have hst := stechkin_pair_nonneg hσ1 hσ2 hstrip.1 hstrip.2.1 (d := t - (zetaZeroVal i).im)
    convert hst using 1
    · congr 1
      rw [Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply]
      simp only [s₁, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add, one_re, one_im,
        conj_re, conj_im]
      ring
    · rw [Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply]
      simp only [s, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add, one_re, one_im,
        conj_re, conj_im]
      ring
  have hu := archimedean_upper hσ1 hσ2 ht
  have hl := archimedean_lower ht
  have h2pi := log_two_pi_ge
  nlinarith

private lemma stechkin_diff_upper_keep {σ : ℝ} {i₀ : ZetaZeroIdx}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 47 / 42)
    (hγ : 20 ≤ (zetaZeroVal i₀).im) (hβ : (1 : ℝ) / 2 < (zetaZeroVal i₀).re) :
    (-logDeriv riemannZeta ((σ : ℂ) + ((zetaZeroVal i₀).im : ℂ) * I)).re -
        ((8 * σ - 4) / 9) *
          (-logDeriv riemannZeta (((13 / 8 : ℝ) : ℂ) + ((zetaZeroVal i₀).im : ℂ) * I)).re ≤
      (1 - (8 * σ - 4) / 9) / 2 * (Real.log (zetaZeroVal i₀).im - 11 / 6) + 3 / 100 -
        ((σ - (zetaZeroVal i₀).re)⁻¹ + (σ - (1 - (zetaZeroVal i₀).re))⁻¹ -
          ((8 * σ - 4) / 9) *
            ((13 / 8 - (zetaZeroVal i₀).re)⁻¹ + (13 / 8 - (1 - (zetaZeroVal i₀).re))⁻¹)) := by
  set κ : ℝ := (8 * σ - 4) / 9
  set β : ℝ := (zetaZeroVal i₀).re
  set γ : ℝ := (zetaZeroVal i₀).im
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hκ_lt : κ < 1 := by dsimp [κ]; linarith
  set s : ℂ := (σ : ℂ) + (γ : ℂ) * I
  set s₁ : ℂ := ((13 / 8 : ℝ) : ℂ) + (γ : ℂ) * I
  have hs_re : 1 < s.re := by simp [s, hσ1]
  have hs₁_re : 1 < s₁.re := by simp [s₁]; norm_num
  rw [re_neg_logDeriv_riemannZeta_eq_stechkin hs_re,
    re_neg_logDeriv_riemannZeta_eq_stechkin hs₁_re]
  have hsum_s : Summable (fun i : ZetaZeroIdx ↦
      ((s - zetaZeroVal i)⁻¹).re + ((s - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re) :=
    (summable_re_inv_sub_zetaZeroVal hs_re).add
      (((summable_re_inv_sub_zetaZeroVal hs_re).comp_injective
        zetaZeroOneSubConj.injective).congr fun i ↦ by simp [zetaZeroVal_zetaZeroOneSubConj])
  have hsum_s₁ : Summable (fun i : ZetaZeroIdx ↦
      ((s₁ - zetaZeroVal i)⁻¹).re + ((s₁ - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re) :=
    (summable_re_inv_sub_zetaZeroVal hs₁_re).add
      (((summable_re_inv_sub_zetaZeroVal hs₁_re).comp_injective
        zetaZeroOneSubConj.injective).congr fun i ↦ by simp [zetaZeroVal_zetaZeroOneSubConj])
  let g : ZetaZeroIdx → ℝ := fun i ↦
    (((s - zetaZeroVal i)⁻¹).re + ((s - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re) -
      κ * (((s₁ - zetaZeroVal i)⁻¹).re + ((s₁ - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re)
  have hsum_g : Summable g := hsum_s.sub (hsum_s₁.mul_left κ)
  have hg_nn : ∀ i : ZetaZeroIdx, 0 ≤ g i := by
    intro i
    have hstrip := zetaZeroVal_mem_criticalStrip i
    have hst := stechkin_pair_nonneg hσ1 hσ2 hstrip.1 hstrip.2.1 (d := γ - (zetaZeroVal i).im)
    have hle : κ * (((s₁ - zetaZeroVal i)⁻¹).re +
          ((s₁ - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re) ≤
        ((s - zetaZeroVal i)⁻¹).re + ((s - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re := by
      convert hst using 1
      · congr 1
        rw [Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply]
        simp only [s₁, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add, one_re, one_im,
          conj_re, conj_im]
        ring
      · rw [Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply]
        simp only [s, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add, one_re, one_im,
          conj_re, conj_im]
        ring
    dsimp [g]
    linarith
  have hne : i₀ ≠ zetaZeroOneSubConj i₀ := by
    intro h
    have hre := congrArg (fun j ↦ (zetaZeroVal j).re) h
    rw [zetaZeroVal_zetaZeroOneSubConj] at hre
    simp only [sub_re, one_re, conj_re] at hre
    linarith
  have hfin_le : ∑ i ∈ ({i₀, zetaZeroOneSubConj i₀} : Finset ZetaZeroIdx), g i ≤ ∑' i, g i :=
    hsum_g.sum_le_tsum _ (fun i _ ↦ hg_nn i)
  have hpair_sum : ∑ i ∈ ({i₀, zetaZeroOneSubConj i₀} : Finset ZetaZeroIdx), g i =
      2 * g i₀ := by
    rw [Finset.sum_pair hne]
    have hsym : g (zetaZeroOneSubConj i₀) = g i₀ := by
      dsimp [g]
      rw [zetaZeroVal_zetaZeroOneSubConj]
      have hinv2 : (1 : ℂ) - starRingEnd ℂ (1 - starRingEnd ℂ (zetaZeroVal i₀)) =
          zetaZeroVal i₀ := by
        simp [map_sub, map_one]
      rw [hinv2]
      ring
    linarith
  have hgi0 : g i₀ = (σ - β)⁻¹ + (σ - (1 - β))⁻¹ -
      κ * ((13 / 8 - β)⁻¹ + (13 / 8 - (1 - β))⁻¹) := by
    have hstrip := zetaZeroVal_mem_criticalStrip i₀
    dsimp [g, β]
    rw [Complex.inv_re, Complex.inv_re, Complex.inv_re, Complex.inv_re,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [s, s₁, γ, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add, one_re, one_im,
      conj_re, conj_im, neg_neg, zero_sub]
    have h1 : σ - (zetaZeroVal i₀).re ≠ 0 := by linarith [hstrip.2.1]
    have h2 : σ - (1 - (zetaZeroVal i₀).re) ≠ 0 := by linarith [hstrip.1]
    have h3 : 13 / 8 - (zetaZeroVal i₀).re ≠ 0 := by linarith [hstrip.2.1]
    have h4 : 13 / 8 - (1 - (zetaZeroVal i₀).re) ≠ 0 := by linarith [hstrip.1]
    field_simp
  have htsum_eq :
      (∑' i : ZetaZeroIdx,
          (((s - zetaZeroVal i)⁻¹).re + ((s - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re)) -
        κ * (∑' i : ZetaZeroIdx,
          (((s₁ - zetaZeroVal i)⁻¹).re + ((s₁ - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re)) =
      ∑' i : ZetaZeroIdx, g i := by
    rw [← tsum_mul_left, ← hsum_s.tsum_sub (hsum_s₁.mul_left κ)]
  have hu := archimedean_upper hσ1 hσ2 hγ
  have hl := archimedean_lower hγ
  have h2pi := log_two_pi_ge
  nlinarith

/-! ### Explicit Zero-Free Region -/

private lemma zetaZeroVal_re_lt_stechkin_pos {i : ZetaZeroIdx} (hγ : 20 ≤ (zetaZeroVal i).im) :
    (zetaZeroVal i).re < 1 - 1 / ((97 / 10 : ℝ) * Real.log (zetaZeroVal i).im) := by
  by_contra hcontra
  push Not at hcontra
  set β : ℝ := (zetaZeroVal i).re
  set γ : ℝ := (zetaZeroVal i).im
  set L : ℝ := Real.log γ
  have hstrip := zetaZeroVal_mem_criticalStrip i
  have hβ1 : β < 1 := hstrip.2.1
  have hL_ge : (14 : ℝ) / 5 ≤ L := log_twenty_ge.trans (Real.log_le_log (by norm_num) hγ)
  have hL_pos : 0 < L := by linarith
  have hβ_ge : (9 : ℝ) / 10 ≤ β := by
    have hden : (10 : ℝ) ≤ (97 / 10) * L := by linarith
    have hinv : 1 / ((97 / 10) * L) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  have hβ_half : (1 : ℝ) / 2 < β := by linarith
  set σ : ℝ := 1 + 1 / (3 * L)
  have hσ_sub1 : σ - 1 = 1 / (3 * L) := by dsimp [σ]; ring
  have hσ1 : 1 < σ := by
    have hpos : 0 < 1 / (3 * L) := by positivity
    dsimp [σ]; linarith
  have hσ2 : σ ≤ 47 / 42 := by
    have h1 : 1 / (3 * L) ≤ 5 / 42 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp [σ]; linarith
  have hσ4 : σ < 4 := by linarith
  have hσσ₁ : σ ≤ 13 / 8 := by linarith
  set κ : ℝ := (8 * σ - 4) / 9
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hκ_le : κ ≤ 104 / 189 := by dsimp [κ]; linarith
  have hκ_le1 : κ ≤ 1 := by linarith
  have h1mκ_le : (1 - κ) / 2 ≤ 5 / 18 := by dsimp [κ]; linarith
  have h1mκ_ge : (85 : ℝ) / 378 ≤ (1 - κ) / 2 := by dsimp [κ]; linarith
  have hk0 : (-logDeriv riemannZeta (σ : ℂ)).re -
      κ * (-logDeriv riemannZeta (((13 / 8 : ℝ) : ℂ))).re ≤ 3 * L := by
    have h1 := re_neg_logDeriv_riemannZeta_lt_inv_sub_one hσ1 hσ4
    have h2 := re_neg_logDeriv_riemannZeta_nonneg (x := 13 / 8) (by norm_num)
    have hinv : (σ - 1)⁻¹ = 3 * L := by rw [hσ_sub1, one_div, inv_inv]
    rw [hinv] at h1
    nlinarith
  have hk1 := stechkin_diff_upper_keep hσ1 hσ2 hγ hβ_half
  have hk2 := stechkin_diff_upper_drop hσ1 hσ2 (t := 2 * γ) (by linarith)
  have hk3 := stechkin_diff_upper_drop hσ1 hσ2 (t := 3 * γ) (by linarith)
  have hk4 := stechkin_diff_upper_drop hσ1 hσ2 (t := 4 * γ) (by linarith)
  have hcomb := stechkin_trig_combination_nonneg (σ := σ) (σ₁ := 13 / 8) (κ := κ) (γ := γ)
    hσ1 hσσ₁ hκ_le1
  have hlog2 : Real.log (2 * γ) ≤ L + 7 / 10 := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith [log_two_le]
  have hlog3 : Real.log (3 * γ) ≤ L + 11 / 10 := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith [log_three_le]
  have hlog4 : Real.log (4 * γ) ≤ L + 14 / 10 := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith [log_four_le]
  have haux1 : (13 / 8 - β)⁻¹ ≤ 8 / 5 := by
    rw [inv_le_comm₀ (by linarith only [hβ1]) (by norm_num)]; linarith only [hβ1]
  have haux2 : (13 / 8 - (1 - β))⁻¹ ≤ 40 / 61 := by
    rw [inv_le_comm₀ (by linarith only [hβ_ge]) (by norm_num)]; linarith only [hβ_ge]
  have haux3 : (42 : ℝ) / 47 ≤ (σ - (1 - β))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by linarith only [hσ1, hβ_ge])]; linarith only [hσ2, hβ1]
  have hβ_corr :
      κ * ((13 / 8 - β)⁻¹ + (13 / 8 - (1 - β))⁻¹) - (σ - (1 - β))⁻¹ ≤
        (104 / 189) * (8 / 5 + 40 / 61) - 42 / 47 := by
    have hsum_pos : 0 < (13 / 8 - β)⁻¹ + (13 / 8 - (1 - β))⁻¹ :=
      add_pos (inv_pos.mpr (by linarith only [hβ1])) (inv_pos.mpr (by linarith only [hβ_ge]))
    nlinarith only [hκ_pos, hκ_le, haux1, haux2, haux3, hsum_pos]
  have hσ_sub_β_pos : 0 < σ - β := by linarith only [hσ1, hβ1]
  have hσ_sub_β_le : σ - β ≤ (127 / 291) / L := by
    have h1 : σ - β ≤ 1 / (3 * L) + 1 / ((97 / 10) * L) := by
      have hσ_def : σ = 1 + 1 / (3 * L) := rfl
      linarith only [hσ_def, hcontra]
    have h2 : 1 / (3 * L) + 1 / ((97 / 10) * L) = (127 / 291) / L := by
      have hLne : L ≠ 0 := hL_pos.ne'
      field_simp; ring
    linarith only [h1, h2]
  have hmain_ge : (291 / 127) * L ≤ (σ - β)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hσ_sub_β_pos]
    calc σ - β ≤ (127 / 291) / L := hσ_sub_β_le
      _ = ((291 / 127) * L)⁻¹ := by
        have hLne : L ≠ 0 := hL_pos.ne'
        field_simp
  have h1mκ_nn : 0 ≤ (1 - κ) / 2 := by linarith only [h1mκ_ge]
  have hmul2 : (1 - κ) / 2 * (Real.log (2 * γ) - 11 / 6) ≤
      (1 - κ) / 2 * (L + 7 / 10 - 11 / 6) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlog2]) h1mκ_nn
  have hmul3 : (1 - κ) / 2 * (Real.log (3 * γ) - 11 / 6) ≤
      (1 - κ) / 2 * (L + 11 / 10 - 11 / 6) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlog3]) h1mκ_nn
  have hmul4 : (1 - κ) / 2 * (Real.log (4 * γ) - 11 / 6) ≤
      (1 - κ) / 2 * (L + 14 / 10 - 11 / 6) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlog4]) h1mκ_nn
  have h1mκ_L : (1 - κ) / 2 * L ≤ (5 / 18) * L :=
    mul_le_mul_of_nonneg_right h1mκ_le hL_pos.le
  change (-logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re -
      κ * (-logDeriv riemannZeta (((13 / 8 : ℝ) : ℂ) + (γ : ℂ) * I)).re ≤
    (1 - κ) / 2 * (L - 11 / 6) + 3 / 100 -
      ((σ - β)⁻¹ + (σ - (1 - β))⁻¹ - κ * ((13 / 8 - β)⁻¹ + (13 / 8 - (1 - β))⁻¹)) at hk1
  change (-logDeriv riemannZeta ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re -
      κ * (-logDeriv riemannZeta (((13 / 8 : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re ≤
    (1 - κ) / 2 * (Real.log (2 * γ) - 11 / 6) + 3 / 100 at hk2
  change (-logDeriv riemannZeta ((σ : ℂ) + ((3 * γ : ℝ) : ℂ) * I)).re -
      κ * (-logDeriv riemannZeta (((13 / 8 : ℝ) : ℂ) + ((3 * γ : ℝ) : ℂ) * I)).re ≤
    (1 - κ) / 2 * (Real.log (3 * γ) - 11 / 6) + 3 / 100 at hk3
  change (-logDeriv riemannZeta ((σ : ℂ) + ((4 * γ : ℝ) : ℂ) * I)).re -
      κ * (-logDeriv riemannZeta (((13 / 8 : ℝ) : ℂ) + ((4 * γ : ℝ) : ℂ) * I)).re ≤
    (1 - κ) / 2 * (Real.log (4 * γ) - 11 / 6) + 3 / 100 at hk4
  have h_sum_ineq :
      1216 * (σ - β)⁻¹ ≤
        713 * (3 * L) + 2329 * ((5 / 18) * L) +
          (2329 * (3 / 100) - 2329 * ((85 / 378) * (11 / 6)) +
            (5 / 18) * (745 * (7 / 10) + 304 * (11 / 10) + 64 * (14 / 10)) +
            1216 * ((104 / 189) * (8 / 5 + 40 / 61) - 42 / 47)) := by
    linarith only [hcomb, hk0, hk1, hk2, hk3, hk4, hmul2, hmul3, hmul4,
      h1mκ_L, h1mκ_ge, h1mκ_le, hβ_corr]
  have hconst_neg :
      (2329 * (3 / 100) - 2329 * ((85 / 378) * (11 / 6)) +
        (5 / 18) * (745 * (7 / 10) + 304 * (11 / 10) + 64 * (14 / 10)) +
        1216 * ((104 / 189) * (8 / 5 + 40 / 61) - 42 / 47) : ℝ) < 0 := by norm_num
  linarith only [h_sum_ineq, hmain_ge, hconst_neg, hL_pos]

/-- Explicit Stechkin zero-free region: every nontrivial zero `ρ` of `riemannZeta` with
`20 ≤ |Im ρ|` satisfies `Re ρ < 1 - 1 / ((97 / 10) * Real.log |Im ρ|)`. -/
theorem zetaZeroVal_re_lt_stechkin (i : ZetaZeroIdx) (hγ : 20 ≤ |(zetaZeroVal i).im|) :
    (zetaZeroVal i).re < 1 - 1 / ((97 / 10 : ℝ) * Real.log |(zetaZeroVal i).im|) := by
  rcases le_or_gt 0 (zetaZeroVal i).im with hnn | hneg
  · rw [abs_of_nonneg hnn] at hγ ⊢
    exact zetaZeroVal_re_lt_stechkin_pos hγ
  · have hpos : 20 ≤ (zetaZeroVal (zetaZeroConj i)).im := by
      rw [zetaZeroVal_zetaZeroConj, conj_im]
      rw [abs_of_neg hneg] at hγ
      exact hγ
    have hbd := zetaZeroVal_re_lt_stechkin_pos hpos
    rw [zetaZeroVal_zetaZeroConj, conj_re, conj_im] at hbd
    rwa [abs_of_neg hneg]

end Complex
