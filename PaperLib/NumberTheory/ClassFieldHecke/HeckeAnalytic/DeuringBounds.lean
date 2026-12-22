/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.DeuringSieve
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HadamardDeriv

import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Rat

/-!
# Analytical Bounds for Deuring–Heilbronn Zero Repulsion

This helper module provides the elementary inequalities, conductor logarithm comparisons, Dedekind
zeta prime-power sum bounds, and the Dirichlet-side upper bound on the `k`-th logarithmic
derivative combination `(-1)^k (J_k(χ) + J_k(χ χ₁)) / k!` used in `DeuringHeilbronn.lean`.

## Main results

- `norm_inv_pow_sub_inv_pow_le`: perturbation bound for `a⁻¹ ^ (k + 1) - b⁻¹ ^ (k + 1)`.
- `turan_powerSum_exp_lower_bound`: exponential lower bound `exp (-11 Nmax)` on Turán's power-sum
  factor `(N / (24 e (10 Nmax + N))) ^ N`.
- `conductor_log_le_helpers`: comparison inequalities for the analytic conductor logarithm `log M`.
- `zeta_prime_pow_tsum_le`: prime-power sum bound from the strip bound on `-ζ'_K / ζ_K`.
- `dirichlet_kth_deriv_bound`: full three-range Dirichlet upper bound (small norms, large primes
  via the Deuring sieve, and large higher prime powers).
-/

public noncomputable section

open Complex Filter IsDedekindDomain Metric Set Topology TauCeti.GlobalNumberFields
open scoped BigOperators NumberField Real

attribute [local instance] Classical.propDecidable

namespace TauCeti.LFunctions

/-! ### 1. Elementary Real & Complex Inequalities -/

/-- Perturbation bound for `(k + 1)`-st powers of reciprocals outside the disk of radius `r`. -/
theorem norm_inv_pow_sub_inv_pow_le {a b : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : r ≤ ‖a‖) (hb : r ≤ ‖b‖) (k : ℕ) :
    ‖a⁻¹ ^ (k + 1) - b⁻¹ ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖a - b‖ / r ^ (k + 2) := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr ha).ne'
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hr hb).ne'
  have hgeom : ∀ m : ℕ, a⁻¹ ^ (m + 1) - b⁻¹ ^ (m + 1) =
      (a⁻¹ - b⁻¹) * ∑ j ∈ Finset.range (m + 1), a⁻¹ ^ j * b⁻¹ ^ (m - j) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add]
      have hshift : ∑ j ∈ Finset.range (m + 1), a⁻¹ ^ j * b⁻¹ ^ (m + 1 - j) =
          b⁻¹ * ∑ j ∈ Finset.range (m + 1), a⁻¹ ^ j * b⁻¹ ^ (m - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show m + 1 - j = m - j + 1 by omega, pow_succ]; ring
      rw [hshift, show (a⁻¹ - b⁻¹) * (b⁻¹ * ∑ j ∈ Finset.range (m + 1), a⁻¹ ^ j * b⁻¹ ^ (m - j)) =
        b⁻¹ * ((a⁻¹ - b⁻¹) * ∑ j ∈ Finset.range (m + 1), a⁻¹ ^ j * b⁻¹ ^ (m - j)) by ring, ← ih]
      ring
  have hdiff : ‖a⁻¹ - b⁻¹‖ ≤ ‖a - b‖ / r ^ 2 := by
    rw [show a⁻¹ - b⁻¹ = -(a - b) / (a * b) by field_simp [ha0, hb0]; ring,
      norm_div, norm_neg, norm_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (by nlinarith [mul_le_mul ha hb hr.le (norm_nonneg a)])
  have hsum : ‖∑ j ∈ Finset.range (k + 1), a⁻¹ ^ j * b⁻¹ ^ (k - j)‖ ≤
      ((k + 1 : ℕ) : ℝ) / r ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range (k + 1), ‖a⁻¹ ^ j * b⁻¹ ^ (k - j)‖ ≤ 1 / r ^ k := fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, inv_pow, inv_pow,
        show (1 : ℝ) / r ^ k = (r ^ j)⁻¹ * (r ^ (k - j))⁻¹ by
          rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hjk, one_div]]
      exact mul_le_mul (inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le ha _))
        (inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le hb _)) (by positivity) (by positivity)
    exact (Finset.sum_le_sum hterm).trans_eq (by simp [div_eq_mul_inv])
  rw [hgeom k, norm_mul]
  calc _ ≤ (‖a - b‖ / r ^ 2) * (((k + 1 : ℕ) : ℝ) / r ^ k) :=
        mul_le_mul hdiff hsum (norm_nonneg _) (by positivity)
    _ = ((k + 1 : ℕ) : ℝ) * ‖a - b‖ / r ^ (k + 2) := by
        rw [show k + 2 = 2 + k by omega, pow_add]; ring

private lemma half_lt_log_two_dh : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt zero_lt_two]
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 4 := by
    rw [← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Exponential lower bound on Turán's power-sum factor `(N / (24 e (10 Nmax + N))) ^ N`. -/
theorem turan_powerSum_exp_lower_bound {N Nmax : ℕ} (hN1 : 1 ≤ N) (hNle : N ≤ Nmax) :
    Real.exp (-11 * (Nmax : ℝ)) ≤
      ((N : ℝ) / (24 * Real.exp 1 * (((10 * Nmax : ℕ) : ℝ) + (N : ℝ)))) ^ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNmpos : (0 : ℝ) < (Nmax : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ (Nmax : ℝ) := by exact_mod_cast hNle
  set x : ℝ := (N : ℝ) / (Nmax : ℝ)
  have hxpos : 0 < x := div_pos hNpos hNmpos
  have hxpow : Real.exp (-(Nmax : ℝ)) ≤ x ^ N := by
    have hlog : Real.log (x⁻¹) ≤ x⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)).trans (by linarith)
    have hmul : (N : ℝ) * Real.log (x⁻¹) ≤ (Nmax : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog hNpos.le
      have h2 : (N : ℝ) * x⁻¹ = (Nmax : ℝ) := by dsimp only [x]; field_simp [hNpos.ne', hNmpos.ne']
      linarith
    rw [Real.log_inv, mul_neg] at hmul
    calc Real.exp (-(Nmax : ℝ)) ≤ Real.exp ((N : ℝ) * Real.log x) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log x)) ^ N := by rw [← Real.exp_natCast_mul]
      _ = x ^ N := by rw [Real.exp_log hxpos]
  have hden_le : 24 * Real.exp 1 * 11 ≤ Real.exp 10 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow : (2 : ℝ) ^ (10 : ℕ) ≤ Real.exp 10 :=
      (pow_le_pow_left₀ (by norm_num) h2e 10).trans_eq (by rw [← Real.exp_natCast_mul]; norm_num)
    norm_num at hpow; linarith
  have hconst : Real.exp (-10 * (Nmax : ℝ)) ≤ (1 / (24 * Real.exp 1 * 11)) ^ N := by
    have hbase : Real.exp (-10 : ℝ) ≤ 1 / (24 * Real.exp 1 * 11) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hden_le
    calc Real.exp (-10 * (Nmax : ℝ))
        ≤ Real.exp (-10 * (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-10 : ℝ)) ^ N := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ (1 / (24 * Real.exp 1 * 11)) ^ N := pow_le_pow_left₀ (Real.exp_pos _).le hbase N
  have hbase_le : x * (1 / (24 * Real.exp 1 * 11)) ≤
      (N : ℝ) / (24 * Real.exp 1 * (((10 * Nmax : ℕ) : ℝ) + (N : ℝ))) := by
    dsimp only [x]
    rw [mul_one_div, div_div]
    refine div_le_div_of_nonneg_left hNpos.le (by positivity) ?_
    have h11 : ((10 * Nmax : ℕ) : ℝ) + (N : ℝ) ≤ 11 * (Nmax : ℝ) := by push_cast; linarith
    have hm := mul_le_mul_of_nonneg_left h11 (by positivity : (0 : ℝ) ≤ 24 * Real.exp 1)
    linarith
  calc Real.exp (-11 * (Nmax : ℝ))
      = Real.exp (-(Nmax : ℝ)) * Real.exp (-10 * (Nmax : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ x ^ N * (1 / (24 * Real.exp 1 * 11)) ^ N :=
        mul_le_mul hxpow hconst (Real.exp_pos _).le (pow_nonneg hxpos.le N)
    _ = (x * (1 / (24 * Real.exp 1 * 11))) ^ N := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase_le N

/-- The geometric error `4 Nmax (1 / 10)^k` is absorbed into `1/2 * exp (-11 Nmax)` for
`k ≥ 10 Nmax` and `Nmax ≥ 16`. -/
theorem small_error_crushed_by_exp {Nmax k : ℕ} (hN16 : 16 ≤ Nmax) (hk : 10 * Nmax ≤ k) :
    4 * (Nmax : ℝ) * (1 / 10 : ℝ) ^ k ≤ (1 / 2 : ℝ) * Real.exp (-11 * (Nmax : ℝ)) := by
  have hN16r : (16 : ℝ) ≤ (Nmax : ℝ) := by exact_mod_cast hN16
  have h10_exp : (1 / 10 : ℝ) ≤ Real.exp (-2 : ℝ) := by
    rw [Real.exp_neg, one_div]; refine inv_anti₀ (Real.exp_pos 2) ?_
    have he := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have h8N : 8 * (Nmax : ℝ) ≤ Real.exp (9 * (Nmax : ℝ)) := by
    linarith [Real.add_one_le_exp (9 * (Nmax : ℝ))]
  have hpow : (1 / 10 : ℝ) ^ k ≤ Real.exp (-20 * (Nmax : ℝ)) :=
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans
      (pow_le_pow_left₀ (by norm_num) h10_exp _)).trans_eq
      (by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring)
  have hmul : 8 * (Nmax : ℝ) * (1 / 10 : ℝ) ^ k ≤ Real.exp (-11 * (Nmax : ℝ)) :=
    (mul_le_mul h8N hpow (by positivity) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  linarith

/-- Exponential upper bound `4^(k + 1) (k + 1) ≤ exp (33 Nmax)` for `k + 1 ≤ 11 Nmax`. -/
theorem four_pow_k_add_one_mul_le_exp {Nmax k : ℕ} (hk : k + 1 ≤ 11 * Nmax) :
    (4 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ≤ Real.exp (33 * (Nmax : ℝ)) := by
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have h1 : (4 : ℝ) ^ (k + 1) ≤ Real.exp (2 * ((k + 1 : ℕ) : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) he2 _).trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; ring)
  have h2 : ((k + 1 : ℕ) : ℝ) ≤ Real.exp ((k + 1 : ℕ) : ℝ) :=
    le_trans (by linarith) (Real.add_one_le_exp ((k + 1 : ℕ) : ℝ))
  calc (4 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ)
      ≤ Real.exp (2 * ((k + 1 : ℕ) : ℝ)) * Real.exp ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (3 * ((k + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (33 * (Nmax : ℝ)) := Real.exp_le_exp.mpr (by
        have hkr : ((k + 1 : ℕ) : ℝ) ≤ 11 * (Nmax : ℝ) := by exact_mod_cast hk
        linarith)

private lemma dyadic_log_pow_rpow_sum_le {α Y₀ : ℝ} (hα0 : 0 < α) (hα80 : α ≤ 1 / 80)
    (hY2 : 2 ≤ Y₀) (k J : ℕ) :
    ∑ j ∈ Finset.range (J + 1),
        (Real.log (2 * ((2 : ℝ) ^ j * Y₀))) ^ (k + 1) / (k.factorial : ℝ) *
          ((2 : ℝ) ^ j * Y₀) ^ (-α) ≤
      16 * (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / α ^ (k + 2) := by
  set q : ℝ := (2 : ℝ) ^ (-(α / 2))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two_dh
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
  set u : ℝ := (α / 2) * Real.log 2
  have hu_pos : 0 < u := mul_pos (by linarith) hlog2_pos
  have hu_le1 : u ≤ 1 := by dsimp only [u]; nlinarith
  have hq_le : q ≤ (1 + u)⁻¹ := by
    have h1u : 0 < 1 + u := by linarith
    have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hq_eq : q = (Real.exp u)⁻¹ := by
      dsimp only [q, u]
      rw [Real.rpow_def_of_pos zero_lt_two,
        show Real.log 2 * -(α / 2) = -((α / 2) * Real.log 2) by ring, Real.exp_neg]
    rw [hq_eq]; exact inv_anti₀ h1u hexp
  have h1q_ge : α / 8 ≤ 1 - q := by
    have h1u_pos : 0 < 1 + u := by linarith
    have hfrac : u / (1 + u) = 1 - (1 + u)⁻¹ := by field_simp [h1u_pos.ne']; ring
    have hge : α / 8 ≤ u / (1 + u) := by
      rw [le_div_iff₀ h1u_pos]
      have hu_ge : α / 4 ≤ u := by dsimp only [u]; nlinarith [half_lt_log_two_dh]
      nlinarith
    linarith
  have hterm (j : ℕ) :
      (Real.log (2 * ((2 : ℝ) ^ j * Y₀))) ^ (k + 1) / (k.factorial : ℝ) *
        ((2 : ℝ) ^ j * Y₀) ^ (-α) ≤
      (2 * ((k + 1 : ℕ) : ℝ) * (2 / α) ^ (k + 1)) * q ^ j := by
    set U : ℝ := (2 : ℝ) ^ j * Y₀
    have hU2 : 2 ≤ U := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); dsimp only [U]; nlinarith
    have hUpos : 0 < U := by linarith
    have hlog_nn : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
    have hx_le : ((α / 2) * Real.log (2 * U)) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
        2 * U ^ (α / 2) := by
      calc _ ≤ Real.exp ((α / 2) * Real.log (2 * U)) :=
            Real.pow_div_factorial_le_exp _ (by positivity) (k + 1)
        _ = (2 : ℝ) ^ (α / 2) * U ^ (α / 2) := by
            rw [← Real.mul_rpow zero_le_two hUpos.le, Real.rpow_def_of_pos (by linarith)]
            congr 1; ring
        _ ≤ 2 * U ^ (α / 2) := mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : α / 2 ≤ 1)).trans_eq
              (Real.rpow_one 2)) (Real.rpow_nonneg hUpos.le _)
    have hlog_bd : (Real.log (2 * U)) ^ (k + 1) / (k.factorial : ℝ) ≤
        2 * ((k + 1 : ℕ) : ℝ) * (2 / α) ^ (k + 1) * U ^ (α / 2) := by
      have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [show ((α / 2) * Real.log (2 * U)) ^ (k + 1) / ((k + 1).factorial : ℝ) =
          (α / 2) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
            ((Real.log (2 * U)) ^ (k + 1) / (k.factorial : ℝ)) by
        rw [mul_pow, Nat.factorial_succ]; push_cast; field_simp [hfac.ne']] at hx_le
      have hmul := mul_le_mul_of_nonneg_left hx_le
        (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (2 / α) ^ (k + 1))
      rw [← mul_assoc, show ((k + 1 : ℕ) : ℝ) * (2 / α) ^ (k + 1) *
          ((α / 2) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) = 1 by
        rw [div_pow, div_pow]; field_simp [hα0.ne'], one_mul] at hmul
      linarith
    have hUpow : U ^ (α / 2) * U ^ (-α) ≤ q ^ j := by
      rw [← Real.rpow_add hUpos, show α / 2 + -α = -(α / 2) by ring,
        Real.mul_rpow (by positivity) (by linarith), show ((2 : ℝ) ^ j) ^ (-(α / 2)) = q ^ j by
          dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring]
      have hYle1 : Y₀ ^ (-(α / 2)) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -(α / 2) ≤ 0)).trans_eq
          (Real.rpow_zero Y₀)
      nlinarith [pow_nonneg hq_pos.le j]
    calc _ ≤ (2 * ((k + 1 : ℕ) : ℝ) * (2 / α) ^ (k + 1)) * (U ^ (α / 2) * U ^ (-α)) := by
          have hm := mul_le_mul_of_nonneg_right hlog_bd (Real.rpow_nonneg hUpos.le (-α)); linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hUpow (by positivity)
  have hgeom : ∑ j ∈ Finset.range (J + 1), q ^ j ≤ 8 / α := by
    have hq_ne1 : q ≠ 1 := by linarith
    have h1q_pos : 0 < 1 - q := by linarith
    rw [geom_sum_eq hq_ne1, show (q ^ (J + 1) - 1) / (q - 1) = (1 - q ^ (J + 1)) / (1 - q) by
      field_simp [h1q_pos.ne']; ring, div_le_div_iff₀ h1q_pos hα0]
    nlinarith [pow_nonneg hq_pos.le (J + 1)]
  calc _ ≤ (2 * ((k + 1 : ℕ) : ℝ) * (2 / α) ^ (k + 1)) * ∑ j ∈ Finset.range (J + 1), q ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ (2 * ((k + 1 : ℕ) : ℝ) * (2 / α) ^ (k + 1)) * (8 / α) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 16 * (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / α ^ (k + 2) := by
        rw [div_pow, show α ^ (k + 2) = α ^ (k + 1) * α by rw [pow_succ]]
        field_simp [hα0.ne']; ring

/-! ### 2. Conductor Log Inequalities and Zeta Prime-Power Bounds -/

/-- Standard comparison inequalities for the analytic conductor logarithm `log M`. -/
theorem conductor_log_le_helpers {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) {T : ℝ} (hT1 : 1 ≤ T)
    (hQ2 : 2 ≤ (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K)) :
    let n : ℕ := Module.finrank ℚ K
    let Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
    let M : ℝ := (Q : ℝ) * T ^ n
    (1 / 2 : ℝ) < Real.log M ∧ Real.log (Q : ℝ) ≤ Real.log M ∧
    Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ Real.log M ∧
    (n : ℝ) * Real.log (T + 4) ≤ 3 * Real.log M ∧
    Real.log ((Q : ℝ) * (3 : ℝ) ^ n) ≤ 3 * Real.log M := by
  intro n Q M
  have hQ2r : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hTn1 : 1 ≤ T ^ n := one_le_pow₀ hT1
  have hQ_le_M : (Q : ℝ) ≤ M := le_mul_of_one_le_right (by linarith) hTn1
  have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log M := Real.log_le_log (by linarith) hQ_le_M
  have hL_half : 1 / 2 < Real.log M :=
    lt_of_lt_of_le half_lt_log_two_dh ((Real.log_le_log zero_lt_two hQ2r).trans hlogQ_le)
  have hm_pos : 1 ≤ Ideal.absNorm 𝔪.finitePart :=
    Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)
  have hlogm_le : Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ Real.log M := by
    have hd1 : 1 ≤ (NumberField.discr K).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
    have hm_le_Q : Ideal.absNorm 𝔪.finitePart ≤ Q :=
      (Nat.le_mul_of_pos_left _ hd1).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow n n hn1))
    exact (Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hm_le_Q)).trans hlogQ_le
  have h32n (hne : n ≠ 1) : (2 : ℝ) ^ n ≤ (Q : ℝ) := by
    have hn2 : 2 ≤ n := by omega
    have h3d : 3 ≤ (NumberField.discr K).natAbs :=
      ClassFieldTheory.three_le_natAbs_discr_of_one_lt_finrank (K := K) (by omega)
    have hQ_ge : 2 ^ n ≤ Q := (Nat.pow_le_pow_left hn2 n).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hm_pos))
    exact_mod_cast hQ_ge
  have h5Q3 : (5 : ℝ) ^ n ≤ (Q : ℝ) ^ 3 := by
    by_cases hn_eq : n = 1
    · rw [hn_eq, pow_one]; have hq : (Q : ℝ) ^ 3 = (Q : ℝ) * (Q : ℝ) * (Q : ℝ) := by ring
      nlinarith
    · calc (5 : ℝ) ^ n ≤ (8 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = ((2 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num
        _ ≤ (Q : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (h32n hn_eq) 3
  have h3Q2 : (3 : ℝ) ^ n ≤ (Q : ℝ) ^ 2 := by
    by_cases hn_eq : n = 1
    · rw [hn_eq, pow_one]; nlinarith
    · calc (3 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
        _ ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (h32n hn_eq) 2
  have hlogT4 : (n : ℝ) * Real.log (T + 4) ≤ 3 * Real.log M := by
    have hprod : (T + 4) ^ n ≤ M ^ 3 := by
      have hT3 : T ^ n ≤ (T ^ n) ^ 3 := by
        have ht : (T ^ n) ^ 3 = T ^ n * T ^ n * T ^ n := by ring
        nlinarith
      calc (T + 4) ^ n ≤ (5 * T) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = (5 : ℝ) ^ n * T ^ n := mul_pow 5 T n
        _ ≤ (Q : ℝ) ^ 3 * (T ^ n) ^ 3 := mul_le_mul h5Q3 hT3 (by positivity) (by positivity)
        _ = M ^ 3 := by dsimp only [M]; rw [mul_pow]
    have hle := Real.log_le_log (by positivity) hprod
    rwa [Real.log_pow, Real.log_pow] at hle
  have hlogQ3 : Real.log ((Q : ℝ) * (3 : ℝ) ^ n) ≤ 3 * Real.log M := by
    have h1 : (Q : ℝ) * (3 : ℝ) ^ n ≤ M ^ 3 := by
      calc (Q : ℝ) * (3 : ℝ) ^ n ≤ (Q : ℝ) * (Q : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h3Q2 (by linarith)
        _ = (Q : ℝ) ^ 3 := by ring
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by linarith) hQ_le_M 3
    have hle := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at hle
  exact ⟨hL_half, hlogQ_le, hlogm_le, hlogT4, hlogQ3⟩

/-- Bound on `∑_{𝔭, e} log N(𝔭) / N(𝔭)^((e+1) σ)` deduced from the upper bound on `-ζ'_K / ζ_K`. -/
theorem zeta_prime_pow_tsum_le {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) {A L σ : ℝ} (hA1 : 1 ≤ A) (hσ1 : 1 < σ)
    (hlogm : Real.log (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ L)
    (hlogQ3 : Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
      (3 : ℝ) ^ (Module.finrank ℚ K)) ≤ 3 * L)
    (hdrop : (-logDeriv (LSeries (TauCeti.normCoeff K
        (1 : RayClassCharacter 𝔪).toUnitaryIdealWeight.toIdealArithmeticFunction))
        (σ : ℂ)).re ≤ (((σ : ℂ) - 1)⁻¹).re + A * Real.log ((((NumberField.discr K).natAbs *
        Ideal.absNorm 𝔪.finitePart * (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
        (3 : ℝ) ^ (Module.finrank ℚ K))) :
    Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * σ)) ∧
    ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * σ) ≤
      (σ - 1)⁻¹ + (3 * A + 1) * L := by
  have hre : 1 < (σ : ℂ).re := by simpa using hσ1
  obtain ⟨hsum1, heq1⟩ := re_neg_logDeriv_LSeries_eq_tsum (1 : TauCeti.UnitaryIdealWeight K) hre
  have hterm_eq (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        (((1 : TauCeti.UnitaryIdealWeight K).val pe.1.asIdeal /
          (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (σ : ℂ)) ^ (pe.2 + 1)).re =
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * σ) := by
    have h1w : (1 : TauCeti.UnitaryIdealWeight K).val pe.1.asIdeal = 1 := by
      change (1 : TauCeti.MultiplicativeIdealWeight K) pe.1.asIdeal = 1
      rw [TauCeti.MultiplicativeIdealWeight.one_apply, ite_eq_right pe.1.ne_bot]
    rw [h1w, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_div, ← Complex.ofReal_pow,
      Complex.ofReal_re, one_div, inv_pow,
      ← Real.rpow_natCast ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ σ),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm σ, div_eq_mul_inv]
  refine ⟨hsum1.congr hterm_eq, ?_⟩
  rw [← tsum_congr hterm_eq, ← heq1]
  have heul := (euler_correction_logDeriv_bound (1 : RayClassCharacter 𝔪) (s := (σ : ℂ)) hre).2
  rw [show (PrimitiveRayClassCharacter.of
        (1 : RayClassCharacter 𝔪)).character.toUnitaryIdealWeight =
        (1 : TauCeti.UnitaryIdealWeight K) by
      rw [PrimitiveRayClassCharacter.of_one, PrimitiveRayClassCharacter.character_one,
        RayClassCharacter.toUnitaryIdealWeight_one]] at heul
  have hre_diff := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans heul)
  rw [Complex.sub_re] at hre_diff
  have hpole : (((σ : ℂ) - 1)⁻¹).re = (σ - 1)⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hpole] at hdrop
  nlinarith [mul_le_mul_of_nonneg_left hlogQ3 (by linarith : (0 : ℝ) ≤ A)]

private lemma rayClassCharacter_prime_comb_norm_le {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} {χ₁ : RayClassCharacter 𝔪} (hsq : χ₁ ^ 2 = 1) (χ : RayClassCharacter 𝔪)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ‖if χ₁ = 1 then χ.toUnitaryIdealWeight.val 𝔭.asIdeal
      else χ.toUnitaryIdealWeight.val 𝔭.asIdeal + (χ * χ₁).toUnitaryIdealWeight.val 𝔭.asIdeal‖ ≤
      if χ₁ = 1 then (1 : ℝ) else 1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re := by
  by_cases h1 : χ₁ = 1
  · simp only [ite_eq_left h1]; exact χ.toUnitaryIdealWeight.norm_le_one 𝔭.asIdeal
  · simp only [ite_eq_right h1]
    have hmul (ψ₁ ψ₂ : RayClassCharacter 𝔪) :
        (ψ₁ * ψ₂).toUnitaryIdealWeight.val 𝔭.asIdeal =
        ψ₁.toUnitaryIdealWeight.val 𝔭.asIdeal * ψ₂.toUnitaryIdealWeight.val 𝔭.asIdeal := by
      rw [RayClassCharacter.val_toUnitaryIdealWeight, RayClassCharacter.val_toUnitaryIdealWeight,
        RayClassCharacter.val_toUnitaryIdealWeight,
        RayClassCharacter.toMultiplicativeIdealWeight_mul,
        TauCeti.MultiplicativeIdealWeight.mul_apply]
    rw [hmul χ χ₁, show χ.toUnitaryIdealWeight.val 𝔭.asIdeal +
        χ.toUnitaryIdealWeight.val 𝔭.asIdeal * χ₁.toUnitaryIdealWeight.val 𝔭.asIdeal =
        χ.toUnitaryIdealWeight.val 𝔭.asIdeal * (1 + χ₁.toUnitaryIdealWeight.val 𝔭.asIdeal) by ring,
      norm_mul, ← RayClassCharacter.val_toUnitaryIdealWeight]
    by_cases h𝔭 : 𝔭 ∈ 𝔪.support
    · have hzero (ψ : RayClassCharacter 𝔪) : ψ.toUnitaryIdealWeight.val 𝔭.asIdeal = 0 := by
        rw [RayClassCharacter.val_toUnitaryIdealWeight,
          ← TauCeti.MultiplicativeIdealWeight.mem_badPrimes,
          RayClassCharacter.badPrimes_toMultiplicativeIdealWeight]
        exact h𝔭
      rw [hzero χ, hzero χ₁]; simp
    · have hsq_val : (χ₁.toUnitaryIdealWeight.val 𝔭.asIdeal) ^ 2 = 1 := by
        rw [sq, ← hmul χ₁ χ₁, ← sq, hsq, RayClassCharacter.val_toUnitaryIdealWeight,
          RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _
            (Ideal.isPrimeTo_asIdeal_iff.mpr (by simpa using h𝔭)),
          RayClassCharacter.onIdeals_apply, MonoidHom.one_apply, Units.val_one]
      rcases sq_eq_one_iff.mp hsq_val with hv | hv
      · rw [hv, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num)]
        simp only [Complex.one_re]
        linarith [χ.toUnitaryIdealWeight.norm_le_one 𝔭.asIdeal]
      · rw [hv]; simp

/-! ### 3. Dirichlet-Side Upper Bound (Finite-Sum Split: Small, Large Primes, Higher Powers) -/

private def dirTermNorm {K : Type} [Field K] [NumberField K]
    (coeff : HeightOneSpectrum (𝓞 K) × ℕ → ℂ) (α : ℝ) (k : ℕ)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℝ :=
  ‖coeff pe‖ * (2 * α) ^ (k + 1) *
    (Real.log (Ideal.absNorm pe.1.asIdeal) /
      (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + α))) *
    ((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k / (k.factorial : ℝ))

private lemma dirTermNorm_nonneg {K : Type} [Field K] [NumberField K]
    (coeff : HeightOneSpectrum (𝓞 K) × ℕ → ℂ) {α : ℝ} (hα0 : 0 < α) (k : ℕ)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) : 0 ≤ dirTermNorm coeff α k pe := by
  have hN2 := TauCeti.two_le_absNorm_asIdeal_real pe.1
  have hlog : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) := Real.log_nonneg (by linarith)
  exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _))
    (div_nonneg hlog (Real.rpow_nonneg (by linarith) _)))
    (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog) _) (Nat.cast_nonneg _))

private lemma dirichlet_finset_small_le {K : Type} [Field K] [NumberField K]
    {coeff : HeightOneSpectrum (𝓞 K) × ℕ → ℂ} (hcoeff2 : ∀ pe, ‖coeff pe‖ ≤ 2)
    {α L Y₀ A : ℝ} {Nmax k : ℕ} (hα0 : 0 < α) (hY_log : 2 * α * Real.log Y₀ ≤ (k : ℝ) / 100)
    (hNmax_zeta : 4 + 4 * (3 * A + 1) * (α * L) ≤ (Nmax : ℝ))
    (hsum_α : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + α))))
    (hbd_α : ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + α)) ≤
      α⁻¹ + (3 * A + 1) * L)
    (S : Finset (HeightOneSpectrum (𝓞 K) × ℕ))
    (hS : ∀ pe ∈ S, (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (pe.2 + 1) ≤ Y₀) :
    ∑ pe ∈ S, dirTermNorm coeff α k pe ≤ (Nmax : ℝ) * (1 / 10 : ℝ) ^ k := by
  have h10_nn : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ k := pow_nonneg (by norm_num) k
  have hpt (pe : HeightOneSpectrum (𝓞 K) × ℕ) (hpe : pe ∈ S) :
      dirTermNorm coeff α k pe ≤ (4 * α * (1 / 10 : ℝ) ^ k) *
        (Real.log (Ideal.absNorm pe.1.asIdeal) /
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + α))) := by
    have hN2 := TauCeti.two_le_absNorm_asIdeal_real pe.1
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) := Real.log_nonneg (by linarith)
    set u : ℝ := 2 * α * (((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal))
    have hu_nn : 0 ≤ u := mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hlog_nn)
    have hu_le : u ≤ (k : ℝ) / 100 := by
      have hlog_le : ((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal) ≤
          Real.log Y₀ := by
        rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith) _) (hS pe hpe)
      exact (mul_le_mul_of_nonneg_left hlog_le (by linarith)).trans hY_log
    have hfac_le : u ^ k / (k.factorial : ℝ) ≤ (1 / 10 : ℝ) ^ k := by
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc u ^ k / (k.factorial : ℝ)
          ≤ ((k : ℝ) / 100) ^ k / (k.factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hu_nn hu_le k) (Nat.cast_nonneg _)
        _ = (1 / 100 : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
            rw [div_pow, show (1 / 100 : ℝ) ^ k = 1 / (100 : ℝ) ^ k by
              rw [one_div, inv_pow, one_div]]; ring
        _ ≤ (1 / 100 : ℝ) ^ k * Real.exp (k : ℝ) := mul_le_mul_of_nonneg_left
            (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg k) k) (pow_nonneg (by norm_num) k)
        _ = (Real.exp 1 / 100) ^ k := by
            rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by
              rw [← Real.exp_natCast_mul, mul_one], ← mul_pow]; congr 1; ring
        _ ≤ (1 / 10 : ℝ) ^ k :=
            pow_le_pow_left₀ (div_nonneg (Real.exp_pos 1).le (by norm_num)) (by linarith) k
    rw [show dirTermNorm coeff α k pe = (‖coeff pe‖ * (2 * α) * (u ^ k / (k.factorial : ℝ))) *
        (Real.log (Ideal.absNorm pe.1.asIdeal) /
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + α))) by
      unfold dirTermNorm; dsimp only [u]; rw [pow_succ', mul_pow]; ring]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hlog_nn (Real.rpow_nonneg (by linarith) _))
    calc _ ≤ 2 * (2 * α) * (1 / 10 : ℝ) ^ k := mul_le_mul
          (mul_le_mul_of_nonneg_right (hcoeff2 pe) (by linarith)) hfac_le
          (div_nonneg (pow_nonneg hu_nn k) (Nat.cast_nonneg _)) (by linarith)
      _ = 4 * α * (1 / 10 : ℝ) ^ k := by ring
  have hle_tsum : ∑ pe ∈ S, Real.log (Ideal.absNorm pe.1.asIdeal) /
      (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + α)) ≤
      α⁻¹ + (3 * A + 1) * L :=
    (hsum_α.sum_le_tsum S fun pe _ ↦ div_nonneg (Real.log_nonneg
      (by linarith [TauCeti.two_le_absNorm_asIdeal_real pe.1])) (by positivity)).trans hbd_α
  calc ∑ pe ∈ S, dirTermNorm coeff α k pe
      ≤ (4 * α * (1 / 10 : ℝ) ^ k) * ∑ pe ∈ S, Real.log (Ideal.absNorm pe.1.asIdeal) /
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + α)) :=
        (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum ..).symm
    _ ≤ (4 * α * (1 / 10 : ℝ) ^ k) * (α⁻¹ + (3 * A + 1) * L) :=
        mul_le_mul_of_nonneg_left hle_tsum (mul_nonneg (by linarith) h10_nn)
    _ = (4 + 4 * (3 * A + 1) * (α * L)) * (1 / 10 : ℝ) ^ k := by field_simp [hα0.ne']
    _ ≤ (Nmax : ℝ) * (1 / 10 : ℝ) ^ k := mul_le_mul_of_nonneg_right hNmax_zeta h10_nn

private lemma dirichlet_finset_large_primes_le {K : Type} [Field K] [NumberField K]
    {coeff : HeightOneSpectrum (𝓞 K) × ℕ → ℂ} {rfn : HeightOneSpectrum (𝓞 K) → ℝ}
    (hcoeff_r : ∀ 𝔭, ‖coeff (𝔭, 0)‖ ≤ rfn 𝔭) (hr_le2 : ∀ 𝔭, rfn 𝔭 ≤ 2)
    {β₁ α L Y₀ : ℝ} {Nmax k : ℕ} (h1β_pos : 0 < 1 - β₁) (hα0 : 0 < α) (hα80 : α ≤ 1 / 80)
    (hαL_lo : 1 / 160 ≤ α * L) (hY2 : 2 ≤ Y₀) (hk_hi : k + 1 ≤ 11 * Nmax)
    (hdyad : ∀ U : ℝ, Y₀ ≤ U → ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
        rfn 𝔭 else 0) ≤ 160 * (1 - β₁) * U)
    (hsum_54 : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (5 / 4 : ℝ))))
    (S : Finset (HeightOneSpectrum (𝓞 K) × ℕ))
    (hS : ∀ pe ∈ S, Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (pe.2 + 1) ∧ pe.2 = 0) :
    ∑ pe ∈ S, dirTermNorm coeff α k pe ≤ 409600 * Real.exp (33 * (Nmax : ℝ)) * ((1 - β₁) * L) := by
  let J : ℕ := S.sup (fun pe ↦ Ideal.absNorm pe.1.asIdeal)
  have hJ (pe : HeightOneSpectrum (𝓞 K) × ℕ) (hpe : pe ∈ S) :
      (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ 2 * ((2 : ℝ) ^ J * Y₀) := by
    have h1 : (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun x : HeightOneSpectrum (𝓞 K) × ℕ ↦
        Ideal.absNorm x.1.asIdeal) hpe
    have h2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self.le
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := J)]
  have hcover (pe : HeightOneSpectrum (𝓞 K) × ℕ) (hpe : pe ∈ S) :
      dirTermNorm coeff α k pe ≤ ∑ j ∈ Finset.range (J + 1),
        if (2 : ℝ) ^ j * Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) ∧
            (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ 2 * ((2 : ℝ) ^ j * Y₀) then
          dirTermNorm coeff α k pe else 0 := by
    have hgt0 : Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) := by
      simpa [(hS pe hpe).2] using (hS pe hpe).1
    have hex : ∃ j : ℕ, (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ 2 * ((2 : ℝ) ^ j * Y₀) := ⟨J, hJ pe hpe⟩
    let j₀ : ℕ := Nat.find hex
    have hj₀_lo : (2 : ℝ) ^ j₀ * Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) := by
      cases hj : j₀ with
      | zero => simpa using hgt0
      | succ m =>
        have hnot := Nat.find_min hex (show m < j₀ by omega); push Not at hnot
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hnot
    refine le_trans ?_ (Finset.single_le_sum
      (fun _ _ ↦ by split_ifs <;> [exact dirTermNorm_nonneg coeff hα0 k pe; exact le_rfl])
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex (hJ pe hpe)))))
    rw [ite_eq_left ⟨hj₀_lo, Nat.find_spec hex⟩]
  have hr_nn (𝔭 : HeightOneSpectrum (𝓞 K)) : 0 ≤ rfn 𝔭 := (norm_nonneg _).trans (hcoeff_r 𝔭)
  have hsum_p : Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      Real.log (Ideal.absNorm 𝔭.asIdeal) /
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (5 / 4 : ℝ) := by
    have hinj : Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ (𝔭, (0 : ℕ))) :=
      fun _ _ hab ↦ congrArg Prod.fst hab
    exact (hsum_54.comp_injective hinj).congr fun 𝔭 ↦ by simp
  have hstep_j (j : ℕ) :
      ∑ pe ∈ S, (if (2 : ℝ) ^ j * Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) ∧
          (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ 2 * ((2 : ℝ) ^ j * Y₀) then
          dirTermNorm coeff α k pe else 0) ≤
        160 * (1 - β₁) * (2 * α) ^ (k + 1) *
          ((Real.log (2 * ((2 : ℝ) ^ j * Y₀))) ^ (k + 1) / (k.factorial : ℝ) *
            ((2 : ℝ) ^ j * Y₀) ^ (-α)) := by
    set U : ℝ := (2 : ℝ) ^ j * Y₀
    have hUge : Y₀ ≤ U := by
      dsimp only [U]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
    have hUpos : 0 < U := by linarith
    have hsum_r : Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
        if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
          rfn 𝔭 else 0 := by
      refine (hsum_p.mul_left (4 * (2 * U) ^ (5 / 4 : ℝ))).of_nonneg_of_le
        (fun 𝔭 ↦ by split_ifs <;> [exact hr_nn 𝔭; exact le_rfl]) fun 𝔭 ↦ ?_
      have hN2 := TauCeti.two_le_absNorm_asIdeal_real 𝔭
      split_ifs with hI
      · have hlog_ge : 1 / 2 ≤ Real.log (Ideal.absNorm 𝔭.asIdeal) :=
          half_lt_log_two_dh.le.trans (Real.log_le_log zero_lt_two hN2)
        have hpow_le : (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (5 / 4 : ℝ) ≤ (2 * U) ^ (5 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hI.2 (by norm_num)
        calc rfn 𝔭 ≤ 2 := hr_le2 𝔭
          _ = (4 * (2 * U) ^ (5 / 4 : ℝ)) * ((1 / 2) / (2 * U) ^ (5 / 4 : ℝ)) := by
              field_simp [(Real.rpow_pos_of_pos (by positivity) _).ne']; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (div_le_div₀ (by linarith) hlog_ge (by positivity) hpow_le) (by positivity)
      · exact mul_nonneg (by positivity)
          (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
    let S_j := S.filter fun pe ↦ U < (Ideal.absNorm pe.1.asIdeal : ℝ) ∧
      (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ 2 * U
    let W : ℝ := (2 * α) ^ (k + 1) *
      ((Real.log (2 * U)) ^ (k + 1) / (k.factorial : ℝ) * U ^ (-(1 + α)))
    have hW_nn : 0 ≤ W := mul_nonneg (by positivity) (mul_nonneg
      (div_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg hUpos.le _))
    have hpt_j (pe : HeightOneSpectrum (𝓞 K) × ℕ) (hpe : pe ∈ S_j) :
        dirTermNorm coeff α k pe ≤ W * rfn pe.1 := by
      obtain ⟨hpeS, hlo, hhi⟩ := Finset.mem_filter.mp hpe
      have he0 : pe.2 = 0 := (hS pe hpeS).2
      have hN2 := TauCeti.two_le_absNorm_asIdeal_real pe.1
      have hcr : ‖coeff pe‖ ≤ rfn pe.1 := by rcases pe with ⟨𝔭, e⟩; subst he0; exact hcoeff_r 𝔭
      unfold dirTermNorm; simp only [he0, Nat.zero_add, Nat.cast_one, one_mul]
      rw [show ‖coeff pe‖ * (2 * α) ^ (k + 1) *
            (Real.log (Ideal.absNorm pe.1.asIdeal) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + α)) *
            ((Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k / (k.factorial : ℝ)) =
          (2 * α) ^ (k + 1) * ((Real.log (Ideal.absNorm pe.1.asIdeal)) ^ (k + 1) /
            (k.factorial : ℝ) * ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + α))⁻¹) * ‖coeff pe‖ by
        rw [pow_succ', div_eq_mul_inv]; ring]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hhi) _)
        (Nat.cast_nonneg _)) ?_ (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _))
        (div_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) _) (Nat.cast_nonneg _)))
        (by positivity)) hcr (norm_nonneg _) hW_nn
      rw [Real.rpow_neg hUpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hUpos _)
        (Real.rpow_le_rpow hUpos.le hlo.le (by linarith))
    have hinj : Set.InjOn Prod.fst (S_j : Set (HeightOneSpectrum (𝓞 K) × ℕ)) := fun a ha b hb h ↦
      Prod.ext h (by
        rw [(hS a (Finset.mem_filter.mp ha).1).2, (hS b (Finset.mem_filter.mp hb).1).2])
    have hsum_Sj : ∑ pe ∈ S_j, rfn pe.1 ≤ 160 * (1 - β₁) * U := by
      rw [← Finset.sum_image hinj]
      calc ∑ 𝔭 ∈ S_j.image Prod.fst, rfn 𝔭
          = ∑ 𝔭 ∈ S_j.image Prod.fst, (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧
              (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then rfn 𝔭 else 0) :=
            Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ by
              obtain ⟨pe, hpe, rfl⟩ := Finset.mem_image.mp h𝔭
              obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hpe; simp [hlo, hhi]
        _ ≤ _ := hsum_r.sum_le_tsum _ fun 𝔭 _ ↦ by split_ifs <;> [exact hr_nn 𝔭; exact le_rfl]
        _ ≤ 160 * (1 - β₁) * U := hdyad U hUge
    rw [← Finset.sum_filter]
    have hUpow : U ^ (-(1 + α)) * U = U ^ (-α) := by
      calc U ^ (-(1 + α)) * U = U ^ (-(1 + α)) * U ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = U ^ (-α) := by rw [← Real.rpow_add hUpos]; congr 1; ring
    calc ∑ pe ∈ S_j, dirTermNorm coeff α k pe ≤ W * (160 * (1 - β₁) * U) :=
          ((Finset.sum_le_sum hpt_j).trans_eq (Finset.mul_sum ..).symm).trans
            (mul_le_mul_of_nonneg_left hsum_Sj hW_nn)
      _ = 160 * (1 - β₁) * (2 * α) ^ (k + 1) *
            ((Real.log (2 * U)) ^ (k + 1) / (k.factorial : ℝ) * (U ^ (-(1 + α)) * U)) := by
          dsimp only [W]; ring
      _ = _ := by rw [hUpow]
  calc ∑ pe ∈ S, dirTermNorm coeff α k pe
      ≤ ∑ j ∈ Finset.range (J + 1), ∑ pe ∈ S,
          (if (2 : ℝ) ^ j * Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) ∧
            (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ 2 * ((2 : ℝ) ^ j * Y₀) then
            dirTermNorm coeff α k pe else 0) :=
        (Finset.sum_le_sum hcover).trans_eq Finset.sum_comm
    _ ≤ 160 * (1 - β₁) * (2 * α) ^ (k + 1) * ∑ j ∈ Finset.range (J + 1),
          (Real.log (2 * ((2 : ℝ) ^ j * Y₀))) ^ (k + 1) / (k.factorial : ℝ) *
            ((2 : ℝ) ^ j * Y₀) ^ (-α) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hstep_j j
    _ ≤ 160 * (1 - β₁) * (2 * α) ^ (k + 1) *
          (16 * (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / α ^ (k + 2)) :=
        mul_le_mul_of_nonneg_left (dyadic_log_pow_rpow_sum_le hα0 hα80 hY2 k J) (by positivity)
    _ = 2560 * ((4 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ)) * ((1 - β₁) / α) := by
        rw [mul_pow, show α ^ (k + 2) = α ^ (k + 1) * α by rw [pow_succ],
          show (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) by
            rw [← mul_pow]; norm_num]
        field_simp [hα0.ne']; ring
    _ ≤ 2560 * Real.exp (33 * (Nmax : ℝ)) * (160 * ((1 - β₁) * L)) := by
        have hinvα : (1 - β₁) / α ≤ 160 * ((1 - β₁) * L) := by rw [div_le_iff₀ hα0]; nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left (four_pow_k_add_one_mul_le_exp hk_hi)
          (by norm_num)) hinvα (by positivity) (by positivity)
    _ = 409600 * Real.exp (33 * (Nmax : ℝ)) * ((1 - β₁) * L) := by ring

private lemma dirichlet_finset_large_high_powers_le {K : Type} [Field K] [NumberField K]
    {coeff : HeightOneSpectrum (𝓞 K) × ℕ → ℂ} (hcoeff2 : ∀ pe, ‖coeff pe‖ ≤ 2)
    {β₁ α L Y₀ A : ℝ} {k : ℕ} (h1β_pos : 0 < 1 - β₁) (h1β_lt1 : 1 - β₁ < 1)
    (hα0 : 0 < α) (hα80 : α ≤ 1 / 80) (hL_half : 1 / 2 < L)
    (hY2 : 2 ≤ Y₀) (hYm8 : Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁)
    (hsum_54 : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (5 / 4 : ℝ))))
    (hbd_54 : ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (5 / 4 : ℝ)) ≤
      4 + (3 * A + 1) * L)
    (S : Finset (HeightOneSpectrum (𝓞 K) × ℕ))
    (hS : ∀ pe ∈ S, Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (pe.2 + 1) ∧ 1 ≤ pe.2) :
    ∑ pe ∈ S, dirTermNorm coeff α k pe ≤ 4 * (9 + 3 * A) * ((1 - β₁) * L) := by
  have hptH (pe : HeightOneSpectrum (𝓞 K) × ℕ) (hpe : pe ∈ S) :
      dirTermNorm coeff α k pe ≤ (1 - β₁) * (Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (5 / 8 : ℝ))) := by
    have hN2 := TauCeti.two_le_absNorm_asIdeal_real pe.1
    set p : ℝ := (Ideal.absNorm pe.1.asIdeal : ℝ)
    set m : ℝ := ((pe.2 + 1 : ℕ) : ℝ)
    have hp_pos : 0 < p := by linarith
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hY14 : p ^ (-m / 4) ≤ 1 - β₁ := by
      have hpm_gt : Y₀ < p ^ m := by dsimp only [p, m]; rw [Real.rpow_natCast]; exact (hS pe hpe).1
      have h1 : (p ^ m) ^ (-(1 / 4 : ℝ)) ≤ Y₀ ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) hpm_gt.le (by norm_num))
      have h2 : Y₀ ^ (-(1 / 4 : ℝ)) = (Y₀ ^ (-(1 / 8 : ℝ))) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; norm_num
      have h3 := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hYm8 2
      have hsq1 : (1 - β₁) ^ (2 : ℕ) ≤ 1 - β₁ := by rw [sq]; nlinarith
      have heq : (p ^ m) ^ (-(1 / 4 : ℝ)) = p ^ (-m / 4) := by
        rw [← Real.rpow_mul hp_pos.le]; congr 1; ring
      linarith [heq ▸ h1, h2 ▸ h3, hsq1]
    have hexp_bd : ((1 / 8 : ℝ) * m * Real.log p) ^ k / (k.factorial : ℝ) ≤ p ^ (m / 8) :=
      (Real.pow_div_factorial_le_exp _ (by positivity) k).trans_eq
        (by rw [Real.rpow_def_of_pos hp_pos]; congr 1; ring)
    have hpref : ‖coeff pe‖ * (2 * α) * (16 * α) ^ k ≤ 1 :=
      (mul_le_mul (mul_le_mul_of_nonneg_right (hcoeff2 pe) (by positivity))
        (pow_le_one₀ (by positivity) (by linarith)) (by positivity) (by positivity)).trans
        (by linarith)
    have hp_comb : p ^ (m / 8) / p ^ (m * (1 + α)) ≤ (1 - β₁) / p ^ (m * (5 / 8 : ℝ)) := by
      rw [show p ^ (m / 8) / p ^ (m * (1 + α)) = p ^ (-m / 4) * p ^ (-(m * (5 / 8 + α))) by
          rw [← Real.rpow_sub hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring,
        show (1 - β₁) / p ^ (m * (5 / 8 : ℝ)) = (1 - β₁) * p ^ (-(m * (5 / 8 : ℝ))) by
          rw [div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]]
      have hm_nn : 0 ≤ m := Nat.cast_nonneg _
      exact mul_le_mul hY14 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
        (Real.rpow_nonneg hp_pos.le _) h1β_pos.le
    rw [show dirTermNorm coeff α k pe = (‖coeff pe‖ * (2 * α) * (16 * α) ^ k) * Real.log p *
        (((1 / 8 : ℝ) * m * Real.log p) ^ k / (k.factorial : ℝ)) / p ^ (m * (1 + α)) by
      unfold dirTermNorm; dsimp only [p, m]
      rw [pow_succ', show (2 * α) ^ k = (16 * α) ^ k * (1 / 8 : ℝ) ^ k by
        rw [← mul_pow]; congr 1; ring, mul_pow, mul_pow, mul_pow]; ring]
    calc _ ≤ 1 * Real.log p * p ^ (m / 8) / p ^ (m * (1 + α)) := by gcongr
      _ = Real.log p * (p ^ (m / 8) / p ^ (m * (1 + α))) := by ring
      _ ≤ Real.log p * ((1 - β₁) / p ^ (m * (5 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left hp_comb hlog_nn
      _ = (1 - β₁) * (Real.log p / p ^ (m * (5 / 8 : ℝ))) := by ring
  let Sp := S.image Prod.fst
  let E := S.sup Prod.snd
  have hsubS : S ⊆ Sp ×ˢ Finset.range (E + 1) := fun pe hpe ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpe,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hpe))⟩
  have hgeom (𝔭 : HeightOneSpectrum (𝓞 K)) :
      ∑ e ∈ Finset.range (E + 1), (if 1 ≤ e then
        ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((e + 1 : ℕ) : ℝ) * (5 / 8 : ℝ)))⁻¹ else 0) ≤
      4 * ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
    set p : ℝ := (Ideal.absNorm 𝔭.asIdeal : ℝ)
    have hp2 : 2 ≤ p := TauCeti.two_le_absNorm_asIdeal_real 𝔭
    have hp_pos : 0 < p := by linarith
    set q : ℝ := p ^ (-(5 / 8 : ℝ))
    have hq_le : q ≤ 3 / 4 := by
      have h43 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (5 / 8 : ℝ) := by
        have hpow8 : (4 / 3 : ℝ) ^ (8 : ℕ) ≤ ((2 : ℝ) ^ (5 / 8 : ℝ)) ^ (8 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (5 / 8 : ℝ)) 8, ← Real.rpow_mul zero_le_two]; norm_num
        by_contra hlt; push Not at hlt
        linarith [pow_lt_pow_left₀ hlt (Real.rpow_nonneg zero_le_two _) (by norm_num : 8 ≠ 0)]
      rw [show q = (p ^ (5 / 8 : ℝ))⁻¹ from Real.rpow_neg hp_pos.le _]
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3)
        (h43.trans (Real.rpow_le_rpow zero_le_two hp2 (by norm_num)))
    have hdrop0 : ∑ e ∈ Finset.range (E + 1), (if 1 ≤ e then
          (p ^ (((e + 1 : ℕ) : ℝ) * (5 / 8 : ℝ)))⁻¹ else 0) =
        ∑ j ∈ Finset.range E, (p ^ (((j + 1 + 1 : ℕ) : ℝ) * (5 / 8 : ℝ)))⁻¹ := by
      rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left (Nat.succ_pos j)
    rw [hdrop0]
    have hterm_q (j : ℕ) : (p ^ (((j + 1 + 1 : ℕ) : ℝ) * (5 / 8 : ℝ)))⁻¹ =
        p ^ (-(5 / 4 : ℝ)) * q ^ j := by
      rw [← Real.rpow_neg hp_pos.le, show q ^ j = p ^ (-(j : ℝ) * (5 / 8 : ℝ)) by
          dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; ring,
        ← Real.rpow_add hp_pos]; congr 1; push_cast; ring
    simp_rw [hterm_q, ← Finset.mul_sum]
    have hsum_q : ∑ j ∈ Finset.range E, q ^ j ≤ 4 := by
      rw [geom_sum_eq (by linarith : q ≠ 1)]
      have h1q : 0 < 1 - q := by linarith
      have hq1 : q - 1 ≠ 0 := by linarith
      rw [show (q ^ E - 1) / (q - 1) = (1 - q ^ E) / (1 - q) by field_simp [h1q.ne', hq1]; ring,
        div_le_iff₀ h1q]
      linarith [pow_nonneg (Real.rpow_nonneg hp_pos.le (-(5 / 8 : ℝ))) E]
    rw [← Real.rpow_neg hp_pos.le]
    exact (mul_le_mul_of_nonneg_left hsum_q (Real.rpow_nonneg hp_pos.le _)).trans_eq (mul_comm _ _)
  have hsum_Sp : ∑ 𝔭 ∈ Sp, Real.log (Ideal.absNorm 𝔭.asIdeal) /
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (5 / 4 : ℝ) ≤ (9 + 3 * A) * L := by
    let emb : HeightOneSpectrum (𝓞 K) ↪ HeightOneSpectrum (𝓞 K) × ℕ :=
      ⟨fun 𝔭 ↦ (𝔭, 0), fun _ _ hab ↦ congrArg Prod.fst hab⟩
    rw [show ∑ 𝔭 ∈ Sp, Real.log (Ideal.absNorm 𝔭.asIdeal) /
          (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (5 / 4 : ℝ) =
        ∑ pe ∈ Sp.map emb, Real.log (Ideal.absNorm pe.1.asIdeal) /
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (5 / 4 : ℝ)) by
      have hemb (𝔭 : HeightOneSpectrum (𝓞 K)) : emb 𝔭 = (𝔭, 0) := rfl
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun 𝔭 _ ↦ by simp [hemb]]
    have hle := hsum_54.sum_le_tsum (Sp.map emb) fun pe _ ↦
      div_nonneg (Real.log_nonneg (by linarith [TauCeti.two_le_absNorm_asIdeal_real pe.1]))
        (by positivity)
    linarith [hle.trans hbd_54, hL_half]
  calc ∑ pe ∈ S, dirTermNorm coeff α k pe
      ≤ ∑ pe ∈ S, (if 1 ≤ pe.2 then (1 - β₁) * (Real.log (Ideal.absNorm pe.1.asIdeal) /
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (5 / 8 : ℝ))) else 0) :=
        Finset.sum_le_sum fun pe hpe ↦ by rw [ite_eq_left (hS pe hpe).2]; exact hptH pe hpe
    _ ≤ ∑ pe ∈ Sp ×ˢ Finset.range (E + 1), (if 1 ≤ pe.2 then (1 - β₁) *
          (Real.log (Ideal.absNorm pe.1.asIdeal) /
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (5 / 8 : ℝ))) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubS fun pe _ _ ↦ by
          split_ifs
          · exact mul_nonneg h1β_pos.le (div_nonneg (Real.log_nonneg
              (by linarith [TauCeti.two_le_absNorm_asIdeal_real pe.1])) (by positivity))
          · exact le_rfl
    _ = (1 - β₁) * ∑ 𝔭 ∈ Sp, Real.log (Ideal.absNorm 𝔭.asIdeal) *
          ∑ e ∈ Finset.range (E + 1), (if 1 ≤ e then
            ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((e + 1 : ℕ) : ℝ) * (5 / 8 : ℝ)))⁻¹ else 0) := by
        rw [Finset.sum_product, Finset.mul_sum]; refine Finset.sum_congr rfl fun 𝔭 _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> [ring; simp]
    _ ≤ (1 - β₁) * ∑ 𝔭 ∈ Sp, Real.log (Ideal.absNorm 𝔭.asIdeal) *
          (4 * ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun 𝔭 _ ↦ mul_le_mul_of_nonneg_left
          (hgeom 𝔭) (Real.log_nonneg (by linarith [TauCeti.two_le_absNorm_asIdeal_real 𝔭])))
          h1β_pos.le
    _ = 4 * (1 - β₁) * ∑ 𝔭 ∈ Sp, Real.log (Ideal.absNorm 𝔭.asIdeal) /
          (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (5 / 4 : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun 𝔭 _ ↦ by rw [div_eq_mul_inv]; ring
    _ ≤ 4 * (9 + 3 * A) * ((1 - β₁) * L) := by
        have hm := mul_le_mul_of_nonneg_left hsum_Sp (by positivity : (0 : ℝ) ≤ 4 * (1 - β₁))
        linarith

/-- Full Dirichlet-side upper bound on `(2 α)^(k + 1) ‖J_k(χ) + J_k(χ χ₁)‖` (or `‖J_k(χ)‖` when
`χ₁ = 1`), splitting prime powers into norms `≤ Y₀`, primes `> Y₀` via the Deuring sieve, and
higher prime powers `> Y₀`. -/
theorem dirichlet_kth_deriv_bound {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} {χ₁ : RayClassCharacter 𝔪} (hsq : χ₁ ^ 2 = 1)
    (χ : RayClassCharacter 𝔪) {β₁ α L Y₀ A : ℝ} {Nmax k : ℕ}
    (h1β_pos : 0 < 1 - β₁) (h1β_lt1 : 1 - β₁ < 1)
    (hα0 : 0 < α) (hα80 : α ≤ 1 / 80) (hL_half : 1 / 2 < L) (hαL_lo : 1 / 160 ≤ α * L)
    (hY2 : 2 ≤ Y₀) (hYm8 : Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁)
    (hdyad : ∀ U : ℝ, Y₀ ≤ U → ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
        (if χ₁ = 1 then (1 : ℝ) else 1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re)
      else 0) ≤ 160 * (1 - β₁) * U)
    (hY_log : 2 * α * Real.log Y₀ ≤ (k : ℝ) / 100)
    (hNmax_zeta : 4 + 4 * (3 * A + 1) * (α * L) ≤ (Nmax : ℝ))
    (hk_hi : k + 1 ≤ 11 * Nmax)
    (hsum_α : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + α))))
    (hbd_α : ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + α)) ≤
      α⁻¹ + (3 * A + 1) * L)
    (hsum_54 : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (5 / 4 : ℝ))))
    (hbd_54 : ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      Real.log (Ideal.absNorm pe.1.asIdeal) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (5 / 4 : ℝ)) ≤
      4 + (3 * A + 1) * L) (γ : ℝ) :
    let s₀ : ℂ := (1 + α : ℂ) + (γ : ℂ) * Complex.I
    let Jk : RayClassCharacter 𝔪 → ℂ := fun ψ ↦ (-1 : ℂ) ^ k * iteratedDeriv k (fun z ↦
      -logDeriv (LSeries (TauCeti.normCoeff K ψ.toUnitaryIdealWeight.toIdealArithmeticFunction)) z)
      s₀ / (k.factorial : ℂ)
    (2 * α) ^ (k + 1) * ‖if χ₁ = 1 then Jk χ else Jk χ + Jk (χ * χ₁)‖ ≤
      (Nmax : ℝ) * (1 / 10 : ℝ) ^ k +
      (409600 * Real.exp (33 * (Nmax : ℝ)) + 4 * (9 + 3 * A)) * ((1 - β₁) * L) := by
  intro s₀ Jk
  have hs₀_re : s₀.re = 1 + α := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; linarith
  have hsum1 := (iteratedDeriv_neg_logDeriv_LSeries_eq_tsum_dh χ.toUnitaryIdealWeight hs₀_gt1 k).1
  have heq1 := (iteratedDeriv_neg_logDeriv_LSeries_eq_tsum_dh χ.toUnitaryIdealWeight hs₀_gt1 k).2
  have hsum2 := (iteratedDeriv_neg_logDeriv_LSeries_eq_tsum_dh
    (χ * χ₁).toUnitaryIdealWeight hs₀_gt1 k).1
  have heq2 := (iteratedDeriv_neg_logDeriv_LSeries_eq_tsum_dh
    (χ * χ₁).toUnitaryIdealWeight hs₀_gt1 k).2
  let coeff : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun pe ↦
    if χ₁ = 1 then χ.toUnitaryIdealWeight.val pe.1.asIdeal ^ (pe.2 + 1)
    else χ.toUnitaryIdealWeight.val pe.1.asIdeal ^ (pe.2 + 1) +
      (χ * χ₁).toUnitaryIdealWeight.val pe.1.asIdeal ^ (pe.2 + 1)
  let term : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun pe ↦
    coeff pe / ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1) *
      (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
      (((pe.2 + 1 : ℕ) : ℂ) * (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ)) ^ k / (k.factorial : ℂ)
  have hG_eq : (if χ₁ = 1 then Jk χ else Jk χ + Jk (χ * χ₁)) = ∑' pe, term pe := by
    by_cases h1 : χ₁ = 1
    · simp only [Jk, ite_eq_left h1, heq1]
      exact tsum_congr fun pe ↦ by simp only [term, coeff, ite_eq_left h1, div_pow]
    · simp only [Jk, ite_eq_right h1, heq1, heq2, ← hsum1.of_norm.tsum_add hsum2.of_norm]
      exact tsum_congr fun pe ↦ by simp only [term, coeff, ite_eq_right h1, div_pow]; ring
  have hterm_norm (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      (2 * α) ^ (k + 1) * ‖term pe‖ = dirTermNorm coeff α k pe := by
    have hN2 := TauCeti.two_le_absNorm_asIdeal_real pe.1
    have hNpos : 0 < Ideal.absNorm pe.1.asIdeal :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp pe.1.ne_bot)
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) := Real.log_nonneg (by linarith)
    dsimp only [term]; unfold dirTermNorm
    rw [norm_div, norm_mul, norm_mul, norm_div, norm_pow,
      Complex.norm_natCast_cpow_of_pos hNpos, hs₀_re, Complex.norm_real,
      Real.norm_of_nonneg hlog_nn, norm_pow, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hlog_nn, Complex.norm_natCast,
      ← Real.rpow_natCast ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + α)),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (1 + α)]; ring
  have hterm_sum : Summable (fun pe ↦ ‖term pe‖) := by
    by_cases h1 : χ₁ = 1
    · exact hsum1.congr fun pe ↦ by simp only [term, coeff, ite_eq_left h1, div_pow]
    · refine (hsum1.add hsum2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun pe ↦ ?_
      rw [show term pe = ((χ.toUnitaryIdealWeight.val pe.1.asIdeal /
            (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1) *
            (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
            (((pe.2 + 1 : ℕ) : ℂ) * (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ)) ^ k /
            (k.factorial : ℂ)) +
          (((χ * χ₁).toUnitaryIdealWeight.val pe.1.asIdeal /
            (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1) *
            (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
            (((pe.2 + 1 : ℕ) : ℂ) * (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ)) ^ k /
            (k.factorial : ℂ)) by simp only [term, coeff, ite_eq_right h1, div_pow]; ring]
      exact norm_add_le _ _
  have hB_sum : Summable (dirTermNorm coeff α k) :=
    (hterm_sum.mul_left ((2 * α) ^ (k + 1))).congr hterm_norm
  have hcoeff2 (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ‖coeff pe‖ ≤ 2 := by
    by_cases h1 : χ₁ = 1
    · simp only [coeff, ite_eq_left h1, norm_pow]
      exact (pow_le_one₀ (norm_nonneg _) (χ.toUnitaryIdealWeight.norm_le_one _)).trans (by norm_num)
    · simp only [coeff, ite_eq_right h1]
      exact (norm_add_le _ _).trans (by
        rw [norm_pow, norm_pow]
        linarith [pow_le_one₀ (norm_nonneg _) (χ.toUnitaryIdealWeight.norm_le_one pe.1.asIdeal)
            (n := pe.2 + 1),
          pow_le_one₀ (norm_nonneg _) ((χ * χ₁).toUnitaryIdealWeight.norm_le_one pe.1.asIdeal)
            (n := pe.2 + 1)])
  have hcoeff_r (𝔭 : HeightOneSpectrum (𝓞 K)) : ‖coeff (𝔭, 0)‖ ≤
      if χ₁ = 1 then (1 : ℝ) else 1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re := by
    simpa only [coeff, Nat.zero_add, pow_one] using rayClassCharacter_prime_comb_norm_le hsq χ 𝔭
  have hr_le2 (𝔭 : HeightOneSpectrum (𝓞 K)) :
      (if χ₁ = 1 then (1 : ℝ) else 1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re) ≤ 2 := by
    split_ifs
    · norm_num
    · rw [← RayClassCharacter.val_toUnitaryIdealWeight]
      have hre := (le_abs_self _).trans
        (Complex.abs_re_le_norm (χ₁.toUnitaryIdealWeight.val 𝔭.asIdeal))
      linarith [hre, χ₁.toUnitaryIdealWeight.norm_le_one 𝔭.asIdeal]
  calc (2 * α) ^ (k + 1) * ‖if χ₁ = 1 then Jk χ else Jk χ + Jk (χ * χ₁)‖
      ≤ (2 * α) ^ (k + 1) * ∑' pe, ‖term pe‖ := by
        rw [hG_eq]
        exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_sum) (by positivity)
    _ = ∑' pe, dirTermNorm coeff α k pe := by rw [← tsum_mul_left]; exact tsum_congr hterm_norm
    _ ≤ (Nmax : ℝ) * (1 / 10 : ℝ) ^ k +
        (409600 * Real.exp (33 * (Nmax : ℝ)) + 4 * (9 + 3 * A)) * ((1 - β₁) * L) := by
      refine hB_sum.tsum_le_of_sum_le fun S ↦ ?_
      let S_sm := S.filter fun pe ↦ (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (pe.2 + 1) ≤ Y₀
      let S_lp := S.filter fun pe ↦ Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (pe.2 + 1) ∧ pe.2 = 0
      let S_lh := S.filter fun pe ↦ Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (pe.2 + 1) ∧ 1 ≤ pe.2
      have hS_split : ∑ pe ∈ S, dirTermNorm coeff α k pe =
          (∑ pe ∈ S_sm, dirTermNorm coeff α k pe) + (∑ pe ∈ S_lp, dirTermNorm coeff α k pe) +
          (∑ pe ∈ S_lh, dirTermNorm coeff α k pe) := by
        simp only [S_sm, S_lp, S_lh, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun pe _ ↦ ?_
        by_cases hle : (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (pe.2 + 1) ≤ Y₀
        · have hnot : ¬ Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (pe.2 + 1) := not_lt.mpr hle
          rw [ite_eq_left hle, ite_eq_right (fun h ↦ hnot h.1), ite_eq_right (fun h ↦ hnot h.1)]
          ring
        · have hgt : Y₀ < (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (pe.2 + 1) := lt_of_not_ge hle
          rcases Nat.eq_zero_or_pos pe.2 with he0 | he1
          · rw [ite_eq_right hle, ite_eq_left ⟨hgt, he0⟩, ite_eq_right (by omega)]; ring
          · rw [ite_eq_right hle, ite_eq_right (by omega), ite_eq_left ⟨hgt, he1⟩]; ring
      have hsm := dirichlet_finset_small_le hcoeff2 hα0 hY_log hNmax_zeta hsum_α hbd_α S_sm
        fun pe hpe ↦ (Finset.mem_filter.mp hpe).2
      have hlp := dirichlet_finset_large_primes_le hcoeff_r hr_le2 h1β_pos hα0 hα80 hαL_lo hY2
        hk_hi hdyad hsum_54 S_lp fun pe hpe ↦ (Finset.mem_filter.mp hpe).2
      have hlh := dirichlet_finset_large_high_powers_le (k := k) hcoeff2 h1β_pos h1β_lt1 hα0 hα80
        hL_half hY2 hYm8 hsum_54 hbd_54 S_lh fun pe hpe ↦ (Finset.mem_filter.mp hpe).2
      linarith only [hS_split, hsm, hlp, hlh]

end TauCeti.LFunctions

end
