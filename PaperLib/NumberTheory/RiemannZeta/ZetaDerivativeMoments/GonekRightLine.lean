/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.GonekHarmonic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Right-Vertical-Line Dirichlet Series Integral Bound for Gonek–Landau

This module establishes the uniform right-vertical-line estimate along `Re s = 1 + 1 / log(3x)`
in Gonek's (1993) proof of the Gonek–Landau explicit formula under standard Lean axioms,
extracting the main term `-(T / (2 * π)) * Λ(x)` with error
`O(x * log(2 * x * T) * log log(3 * x) + log x * min T (x / d))`.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.exists_gonek_landau_right_line_bound`: right-vertical-line
  Dirichlet-series integral bound extracting `-(T / (2 * π)) * Λ(x)`.

## References

* S. M. Gonek, *An explicit formula of Landau and its applications to the theory of the
  zeta-function*, Contemporary Mathematics **143** (1993), 395–413, Theorem 1.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped ArithmeticFunction Topology

namespace PaperLib.ZetaDerivativeMoments

/-! ## Section 3: Right Vertical Line Dirichlet Series Integral Bound -/

private lemma abs_sub_div_le_abs_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hhi : y ≤ 2 * x) : |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases le_or_gt y x with hle | hgt
  · have h1 : 1 ≤ x / y := (one_le_div hy).mpr hle
    have hlog : 1 - y / x ≤ Real.log (x / y) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
      rwa [inv_div] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (x - y) / (2 * x) ≤ 1 - y / x := by
      rw [show 1 - y / x = (x - y) / x by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hx (by linarith)
    linarith
  · have h1 : 1 ≤ y / x := (one_le_div hx).mpr hgt.le
    have hlog : 1 - x / y ≤ Real.log (y / x) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
      rwa [inv_div] at h
    have hlog_neg : Real.log (x / y) = -Real.log (y / x) := by
      rw [← Real.log_inv, inv_div]
    rw [abs_of_neg (by linarith), neg_sub, hlog_neg, abs_neg,
      abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (y - x) / (2 * x) ≤ 1 - x / y := by
      rw [show 1 - x / y = (y - x) / y by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hy hhi
    linarith

private lemma norm_integral_rpow_it_le {r a b : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (hab : a ≤ b) :
    ‖∫ t in a..b, (r : ℂ) ^ ((t : ℂ) * I)‖ ≤ min (b - a) (2 / |Real.log r|) := by
  have hrew : ∀ t : ℝ, (r : ℂ) ^ ((t : ℂ) * I) =
      Complex.exp (((Real.log r * t : ℝ) : ℂ) * I) := fun t ↦ by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le]
    congr 1; push_cast; ring
  have hnorm1 : ∀ t : ℝ, ‖(r : ℂ) ^ ((t : ℂ) * I)‖ = 1 := fun t ↦ by
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  refine le_min ?_ ?_
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := a) (b := b)
      (f := fun t : ℝ ↦ (r : ℂ) ^ ((t : ℂ) * I)) (fun t _ ↦ (hnorm1 t).le)
    rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  · have hlog_ne : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr hr1
    set α : ℂ := (Real.log r : ℂ) * I
    have hα_ne : α ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hlog_ne) Complex.I_ne_zero
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ ↦ Complex.exp (α * (u : ℂ)) / α)
          ((r : ℂ) ^ ((t : ℂ) * I)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ α * (u : ℂ)) α t := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
      have h2 := (h1.cexp).div_const α
      have hval : Complex.exp (α * (t : ℂ)) * α / α = (r : ℂ) ^ ((t : ℂ) * I) := by
        rw [mul_div_cancel_right₀ _ hα_ne, hrew]; congr 1; dsimp only [α]; push_cast; ring
      rwa [hval] at h2
    have hcont : Continuous (fun t : ℝ ↦ (r : ℂ) ^ ((t : ℂ) * I)) := by
      have : (fun t : ℝ ↦ (r : ℂ) ^ ((t : ℂ) * I)) =
          fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) := by
        ext t; rw [hrew]; congr 1; dsimp only [α]; push_cast; ring
      rw [this]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _),
      ← sub_div, norm_div]
    have hnum : ‖Complex.exp (α * (b : ℂ)) - Complex.exp (α * (a : ℂ))‖ ≤ 2 := by
      have hn : ∀ u : ℝ, ‖Complex.exp (α * (u : ℂ))‖ = 1 := fun u ↦ by
        rw [show α * (u : ℂ) = ((Real.log r * u : ℝ) : ℂ) * I by dsimp only [α]; push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      calc _ ≤ ‖Complex.exp (α * (b : ℂ))‖ + ‖Complex.exp (α * (a : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by rw [hn b, hn a]; norm_num
    have hden : ‖α‖ = |Real.log r| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [hden]
    exact div_le_div_of_nonneg_right hnum (abs_nonneg _)

/-- Uniform bound on `∑' n, Λ n / n ^ c` for `c = 1 + 1 / Real.log (3 * x)` (`x > 1`). -/
private lemma exists_tsum_vonMangoldt_div_rpow_le :
    ∃ C > 0, ∀ {x : ℝ}, 1 < x →
      let c : ℝ := 1 + 1 / Real.log (3 * x)
      Summable (fun n : ℕ ↦ Λ n / (n : ℝ) ^ c) ∧
      ∑' n : ℕ, Λ n / (n : ℝ) ^ c ≤ C * Real.log (3 * x) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  refine ⟨1 + |C₀| / Real.log 3 + 1, by positivity, fun {x} hx1 ↦ ?_⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3x_ge : Real.log 3 ≤ Real.log (3 * x) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog3x_gt1 : 1 < Real.log (3 * x) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  set c : ℝ := 1 + 1 / Real.log (3 * x)
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos one_pos (zero_lt_one.trans hlog3x_gt1)]
  have hη_le1 : 1 / Real.log (3 * x) ≤ 1 :=
    (div_le_one (zero_lt_one.trans hlog3x_gt1)).mpr hlog3x_gt1.le
  have hLsum : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (c : ℂ) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc_gt1)
    simpa only [LSeriesSummable, LSeries.term] using h
  have hsum_real : Summable (fun n : ℕ ↦ Λ n / (n : ℝ) ^ c) := by
    refine hLsum.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ofReal_re]
  refine ⟨hsum_real, ?_⟩
  have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) (c : ℂ) =
      ((∑' n : ℕ, Λ n / (n : ℝ) ^ c : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1 with n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, ArithmeticFunction.map_zero]
    · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div]
      congr 1
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hre : ∑' n : ℕ, Λ n / (n : ℝ) ^ c = (-logDeriv riemannZeta (c : ℂ)).re := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (c : ℂ)) (by simpa using hc_gt1)
    have h2 : LSeries (fun n ↦ (Λ n : ℂ)) (c : ℂ) = -logDeriv riemannZeta (c : ℂ) := by
      rw [logDeriv_apply, ← neg_div]; simpa only [LSeries] using h
    have h3 := congrArg Complex.re h2
    rwa [hL_eq, Complex.ofReal_re] at h3
  rw [hre]
  have hbd := hC₀ (1 / Real.log (3 * x)) (div_pos one_pos (zero_lt_one.trans hlog3x_gt1)) hη_le1
  have hcast : (c : ℂ) = 1 + ((1 / Real.log (3 * x) : ℝ) : ℂ) := by
    dsimp only [c]; push_cast; ring
  rw [hcast]
  have hnorm_inv : ‖((1 / Real.log (3 * x) : ℝ) : ℂ)⁻¹‖ = Real.log (3 * x) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (zero_lt_one.trans hlog3x_gt1)), one_div, inv_inv]
  have htri : ‖-logDeriv riemannZeta (1 + ((1 / Real.log (3 * x) : ℝ) : ℂ))‖ ≤
      Real.log (3 * x) + C₀ := by
    have h := norm_add_le (-logDeriv riemannZeta (1 + ((1 / Real.log (3 * x) : ℝ) : ℂ)) -
      ((1 / Real.log (3 * x) : ℝ) : ℂ)⁻¹) ((1 / Real.log (3 * x) : ℝ) : ℂ)⁻¹
    rw [sub_add_cancel, hnorm_inv] at h
    linarith
  have hre_le : (-logDeriv riemannZeta (1 + ((1 / Real.log (3 * x) : ℝ) : ℂ))).re ≤
      Real.log (3 * x) + |C₀| :=
    (Complex.re_le_norm _).trans (htri.trans (by linarith [le_abs_self C₀]))
  have h1_le : (1 : ℝ) ≤ Real.log (3 * x) / Real.log 3 := (one_le_div hlog3_pos).mpr hlog3x_ge
  have hC0_le : |C₀| ≤ (|C₀| / Real.log 3) * Real.log (3 * x) := by
    calc |C₀| = |C₀| * 1 := (mul_one _).symm
      _ ≤ |C₀| * (Real.log (3 * x) / Real.log 3) := by gcongr
      _ = (|C₀| / Real.log 3) * Real.log (3 * x) := by ring
  nlinarith [zero_lt_one.trans hlog3x_gt1]

private lemma off_diag_tsum_bound {C_L C_H x T d : ℝ} (hC_L : 0 < C_L) (hC_H : 0 < C_H)
    (hx1 : 1 < x) (hT : 10 ≤ T) (hd : 0 < d)
    (hsep : ∀ (p r : ℕ), p.Prime → 1 ≤ r → ((p ^ r : ℕ) : ℝ) ≠ x →
      d ≤ |x - ((p ^ r : ℕ) : ℝ)|)
    (hsum_real : Summable (fun n : ℕ ↦ Λ n / (n : ℝ) ^ (1 + 1 / Real.log (3 * x))))
    (htsum_bd : ∑' n : ℕ, Λ n / (n : ℝ) ^ (1 + 1 / Real.log (3 * x)) ≤ C_L * Real.log (3 * x))
    (hHarm : ∀ {y : ℝ}, 2 ≤ y →
      ∑ n ∈ (Finset.Icc (1 : ℕ) (2 * ⌊y⌋₊ + 1)).filter
          (fun n : ℕ ↦ y / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * y ∧ 1 < |y - (n : ℝ)|),
        Λ n / |y - (n : ℝ)| ≤ C_H * Real.log (2 * y) * Real.log (Real.log (3 * y))) :
    let c : ℝ := 1 + 1 / Real.log (3 * x)
    let g : ℕ → ℝ := fun n ↦
      if n = 0 ∨ (n : ℝ) = x then 0 else
        Λ n * (x / (n : ℝ)) ^ c * min T (2 / |Real.log (x / (n : ℝ))|)
    ∑' n : ℕ, g n ≤
      ((2 * Real.exp 1 * C_L / Real.log (4 / 3) + 2 * Real.exp 1 * C_L / Real.log 2 +
          16 * C_H + 16 * Real.log 3) / Real.log (Real.log 3) + 16 * C_H) *
        x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
      200 * Real.log x * min T (x / d) := by
  intro c g
  have hx_pos : 0 < x := by linarith
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hll3_pos : 0 < Real.log (Real.log 3) :=
    Real.log_pos (by
      have h : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h)
  have hlog3x_gt1 : 1 < Real.log (3 * x) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos one_pos (zero_lt_one.trans hlog3x_gt1)]
  have hc_lt2 : c < 2 := by
    have : 1 / Real.log (3 * x) < 1 := (div_lt_one (zero_lt_one.trans hlog3x_gt1)).mpr hlog3x_gt1
    dsimp only [c]; linarith
  have hxc_le : x ^ c ≤ Real.exp 1 * x := by
    have hlog3x_pos : 0 < Real.log (3 * x) := zero_lt_one.trans hlog3x_gt1
    have hlogx_le : Real.log x ≤ Real.log (3 * x) := Real.log_le_log hx_pos (by linarith)
    rw [show c = 1 + 1 / Real.log (3 * x) from rfl, Real.rpow_add hx_pos, Real.rpow_one,
      Real.rpow_def_of_pos hx_pos]
    have hexp : Real.exp (Real.log x * (1 / Real.log (3 * x))) ≤ Real.exp 1 := by
      refine Real.exp_le_exp.mpr ?_
      rw [mul_one_div, div_le_one hlog3x_pos]; exact hlogx_le
    nlinarith
  have hll3x_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * x)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))
  have hll3x_pos : 0 < Real.log (Real.log (3 * x)) := hll3_pos.trans_le hll3x_ge
  have h1_le_ll : (1 : ℝ) ≤ Real.log (Real.log (3 * x)) / Real.log (Real.log 3) :=
    (one_le_div hll3_pos).mpr hll3x_ge
  have hlog3x_le_2xT : Real.log (3 * x) ≤ Real.log (2 * x * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog2x_le_2xT : Real.log (2 * x) ≤ Real.log (2 * x * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog2xT_ge1 : (1 : ℝ) ≤ Real.log (2 * x * T) := hlog3x_gt1.le.trans hlog3x_le_2xT
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
    dsimp only [g]; split_ifs
    · exact le_rfl
    · refine mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (le_min (by linarith) (by positivity))
  have hg_summable : Summable g := by
    refine Summable.of_nonneg_of_le hg_nn (fun n ↦ ?_) (hsum_real.mul_left (x ^ c * T))
    dsimp only [g]; split_ifs with h
    · positivity
    · push Not at h
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.1)
      calc Λ n * (x / (n : ℝ)) ^ c * min T (2 / |Real.log (x / (n : ℝ))|)
          ≤ Λ n * (x / (n : ℝ)) ^ c * T :=
            mul_le_mul_of_nonneg_left (min_le_left _ _)
              (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        _ = x ^ c * T * (Λ n / (n : ℝ) ^ c) := by
            rw [Real.div_rpow hx_pos.le hn_pos.le]; ring
  by_cases hx32 : x ≤ 3 / 2
  · -- Every `n ≥ 2` has `n / x ≥ 4 / 3`, so `|log(x / n)| ≥ log(4 / 3)`.
    have hterm_le : ∀ n : ℕ, g n ≤ (2 * x ^ c / Real.log (4 / 3)) * (Λ n / (n : ℝ) ^ c) := by
      intro n
      dsimp only [g]
      split_ifs with h
      · positivity
      · push Not at h
        rcases le_or_gt n 1 with hn1 | hn2
        · have : n = 1 := by omega
          subst this; simp
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hrat : (4 / 3 : ℝ) ≤ (n : ℝ) / x := by
          rw [le_div_iff₀ hx_pos]
          have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          linarith
        have hlog_ge : Real.log (4 / 3 : ℝ) ≤ |Real.log (x / (n : ℝ))| := by
          have h1 := Real.log_le_log (by norm_num) hrat
          rw [← inv_div x (n : ℝ), Real.log_inv] at h1
          have : |Real.log (x / (n : ℝ))| = -Real.log (x / (n : ℝ)) :=
            abs_of_neg (by linarith)
          linarith
        have hmin : min T (2 / |Real.log (x / (n : ℝ))|) ≤ 2 / Real.log (4 / 3) :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num) hlog43_pos hlog_ge)
        calc Λ n * (x / (n : ℝ)) ^ c * min T (2 / |Real.log (x / (n : ℝ))|)
            ≤ Λ n * (x / (n : ℝ)) ^ c * (2 / Real.log (4 / 3)) :=
              mul_le_mul_of_nonneg_left hmin
                (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
          _ = (2 * x ^ c / Real.log (4 / 3)) * (Λ n / (n : ℝ) ^ c) := by
              rw [Real.div_rpow hx_pos.le hn_pos.le]; ring
    have h1 :
        ∑' n : ℕ, g n ≤ (2 * Real.exp 1 * C_L / Real.log (4 / 3)) * x * Real.log (3 * x) := by
      calc ∑' n : ℕ, g n
          ≤ ∑' n : ℕ, (2 * x ^ c / Real.log (4 / 3)) * (Λ n / (n : ℝ) ^ c) :=
            hg_summable.tsum_le_tsum hterm_le (hsum_real.mul_left _)
        _ = (2 * x ^ c / Real.log (4 / 3)) * ∑' n : ℕ, Λ n / (n : ℝ) ^ c := tsum_mul_left
        _ ≤ (2 * (Real.exp 1 * x) / Real.log (4 / 3)) * (C_L * Real.log (3 * x)) := by gcongr
        _ = (2 * Real.exp 1 * C_L / Real.log (4 / 3)) * x * Real.log (3 * x) := by ring
    have h2 : (2 * Real.exp 1 * C_L / Real.log (4 / 3)) * x * Real.log (3 * x) ≤
        (2 * Real.exp 1 * C_L / Real.log (4 / 3) / Real.log (Real.log 3)) *
          x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by
      calc _ = (2 * Real.exp 1 * C_L / Real.log (4 / 3)) * x * Real.log (3 * x) * 1 := by ring
        _ ≤ (2 * Real.exp 1 * C_L / Real.log (4 / 3)) * x * Real.log (2 * x * T) *
              (Real.log (Real.log (3 * x)) / Real.log (Real.log 3)) := by gcongr
        _ = _ := by ring
    have hmin_nn : 0 ≤ Real.log x * min T (x / d) :=
      mul_nonneg (Real.log_pos hx1).le (le_min (by linarith) (by positivity))
    have h3 : (2 * Real.exp 1 * C_L / Real.log (4 / 3) / Real.log (Real.log 3)) *
        x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) ≤
        ((2 * Real.exp 1 * C_L / Real.log (4 / 3) + 2 * Real.exp 1 * C_L / Real.log 2 +
            16 * C_H + 16 * Real.log 3) / Real.log (Real.log 3) + 16 * C_H) *
          x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by
      have : 2 * Real.exp 1 * C_L / Real.log (4 / 3) / Real.log (Real.log 3) ≤
          (2 * Real.exp 1 * C_L / Real.log (4 / 3) + 2 * Real.exp 1 * C_L / Real.log 2 +
            16 * C_H + 16 * Real.log 3) / Real.log (Real.log 3) + 16 * C_H := by
        have : 0 ≤ (2 * Real.exp 1 * C_L / Real.log 2 + 16 * C_H + 16 * Real.log 3) /
            Real.log (Real.log 3) + 16 * C_H := by positivity
        have heq : (2 * Real.exp 1 * C_L / Real.log (4 / 3) + 2 * Real.exp 1 * C_L / Real.log 2 +
            16 * C_H + 16 * Real.log 3) / Real.log (Real.log 3) =
            2 * Real.exp 1 * C_L / Real.log (4 / 3) / Real.log (Real.log 3) +
            (2 * Real.exp 1 * C_L / Real.log 2 + 16 * C_H + 16 * Real.log 3) /
            Real.log (Real.log 3) := by ring
        linarith
      gcongr
    linarith
  -- Case `3 / 2 < x`: split `n` into `S_near` (`x/2 < n < 2x`) and outside `S_near`.
  push Not at hx32
  have hlog2x_le_3logx : Real.log (2 * x) ≤ 3 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx_pos.ne']
    have h1 : Real.log (3 / 2 : ℝ) ≤ Real.log x := Real.log_le_log (by norm_num) hx32.le
    have h2 : Real.log 2 ≤ 2 * Real.log (3 / 2 : ℝ) := by
      rw [show (2 : ℝ) * Real.log (3 / 2 : ℝ) = ((2 : ℕ) : ℝ) * Real.log (3 / 2 : ℝ) by norm_num,
        ← Real.log_pow]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  set S_near : Finset ℕ := (Finset.Icc 1 (2 * ⌊x⌋₊ + 1)).filter
    (fun n ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x)
  have htsum_split :
      ∑' n : ℕ, g n = (∑ n ∈ S_near, g n) + ∑' n : ℕ, if n ∈ S_near then 0 else g n := by
    have h1 := hg_summable.sum_add_tsum_compl (s := S_near)
    -- Rewrite subtype sum over `S_nearᶜ` as `∑' n, if n ∈ S_near then 0 else g n`.
    have hsub_eq : (∑' n : ↥((S_near : Set ℕ)ᶜ), g n) =
        ∑' n : ℕ, if n ∈ S_near then 0 else g n := by
      rw [← tsum_subtype_eq_of_support_subset (f := fun n ↦ if n ∈ S_near then 0 else g n)
        (s := (S_near : Set ℕ)ᶜ)]
      · refine tsum_congr fun n ↦ ?_
        have hn : (n : ℕ) ∉ S_near := n.property
        simp [hn]
      · intro n hn; simp only [Function.mem_support, ne_eq] at hn
        by_contra hmem; simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at hmem
        simp [hmem] at hn
    rw [← hsub_eq, h1]
  rw [htsum_split]
  -- Part A (Far): `n ∉ S_near` has `|log(x / n)| ≥ log 2`.
  have hfar_bd :
      (∑' n : ℕ, if n ∈ S_near then 0 else g n) ≤
        (2 * Real.exp 1 * C_L / Real.log 2) * x * Real.log (3 * x) := by
    have hsum_out : Summable (fun n : ℕ ↦ if n ∈ S_near then 0 else g n) :=
      Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact le_rfl; exact hg_nn n])
        (fun n ↦ by split_ifs <;> [exact hg_nn n; exact le_rfl]) hg_summable
    have hout_le : ∀ n : ℕ, (if n ∈ S_near then 0 else g n) ≤
        (2 * x ^ c / Real.log 2) * (Λ n / (n : ℝ) ^ c) := by
      intro n
      split_ifs with hmem
      · positivity
      · dsimp only [g]
        split_ifs with h
        · positivity
        · push Not at h
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.1)
          have hnot_in : ¬ (x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x) := by
            intro ⟨hlo, hhi⟩
            apply hmem
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h.1, ?_⟩, hlo, hhi⟩
            have : (n : ℝ) < ((2 * ⌊x⌋₊ + 2 : ℕ) : ℝ) := by
              push_cast; linarith [Nat.lt_floor_add_one x]
            have : n < 2 * ⌊x⌋₊ + 2 := by exact_mod_cast this
            omega
          have hlog_ge : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
            rcases le_or_gt (n : ℝ) (x / 2) with hle | hgt
            · have h2 : (2 : ℝ) ≤ x / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
              have h1 := Real.log_le_log (by norm_num) h2
              rw [abs_of_nonneg (hlog2_pos.le.trans h1)]; exact h1
            · have hge : 2 * x ≤ (n : ℝ) := by
                by_contra hlt; push Not at hlt; exact hnot_in ⟨hgt, hlt⟩
              have h2 : (2 : ℝ) ≤ (n : ℝ) / x := (le_div_iff₀ hx_pos).mpr (by linarith)
              have h1 := Real.log_le_log (by norm_num) h2
              rw [← inv_div x (n : ℝ), Real.log_inv] at h1
              rw [abs_of_neg (by linarith)]; linarith
          have hmin : min T (2 / |Real.log (x / (n : ℝ))|) ≤ 2 / Real.log 2 :=
            (min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num) hlog2_pos hlog_ge)
          calc Λ n * (x / (n : ℝ)) ^ c * min T (2 / |Real.log (x / (n : ℝ))|)
              ≤ Λ n * (x / (n : ℝ)) ^ c * (2 / Real.log 2) :=
                mul_le_mul_of_nonneg_left hmin
                  (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
            _ = (2 * x ^ c / Real.log 2) * (Λ n / (n : ℝ) ^ c) := by
                rw [Real.div_rpow hx_pos.le hn_pos.le]; ring
    calc (∑' n : ℕ, if n ∈ S_near then 0 else g n)
        ≤ ∑' n : ℕ, (2 * x ^ c / Real.log 2) * (Λ n / (n : ℝ) ^ c) :=
          hsum_out.tsum_le_tsum hout_le (hsum_real.mul_left _)
      _ = (2 * x ^ c / Real.log 2) * ∑' n : ℕ, Λ n / (n : ℝ) ^ c := tsum_mul_left
      _ ≤ (2 * (Real.exp 1 * x) / Real.log 2) * (C_L * Real.log (3 * x)) := by gcongr
      _ = (2 * Real.exp 1 * C_L / Real.log 2) * x * Real.log (3 * x) := by ring
  -- Part B (Near): split `S_near` into `|x - n| ≤ 1` vs `|x - n| > 1`.
  rw [← Finset.sum_filter_add_sum_filter_not S_near (fun n ↦ |x - (n : ℝ)| ≤ 1)]
  -- Sub-part B1: `|x - n| ≤ 1` (at most 3 integers, using separation `d`).
  have hnear1 :
      ∑ n ∈ S_near.filter (fun n : ℕ ↦ |x - (n : ℝ)| ≤ 1), g n ≤
        200 * Real.log x * min T (x / d) := by
    have hsub : S_near.filter (fun n : ℕ ↦ |x - (n : ℝ)| ≤ 1) ⊆
        Finset.Icc (⌊x⌋₊ - 1) (⌊x⌋₊ + 1) := by
      intro n hn
      obtain ⟨_, hn1⟩ := Finset.mem_filter.mp hn
      have hfl := Nat.floor_le hx_pos.le
      have hlt := Nat.lt_floor_add_one x
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_cases h1 : 1 ≤ ⌊x⌋₊
        · have : ((⌊x⌋₊ - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            rw [Nat.cast_sub h1]; push_cast; linarith [(abs_le.mp hn1).2]
          exact_mod_cast this
        · omega
      · have : (n : ℝ) < ((⌊x⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [(abs_le.mp hn1).1]
        have : n < ⌊x⌋₊ + 2 := by exact_mod_cast this
        omega
    have hcard : (S_near.filter (fun n : ℕ ↦ |x - (n : ℝ)| ≤ 1)).card ≤ 3 := by
      calc _ ≤ (Finset.Icc (⌊x⌋₊ - 1) (⌊x⌋₊ + 1)).card := Finset.card_le_card hsub
        _ = ⌊x⌋₊ + 1 + 1 - (⌊x⌋₊ - 1) := Nat.card_Icc _ _
        _ ≤ 3 := by omega
    have hterm_b1 : ∀ n ∈ S_near.filter (fun n : ℕ ↦ |x - (n : ℝ)| ≤ 1),
        g n ≤ 48 * Real.log x * min T (x / d) := by
      intro n hn
      have hnS := (Finset.mem_filter.mp hn).1
      obtain ⟨hnIcc, hlo, hhi⟩ := Finset.mem_filter.mp hnS
      dsimp only [g]
      split_ifs with h
      · exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_pos hx1).le)
          (le_min (by linarith) (by positivity))
      · push Not at h
        by_cases hΛ0 : Λ n = 0
        · rw [hΛ0, zero_mul, zero_mul]
          exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_pos hx1).le)
            (le_min (by linarith) (by positivity))
        obtain ⟨p, r, hp, hr, rfl⟩ :=
          (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ0)
        have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos r
        have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
        have hd_le : d ≤ |x - ((p ^ r : ℕ) : ℝ)| := hsep p r hp hr h.2
        have hlog_ge : d / (2 * x) ≤ |Real.log (x / ((p ^ r : ℕ) : ℝ))| :=
          (div_le_div_of_nonneg_right hd_le (by positivity)).trans
            (abs_sub_div_le_abs_log_div hx_pos (by positivity) hhi.le)
        have hmin_le : min T (2 / |Real.log (x / ((p ^ r : ℕ) : ℝ))|) ≤ 4 * min T (x / d) := by
          have h1 : 2 / |Real.log (x / ((p ^ r : ℕ) : ℝ))| ≤ 4 * (x / d) := by
            calc 2 / |Real.log (x / ((p ^ r : ℕ) : ℝ))|
                ≤ 2 / (d / (2 * x)) :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
              _ = 4 * (x / d) := by field_simp [hd.ne', hx_pos.ne']; ring
          calc min T (2 / |Real.log (x / ((p ^ r : ℕ) : ℝ))|)
              ≤ min (4 * T) (4 * (x / d)) := min_le_min (by linarith) h1
            _ = 4 * min T (x / d) := (mul_min_of_nonneg _ _ (by norm_num)).symm
        have hpow_le : (x / ((p ^ r : ℕ) : ℝ)) ^ c ≤ 4 := by
          have hrat_le : x / ((p ^ r : ℕ) : ℝ) ≤ 2 :=
            (div_le_iff₀ (by positivity)).mpr (by linarith)
          calc (x / ((p ^ r : ℕ) : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
                Real.rpow_le_rpow (by positivity) hrat_le (by linarith)
            _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_lt2.le
            _ = 4 := by norm_num
        have hΛ_le : Λ (p ^ r) ≤ 3 * Real.log x :=
          (ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by positivity) hhi.le)).trans
            hlog2x_le_3logx
        calc Λ (p ^ r) * (x / ((p ^ r : ℕ) : ℝ)) ^ c *
              min T (2 / |Real.log (x / ((p ^ r : ℕ) : ℝ))|)
            ≤ (3 * Real.log x) * 4 * (4 * min T (x / d)) :=
              mul_le_mul (mul_le_mul hΛ_le hpow_le (by positivity) (by positivity)) hmin_le
                (le_min (by linarith) (by positivity)) (by positivity)
          _ = 48 * Real.log x * min T (x / d) := by ring
    calc ∑ n ∈ S_near.filter (fun n : ℕ ↦ |x - (n : ℝ)| ≤ 1), g n
        ≤ ∑ _n ∈ S_near.filter (fun n : ℕ ↦ |x - (n : ℝ)| ≤ 1), 48 * Real.log x * min T (x / d) :=
          Finset.sum_le_sum hterm_b1
      _ = ((S_near.filter (fun n : ℕ ↦ |x - (n : ℝ)| ≤ 1)).card : ℝ) *
            (48 * Real.log x * min T (x / d)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (48 * Real.log x * min T (x / d)) := by
          gcongr
          · exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_pos hx1).le)
              (le_min (by linarith) (by positivity))
          · exact_mod_cast hcard
      _ ≤ 200 * Real.log x * min T (x / d) := by
          have : 0 ≤ Real.log x * min T (x / d) :=
            mul_nonneg (Real.log_pos hx1).le (le_min (by linarith) (by positivity))
          linarith
  -- Sub-part B2: `|x - n| > 1` and `x/2 < n < 2x`.
  have hnear2 :
      ∑ n ∈ S_near.filter (fun n : ℕ ↦ ¬ |x - (n : ℝ)| ≤ 1), g n ≤
        (16 * C_H * Real.log (Real.log (3 * x)) + 16 * Real.log 3) * x *
          Real.log (2 * x * T) := by
    have hterm_b2 : ∀ n ∈ S_near.filter (fun n : ℕ ↦ ¬ |x - (n : ℝ)| ≤ 1),
        g n ≤ (16 * x) * (Λ n / |x - (n : ℝ)|) := by
      intro n hn
      obtain ⟨hnS, hgt1⟩ := Finset.mem_filter.mp hn
      push Not at hgt1
      obtain ⟨hnIcc, hlo, hhi⟩ := Finset.mem_filter.mp hnS
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hnIcc).1
      dsimp only [g]
      split_ifs
      · positivity
      · have hlog_ge : |x - (n : ℝ)| / (2 * x) ≤ |Real.log (x / (n : ℝ))| :=
          abs_sub_div_le_abs_log_div hx_pos hn_pos hhi.le
        have hmin : min T (2 / |Real.log (x / (n : ℝ))|) ≤ 4 * x / |x - (n : ℝ)| := by
          calc min T (2 / |Real.log (x / (n : ℝ))|)
              ≤ 2 / |Real.log (x / (n : ℝ))| := min_le_right _ _
            _ ≤ 2 / (|x - (n : ℝ)| / (2 * x)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
            _ = 4 * x / |x - (n : ℝ)| := by
                field_simp [(show |x - (n : ℝ)| ≠ 0 by linarith), hx_pos.ne']; ring
        have hpow_le : (x / (n : ℝ)) ^ c ≤ 4 := by
          have hrat_le : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
          calc (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
                Real.rpow_le_rpow (by positivity) hrat_le (by linarith)
            _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_lt2.le
            _ = 4 := by norm_num
        calc Λ n * (x / (n : ℝ)) ^ c * min T (2 / |Real.log (x / (n : ℝ))|)
            ≤ Λ n * 4 * (4 * x / |x - (n : ℝ)|) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_le ArithmeticFunction.vonMangoldt_nonneg)
                hmin (le_min (by linarith) (by positivity)) (by positivity)
          _ = (16 * x) * (Λ n / |x - (n : ℝ)|) := by ring
    have hset_eq : S_near.filter (fun n : ℕ ↦ ¬ |x - (n : ℝ)| ≤ 1) =
        (Finset.Icc 1 (2 * ⌊x⌋₊ + 1)).filter
          (fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ 1 < |x - (n : ℝ)|) := by
      ext n; dsimp only [S_near]; simp only [Finset.mem_filter, not_le]; tauto
    by_cases hx2 : 2 ≤ x
    · calc ∑ n ∈ S_near.filter (fun n : ℕ ↦ ¬ |x - (n : ℝ)| ≤ 1), g n
          ≤ ∑ n ∈ S_near.filter (fun n : ℕ ↦ ¬ |x - (n : ℝ)| ≤ 1),
              (16 * x) * (Λ n / |x - (n : ℝ)|) := Finset.sum_le_sum hterm_b2
        _ = (16 * x) * ∑ n ∈ (Finset.Icc 1 (2 * ⌊x⌋₊ + 1)).filter
              (fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ 1 < |x - (n : ℝ)|),
              Λ n / |x - (n : ℝ)| := by rw [← Finset.mul_sum, hset_eq]
        _ ≤ (16 * x) * (C_H * Real.log (2 * x) * Real.log (Real.log (3 * x))) := by
            gcongr; exact hHarm hx2
        _ ≤ (16 * x) * (C_H * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by gcongr
        _ ≤ (16 * C_H * Real.log (Real.log (3 * x)) + 16 * Real.log 3) * x *
              Real.log (2 * x * T) := by
            have : 0 ≤ 16 * Real.log 3 * x * Real.log (2 * x * T) := by
              have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity
            linarith
    · push Not at hx2
      -- When `3/2 < x < 2`, the only integer `n` in `(x/2, 2x)` with `|x - n| > 1` is `n = 3`.
      have hsub3 : S_near.filter (fun n : ℕ ↦ ¬ |x - (n : ℝ)| ≤ 1) ⊆ ({3} : Finset ℕ) := by
        intro n hn
        obtain ⟨hnS, hgt1⟩ := Finset.mem_filter.mp hn
        push Not at hgt1
        obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hnS
        have hn_gt : 0 < n := by
          have : (0 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
        have hn_lt : n < 4 := by
          have : (n : ℝ) < (4 : ℕ) := by push_cast; linarith
          exact_mod_cast this
        have hn_ne1 : n ≠ 1 := by
          rintro rfl; rw [Nat.cast_one, abs_of_pos (by linarith)] at hgt1; linarith
        have hn_ne2 : n ≠ 2 := by
          rintro rfl; rw [Nat.cast_ofNat, abs_of_neg (by linarith)] at hgt1; linarith
        exact Finset.mem_singleton.mpr (by omega)
      calc ∑ n ∈ S_near.filter (fun n : ℕ ↦ ¬ |x - (n : ℝ)| ≤ 1), g n
          ≤ ∑ n ∈ S_near.filter (fun n : ℕ ↦ ¬ |x - (n : ℝ)| ≤ 1),
              (16 * x) * (Λ n / |x - (n : ℝ)|) := Finset.sum_le_sum hterm_b2
        _ ≤ ∑ n ∈ S_near.filter (fun n : ℕ ↦ ¬ |x - (n : ℝ)| ≤ 1), (16 * x) * Real.log 3 := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn3 : n = 3 := Finset.mem_singleton.mp (hsub3 hn)
            have hgt1 : 1 < |x - (n : ℝ)| := not_le.mp (Finset.mem_filter.mp hn).2
            subst hn3
            have hΛ3 : Λ 3 ≤ Real.log 3 := by
              simpa using ArithmeticFunction.vonMangoldt_le_log (n := 3)
            exact mul_le_mul_of_nonneg_left
              ((div_le_self ArithmeticFunction.vonMangoldt_nonneg hgt1.le).trans hΛ3)
              (by positivity)
        _ ≤ ((({3} : Finset ℕ).card : ℝ)) * ((16 * x) * Real.log 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
            have hcard_le : ((S_near.filter (fun n : ℕ ↦ ¬ |x - (n : ℝ)| ≤ 1)).card : ℝ) ≤
                (({3} : Finset ℕ).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub3
            gcongr
        _ = 16 * Real.log 3 * x * 1 := by simp; ring
        _ ≤ 16 * Real.log 3 * x * Real.log (2 * x * T) := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 3); gcongr
        _ ≤ (16 * C_H * Real.log (Real.log (3 * x)) + 16 * Real.log 3) * x *
              Real.log (2 * x * T) := by
            have : 0 ≤ 16 * C_H * Real.log (Real.log (3 * x)) * x * Real.log (2 * x * T) := by
              positivity
            linarith
  -- Combine Far + Near1 + Near2.
  have hcomb :
      (2 * Real.exp 1 * C_L / Real.log 2) * x * Real.log (3 * x) +
        (16 * C_H * Real.log (Real.log (3 * x)) + 16 * Real.log 3) * x * Real.log (2 * x * T) ≤
      ((2 * Real.exp 1 * C_L / Real.log (4 / 3) + 2 * Real.exp 1 * C_L / Real.log 2 +
          16 * C_H + 16 * Real.log 3) / Real.log (Real.log 3) + 16 * C_H) *
        x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by
    have h1 : (2 * Real.exp 1 * C_L / Real.log 2 + 16 * Real.log 3) * x * Real.log (2 * x * T) ≤
        ((2 * Real.exp 1 * C_L / Real.log 2 + 16 * Real.log 3) / Real.log (Real.log 3)) *
          x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by
      have hpos : 0 ≤ 2 * Real.exp 1 * C_L / Real.log 2 + 16 * Real.log 3 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity
      calc _ = (2 * Real.exp 1 * C_L / Real.log 2 + 16 * Real.log 3) * x *
              Real.log (2 * x * T) * 1 := by ring
        _ ≤ (2 * Real.exp 1 * C_L / Real.log 2 + 16 * Real.log 3) * x *
              Real.log (2 * x * T) * (Real.log (Real.log (3 * x)) / Real.log (Real.log 3)) := by
            gcongr
        _ = _ := by ring
    have h2 : (2 * Real.exp 1 * C_L / Real.log 2) * x * Real.log (3 * x) ≤
        (2 * Real.exp 1 * C_L / Real.log 2) * x * Real.log (2 * x * T) := by gcongr
    have h3 : 0 ≤ (2 * Real.exp 1 * C_L / Real.log (4 / 3) + 16 * C_H) /
        Real.log (Real.log 3) * x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by
      positivity
    have halg :
        ((2 * Real.exp 1 * C_L / Real.log (4 / 3) + 2 * Real.exp 1 * C_L / Real.log 2 +
            16 * C_H + 16 * Real.log 3) / Real.log (Real.log 3) + 16 * C_H) *
          x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) =
        ((2 * Real.exp 1 * C_L / Real.log 2 + 16 * Real.log 3) / Real.log (Real.log 3)) *
          x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
        16 * C_H * Real.log (Real.log (3 * x)) * x * Real.log (2 * x * T) +
        (2 * Real.exp 1 * C_L / Real.log (4 / 3) + 16 * C_H) / Real.log (Real.log 3) *
          x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by ring
    linarith
  linarith

/-- **Right-vertical-line Dirichlet-series integral bound** for Gonek–Landau:
along `Re s = c = 1 + 1 / log(3x)` for `t ∈ [t₀, T']` (`1 ≤ t₀ ≤ 2`, `10 ≤ T ≤ T' ≤ T + 1`),
`(1 / (2π)) ∫_{t₀}^{T'} (ζ'/ζ)(c + it) x^{c + it} dt + (T / (2π)) Λ(x)` is uniformly bounded by
`C * (x * log(2xT) * log log(3x) + log x * min T (x / d))` for any `d > 0` separating `x` from all
distinct prime powers. -/
theorem exists_gonek_landau_right_line_bound :
    ∃ C > 0, ∀ {x T t₀ T' d : ℝ}, 1 < x → 10 ≤ T → 1 ≤ t₀ → t₀ ≤ 2 → T ≤ T' → T' ≤ T + 1 →
      0 < d →
      (∀ p r : ℕ, p.Prime → 1 ≤ r → ((p ^ r : ℕ) : ℝ) ≠ x → d ≤ |x - ((p ^ r : ℕ) : ℝ)|) →
      let c : ℝ := 1 + 1 / Real.log (3 * x)
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in t₀..T',
            logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) +
        ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / d)) := by
  obtain ⟨C_L, hC_L, hL_tsum⟩ := exists_tsum_vonMangoldt_div_rpow_le
  obtain ⟨C_H, hC_H, hHarm⟩ := exists_sum_vonMangoldt_div_abs_sub_le
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hll3_pos : 0 < Real.log (Real.log 3) :=
    Real.log_pos (by
      have h : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h)
  set C_1 : ℝ := (1 / (2 * Real.pi)) *
      (2 + (2 * Real.exp 1 * C_L / Real.log (4 / 3) + 2 * Real.exp 1 * C_L / Real.log 2 +
        16 * C_H + 16 * Real.log 3) / Real.log (Real.log 3) + 16 * C_H)
  set C_2 : ℝ := 200 / (2 * Real.pi)
  refine ⟨max C_1 C_2, lt_max_of_lt_right (by positivity),
    fun {x T t₀ T' d} hx1 hT ht₀1 ht₀2 hTT' hT'1 hd hsep ↦ ?_⟩
  dsimp only
  set c : ℝ := 1 + 1 / Real.log (3 * x)
  have hx_pos : 0 < x := by linarith
  have hlog3x_gt1 : 1 < Real.log (3 * x) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos one_pos (zero_lt_one.trans hlog3x_gt1)]
  have hc_lt2 : c < 2 := by
    dsimp only [c]; linarith [(div_lt_one (zero_lt_one.trans hlog3x_gt1)).mpr hlog3x_gt1]
  have hxc_le : x ^ c ≤ Real.exp 1 * x := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos, mul_comm x]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hx_pos.le
    rw [mul_one_div, div_le_one (zero_lt_one.trans hlog3x_gt1)]
    exact Real.log_le_log hx_pos (by linarith)
  have hll3x_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * x)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))
  have hll3x_pos : 0 < Real.log (Real.log (3 * x)) := hll3_pos.trans_le hll3x_ge
  have h1_le_ll : (1 : ℝ) ≤ Real.log (Real.log (3 * x)) / Real.log (Real.log 3) :=
    (one_le_div hll3_pos).mpr hll3x_ge
  have hlog3x_le_2xT : Real.log (3 * x) ≤ Real.log (2 * x * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog2x_le_2xT : Real.log (2 * x) ≤ Real.log (2 * x * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog2xT_ge1 : 1 ≤ Real.log (2 * x * T) := by linarith
  have ht₀_le_T' : t₀ ≤ T' := by linarith
  have hT'_sub_le : T' - t₀ ≤ T := by linarith
  -- Step 1: Interchange integral and Dirichlet series `-logDeriv ζ(c + it)`.
  obtain ⟨hsum_real, htsum_bd⟩ := hL_tsum hx1
  set F : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0 else ((Λ n : ℝ) : ℂ) * (((x / (n : ℝ)) ^ c : ℝ) : ℂ) *
      (((x / (n : ℝ)) : ℝ) : ℂ) ^ ((t : ℂ) * I)
  have hF_norm : ∀ n t, ‖F n t‖ ≤ x ^ c * (Λ n / (n : ℝ) ^ c) := fun n t ↦ by
    dsimp only [F]
    split_ifs with hn
    · subst hn; simp [ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hdiv_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_nonneg (Real.rpow_nonneg hdiv_pos.le c)]
      have h1 : ‖((x / (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
        rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hdiv_pos.ne'),
          ← Complex.ofReal_log hdiv_pos.le]
        rw [show (Real.log (x / (n : ℝ)) : ℂ) * ((t : ℂ) * I) =
          ((Real.log (x / (n : ℝ)) * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [h1, mul_one, Real.div_rpow hx_pos.le hn_pos.le]; ring_nf; exact le_rfl
  have hF_hasSum : ∀ t : ℝ, HasSum (fun n ↦ F n t)
      (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) := by
    intro t
    have hLsum_t := ArithmeticFunction.LSeriesSummable_vonMangoldt
      (s := (c : ℂ) + (t : ℂ) * I) (by simp [hc_gt1])
    have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I) =
        -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) := by
      have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (s := (c : ℂ) + (t : ℂ) * I) (by simp [hc_gt1])
      rw [logDeriv_apply, ← neg_div]; simpa only [LSeries] using h
    have hhs := (hLsum_t.hasSum).mul_right ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I))
    rw [show ∑' n : ℕ, LSeries.term (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I) n =
      LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I) from rfl, hL_eq] at hhs
    refine hhs.congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term]
    · simp only [F, hn, ↓reduceIte, LSeries.term]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hdiv_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
      have hcpow_x : (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
          ((x ^ c : ℝ) : ℂ) * (x : ℂ) ^ ((t : ℂ) * I) := by
        rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx_pos.ne'),
          Complex.ofReal_cpow hx_pos.le]
      have hcpow_n : (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
          (((n : ℝ) ^ c : ℝ) : ℂ) * (n : ℂ) ^ ((t : ℂ) * I) := by
        rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), ← Complex.ofReal_natCast,
          Complex.ofReal_cpow hn_pos.le]
      have hcpow_div : ((x / (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) =
          (x : ℂ) ^ ((t : ℂ) * I) / (n : ℂ) ^ ((t : ℂ) * I) := by
        rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hdiv_pos.ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx_pos.ne'),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hdiv_pos.le,
          ← Complex.ofReal_log hx_pos.le, ← Complex.ofReal_log hn_pos.le,
          Real.log_div hx_pos.ne' hn_pos.ne', ← Complex.exp_sub]
        congr 1; push_cast; ring
      rw [hcpow_x, hcpow_n, hcpow_div, Real.div_rpow hx_pos.le hn_pos.le]
      push_cast; ring
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc t₀ T')) := by
    intro n
    dsimp only [F]
    split_ifs with hn
    · exact aestronglyMeasurable_const
    · have hdiv_pos : 0 < x / (n : ℝ) := div_pos hx_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hcont : Continuous (fun t : ℝ ↦
          ((Λ n : ℝ) : ℂ) * (((x / (n : ℝ)) ^ c : ℝ) : ℂ) *
            (((x / (n : ℝ)) : ℝ) : ℂ) ^ ((t : ℂ) * I)) := by
        have hrew : ∀ t : ℝ, (((x / (n : ℝ)) : ℝ) : ℂ) ^ ((t : ℂ) * I) =
            Complex.exp ((Real.log (x / (n : ℝ)) : ℂ) * ((t : ℂ) * I)) := fun t ↦ by
          rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hdiv_pos.ne'),
            ← Complex.ofReal_log hdiv_pos.le]
        simp_rw [hrew]; fun_prop
      exact hcont.aestronglyMeasurable
  have hint_hasSum : HasSum (fun n : ℕ ↦ ∫ t in t₀..T', F n t)
      (∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ x ^ c * (Λ n / (n : ℝ) ^ c)) hF_meas
      (fun n ↦ ae_of_all _ fun t _ ↦ hF_norm n t)
      (ae_of_all _ fun _ _ ↦ hsum_real.mul_left (x ^ c))
      intervalIntegrable_const
      (ae_of_all _ fun t _ ↦ hF_hasSum t)
  -- Separate the `n = x` diagonal term from the `n ≠ x` terms.
  set diagTerm : ℂ := ((T' - t₀ : ℝ) : ℂ) * (RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℂ)
  have hdiag_split : HasSum
      (fun n : ℕ ↦ if (n : ℝ) = x then 0 else ∫ t in t₀..T', F n t)
      ((∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) - diagTerm) := by
    by_cases hxnat : ∃ m : ℕ, (m : ℝ) = x
    · obtain ⟨m, hm⟩ := hxnat
      have hm_ne : m ≠ 0 := by rintro rfl; simp at hm; linarith
      have hFm : ∫ t in t₀..T', F m t = diagTerm := by
        have hcongr : ∀ t : ℝ, F m t = (RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℂ) := by
          intro t
          dsimp only [F]
          simp only [hm_ne, ↓reduceIte]
          rw [← hm, div_self (Nat.cast_ne_zero.mpr hm_ne),
            Real.one_rpow, Complex.ofReal_one, Complex.one_cpow, mul_one, mul_one,
            RiemannZeta.DerivativeMoments.vonMangoldtReal_natCast]
        simp_rw [hcongr]
        rw [intervalIntegral.integral_const, Complex.real_smul]
      have hsub : HasSum (fun n : ℕ ↦ if n = m then ∫ t in t₀..T', F m t else 0) diagTerm := by
        rw [← hFm]; exact hasSum_ite_eq m _
      refine (hint_hasSum.sub hsub).congr_fun fun n ↦ ?_
      by_cases hnm : n = m
      · subst hnm; simp [hm]
      · have hne : (n : ℝ) ≠ x := by rw [← hm]; exact_mod_cast hnm
        simp [hnm, hne]
    · have hvm0 : RiemannZeta.DerivativeMoments.vonMangoldtReal x = 0 :=
        RiemannZeta.DerivativeMoments.vonMangoldtReal_of_not_exists_natCast hxnat
      have hdiag0 : diagTerm = 0 := by simp [diagTerm, hvm0]
      rw [hdiag0, sub_zero]
      refine hint_hasSum.congr_fun fun n ↦ ?_
      have hne : (n : ℝ) ≠ x := fun h ↦ hxnat ⟨n, h⟩
      simp [hne]
  -- Relate the goal LHS to `-(1 / 2π) * (∑' n ≠ x, ∫ F n) + ((T - (T' - t₀)) / 2π) * Λ(x)`.
  have hLHS_eq :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in t₀..T',
            logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) +
        ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ) =
      -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ((∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) - diagTerm) +
        (((T - (T' - t₀)) / (2 * Real.pi) *
          RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ) := by
    have hneg_int :
        (∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
            (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) =
        -(∫ t in t₀..T', logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
            (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hneg_int]
    set J : ℂ := ∫ t in t₀..T', logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
    dsimp only [diagTerm]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    push_cast
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
    ring
  rw [hLHS_eq]
  -- Bound the small diagonal remainder `|T - (T' - t₀)| * Λ(x) / (2π)`.
  have hdiag_rem :
      ‖(((T - (T' - t₀)) / (2 * Real.pi) *
        RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) * (2 * x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_nonneg (RiemannZeta.DerivativeMoments.vonMangoldtReal_nonneg x)]
    have hTdiff : |T - (T' - t₀)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hΛ_le : RiemannZeta.DerivativeMoments.vonMangoldtReal x ≤ Real.log x := by
      rw [RiemannZeta.DerivativeMoments.vonMangoldtReal_def]
      split_ifs with h
      · obtain ⟨n, rfl⟩ := h; rw [Nat.floor_natCast]; exact ArithmeticFunction.vonMangoldt_le_log
      · exact Real.log_nonneg hx1.le
    have hlogx_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    have h1 : |T - (T' - t₀)| / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x ≤
        (1 / (2 * Real.pi)) * (2 * x) := by
      have := mul_le_mul (div_le_div_of_nonneg_right hTdiff (by positivity : 0 ≤ 2 * Real.pi))
        (hΛ_le.trans hlogx_le) (RiemannZeta.DerivativeMoments.vonMangoldtReal_nonneg x)
        (by positivity)
      linarith [show 2 / (2 * Real.pi) * x = (1 / (2 * Real.pi)) * (2 * x) by ring]
    have he3_le27 : Real.exp 3 ≤ 27 := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hpow : (Real.exp 1) ^ 3 ≤ 27 :=
        calc (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
          _ = 27 := by norm_num
      rw [← Real.exp_natCast_mul] at hpow; norm_num at hpow; exact hpow
    by_cases hx2 : 2 ≤ x
    · have hlog40 : (3 : ℝ) ≤ Real.log (2 * x * T) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) (by nlinarith)
      have hll6 : (1 / 3 : ℝ) ≤ Real.log (Real.log (3 * x)) := by
        have h1 : Real.exp (1 / 3 : ℝ) ≤ Real.log 6 := by
          have he1 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
            have := Real.exp_bound (x := (1 / 3 : ℝ)) (by norm_num) (n := 3) (by norm_num)
            have hle := (abs_le.mp this).2
            simp [Finset.sum_range_succ, Nat.factorial] at hle
            linarith
          have hlog6 : (3 / 2 : ℝ) ≤ Real.log 6 := by
            have : Real.exp (3 / 2 : ℝ) ≤ 6 := by
              have h3 : Real.exp (3 / 2 : ℝ) * Real.exp (3 / 2 : ℝ) = Real.exp 3 := by
                rw [← Real.exp_add]; norm_num
              nlinarith [Real.exp_pos (3 / 2 : ℝ)]
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
          linarith
        exact (by simpa [Real.log_exp] using
          Real.log_le_log (Real.exp_pos _) h1 : (1 / 3 : ℝ) ≤ Real.log (Real.log 6)).trans
          (Real.log_le_log (Real.log_pos (by norm_num))
            (Real.log_le_log (by norm_num) (by linarith)))
      have hprod1 : (1 : ℝ) ≤ Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by nlinarith
      calc |T - (T' - t₀)| / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x
          ≤ (1 / (2 * Real.pi)) * (2 * x) := h1
        _ ≤ (1 / (2 * Real.pi)) *
              (2 * x * (Real.log (2 * x * T) * Real.log (Real.log (3 * x)))) := by
            have h2x : 2 * x ≤ 2 * x * (Real.log (2 * x * T) * Real.log (Real.log (3 * x))) :=
              le_mul_of_one_le_right (by positivity) hprod1
            gcongr
        _ = _ := by ring
    · push Not at hx2
      have hvm0 : RiemannZeta.DerivativeMoments.vonMangoldtReal x = 0 := by
        rw [RiemannZeta.DerivativeMoments.vonMangoldtReal_def]
        split_ifs with h
        · obtain ⟨n, rfl⟩ := h
          have : n = 1 := by
            have h1 : 1 < n := by exact_mod_cast hx1
            have h2 : n < 2 := by exact_mod_cast hx2
            omega
          subst this; simp
        · rfl
      rw [hvm0, mul_zero]; positivity
  -- Step 2: Bound the off-diagonal sum `∑' n ≠ x, ‖∫ F n‖`.
  set g : ℕ → ℝ := fun n ↦
    if n = 0 ∨ (n : ℝ) = x then 0 else
      Λ n * (x / (n : ℝ)) ^ c * min T (2 / |Real.log (x / (n : ℝ))|)
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
    dsimp only [g]; split_ifs
    · exact le_rfl
    · refine mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (le_min (by linarith) (by positivity))
  have hg_maj : ∀ n : ℕ,
      ‖if (n : ℝ) = x then 0 else ∫ t in t₀..T', F n t‖ ≤ g n := by
    intro n
    by_cases hnx : (n : ℝ) = x
    · simp [g, hnx]
    by_cases hn0 : n = 0
    · subst hn0; simp [F, g]
    simp only [g, hn0, hnx, or_self, ↓reduceIte, F]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hdiv_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
    have hdiv_ne1 : x / (n : ℝ) ≠ 1 := fun h ↦ hnx ((div_eq_one_iff_eq hn_pos.ne').mp h).symm
    have hconst_out :
        (∫ t in t₀..T', ((Λ n : ℝ) : ℂ) * (((x / (n : ℝ)) ^ c : ℝ) : ℂ) *
          (((x / (n : ℝ)) : ℝ) : ℂ) ^ ((t : ℂ) * I)) =
        (((Λ n : ℝ) : ℂ) * (((x / (n : ℝ)) ^ c : ℝ) : ℂ)) *
          ∫ t in t₀..T', (((x / (n : ℝ)) : ℝ) : ℂ) ^ ((t : ℂ) * I) :=
      intervalIntegral.integral_const_mul _ _
    rw [hconst_out, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      abs_of_nonneg (Real.rpow_nonneg hdiv_pos.le c)]
    refine mul_le_mul_of_nonneg_left
      ((norm_integral_rpow_it_le hdiv_pos hdiv_ne1 ht₀_le_T').trans
        (min_le_min hT'_sub_le le_rfl))
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hdiv_pos.le c))
  have hg_summable : Summable g := by
    refine Summable.of_nonneg_of_le hg_nn (fun n ↦ ?_) (hsum_real.mul_left (x ^ c * T))
    dsimp only [g]
    split_ifs with h
    · positivity
    · push Not at h
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.1)
      calc Λ n * (x / (n : ℝ)) ^ c * min T (2 / |Real.log (x / (n : ℝ))|)
          ≤ Λ n * (x / (n : ℝ)) ^ c * T :=
            mul_le_mul_of_nonneg_left (min_le_left _ _)
              (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        _ = x ^ c * T * (Λ n / (n : ℝ) ^ c) := by
            rw [Real.div_rpow hx_pos.le hn_pos.le]; ring
  have hoff_norm :
      ‖(∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) - diagTerm‖ ≤ ∑' n : ℕ, g n := by
    rw [← hdiag_split.tsum_eq]
    have hnsum : Summable (fun n : ℕ ↦ ‖if (n : ℝ) = x then 0 else ∫ t in t₀..T', F n t‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_maj hg_summable
    exact (norm_tsum_le_tsum_norm hnsum).trans (hnsum.tsum_le_tsum hg_maj hg_summable)
  -- Step 3: Bound `∑' n, g n` by splitting at `x ≤ 3 / 2` vs `x > 3 / 2`.
  have hg_tsum_bd :=
    off_diag_tsum_bound hC_L hC_H hx1 hT hd hsep hsum_real htsum_bd hHarm
  -- Final assembly with triangle inequality.
  have hnorm_2pi : ‖-((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htri :
      ‖-((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ((∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) - diagTerm) +
        (((T - (T' - t₀)) / (2 * Real.pi) *
          RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)‖ ≤
      C_1 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) +
        C_2 * (Real.log x * min T (x / d)) := by
    calc _ ≤ ‖-((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ((∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
                  (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) - diagTerm)‖ +
            ‖(((T - (T' - t₀)) / (2 * Real.pi) *
              RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = (2 * Real.pi)⁻¹ *
            ‖(∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
                (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) - diagTerm‖ +
            ‖(((T - (T' - t₀)) / (2 * Real.pi) *
              RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)‖ := by
          rw [norm_mul, hnorm_2pi]
      _ ≤ (2 * Real.pi)⁻¹ * (∑' n : ℕ, g n) +
            (1 / (2 * Real.pi)) * (2 * x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
          gcongr
      _ ≤ (2 * Real.pi)⁻¹ *
            (((2 * Real.exp 1 * C_L / Real.log (4 / 3) + 2 * Real.exp 1 * C_L / Real.log 2 +
                16 * C_H + 16 * Real.log 3) / Real.log (Real.log 3) + 16 * C_H) *
              x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
              200 * Real.log x * min T (x / d)) +
            (1 / (2 * Real.pi)) * (2 * x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
          gcongr
      _ = C_1 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) +
            C_2 * (Real.log x * min T (x / d)) := by
          dsimp only [C_1, C_2]; ring
  have h1_nn : 0 ≤ x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by positivity
  have h2_nn : 0 ≤ Real.log x * min T (x / d) :=
    mul_nonneg (Real.log_pos hx1).le (le_min (by linarith) (by positivity))
  calc _ ≤ C_1 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) +
          C_2 * (Real.log x * min T (x / d)) := htri
    _ ≤ max C_1 C_2 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) +
          max C_1 C_2 * (Real.log x * min T (x / d)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max C_1 C_2 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / d)) := by ring

end PaperLib.ZetaDerivativeMoments
