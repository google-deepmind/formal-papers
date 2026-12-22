/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
public import PaperLib.NumberTheory.LanglandsTrace.BarnesDoubleGamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# The Real Barnes G-Function and NIST 5.17.5 Asymptotic Expansion

This module develops the real Barnes double gamma function `Real.barnesG`, bridged directly to the
entire complex Barnes $G$-function `AutomorphicForm.barnesG`, together with its fundamental
functional equation $G(z + 1) = \Gamma(z) G(z)$, positivity on $(0, \infty)$, exact factorial
evaluations at natural numbers, integral representation via $\log \Gamma$, Raabe's integral, and
the complete NIST 5.17.5 asymptotic expansion of $\log G(z + 1)$ as $z \to +\infty$ down to
$-1 / (240 z^2) + O(z^{-4})$ and its shifted forms for $\log G(z + a)$.

## Main declarations

* `Real.barnesG`, `Real.barnesG_def`, `Real.ofReal_barnesG`: real Barnes $G$-function and complex
  compatibility.
* `Real.barnesG_zero`, `Real.barnesG_one`, `Real.barnesG_two`, `Real.barnesG_three`,
  `Real.barnesG_four`, `Real.barnesG_five`, `Real.barnesG_neg_nat`, `Real.barnesG_eq_zero_iff`,
  `Real.barnesG_pos`, `Real.barnesG_add_one`, `Real.barnesG_nat_add_one`,
  `Real.barnesG_nat_add_two`: special values, zero set, positivity, shift recurrence, and
  superfactorial products.
* `Real.log_barnesG_add_one_eq_integral`, `Real.integral_log_Gamma_zero_one`: integral
  representation of $\log G(x + 1)$ on $(-1, \infty)$ and Raabe's integral.
* `Real.zetaPrimeNegOne`, `Real.glaisherKinkelinLog`: $\mathrm{Re}(\zeta'(-1))$ and $\log A$.
* `Real.isBigO_log_barnesG_add_one_sub`, `Real.tendsto_log_barnesG_add_one_sub`,
  `Real.tendsto_sum_log_factorial_sub`, `Real.isBigO_log_barnesG_add_sub`: NIST 5.17.5 asymptotic
  expansion, Euler--Maclaurin/Stirling limit, and shifted expansions.

## References

* Robert Reynolds, Allan Stauffer, *Double integral of logarithm and exponential function
  expressed in terms of the Lerch function*, arXiv:2106.03551 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology Asymptotics
open scoped ComplexConjugate Nat

namespace Real

/-! ### Definition, complex bridge, and basic properties -/

/-- The real Barnes $G$-function, defined as the real part of `AutomorphicForm.barnesG (z : ℂ)`.
Since `AutomorphicForm.barnesG` is conjugation-symmetric, `barnesG z` embeds back to
`AutomorphicForm.barnesG (z : ℂ)`. -/
noncomputable def barnesG (z : ℝ) : ℝ :=
  (AutomorphicForm.barnesG (z : ℂ)).re

/-- Definitional unfolding of `Real.barnesG`. -/
theorem barnesG_def (z : ℝ) : barnesG z = (AutomorphicForm.barnesG (z : ℂ)).re := rfl

/-- Complex embedding compatibility: `(Real.barnesG z : ℂ) = AutomorphicForm.barnesG (z : ℂ)`. -/
theorem ofReal_barnesG (z : ℝ) : (barnesG z : ℂ) = AutomorphicForm.barnesG (z : ℂ) := by
  rw [barnesG_def]
  have hc := AutomorphicForm.barnesG_conj (z : ℂ)
  rw [Complex.conj_ofReal] at hc
  exact Complex.conj_eq_iff_re.mp hc.symm

/-- Continuity of `Real.barnesG` on `ℝ`. -/
theorem continuous_barnesG : Continuous barnesG := by
  have heq : barnesG = fun z : ℝ ↦ (AutomorphicForm.barnesG (z : ℂ)).re := funext barnesG_def
  rw [heq]
  exact Complex.continuous_re.comp
    (AutomorphicForm.differentiable_barnesG.continuous.comp Complex.continuous_ofReal)

/-- At `z = 0`, `Real.barnesG 0 = 0`. -/
@[simp, grind =]
theorem barnesG_zero : barnesG 0 = 0 := by
  rw [barnesG_def, Complex.ofReal_zero, AutomorphicForm.barnesG_zero, Complex.zero_re]

/-- Exact zero set of `Real.barnesG`: `barnesG z = 0 ↔ ∃ n : ℕ, z = -(n : ℝ)`. -/
theorem barnesG_eq_zero_iff (z : ℝ) : barnesG z = 0 ↔ ∃ n : ℕ, z = -(n : ℝ) := by
  rw [← Complex.ofReal_eq_zero, ofReal_barnesG, AutomorphicForm.barnesG_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by exact_mod_cast hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by exact_mod_cast hn⟩

/-- At any nonpositive integer `-(n : ℝ)`, `Real.barnesG (-(n : ℝ)) = 0`. -/
@[simp]
theorem barnesG_neg_nat (n : ℕ) : barnesG (-(n : ℝ)) = 0 :=
  (barnesG_eq_zero_iff _).mpr ⟨n, rfl⟩

/-- `Real.barnesG z ≠ 0` whenever `0 < z`. -/
theorem barnesG_ne_zero_of_pos {z : ℝ} (hz : 0 < z) : barnesG z ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := (barnesG_eq_zero_iff z).mp h0
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Normalization at `z = 1`: `Real.barnesG 1 = 1`. -/
@[simp, grind =]
theorem barnesG_one : barnesG 1 = 1 := by
  rw [barnesG_def, Complex.ofReal_one, AutomorphicForm.barnesG_def, sub_self,
    AutomorphicForm.barnesGPlusOne_def]
  have hfac0 : ∀ k : ℕ, AutomorphicForm.barnesFactor k 0 = 1 := fun k ↦ by
    rw [AutomorphicForm.barnesFactor_def]
    simp
  simp [hfac0]

private lemma prod_one_add_inv_pow (N : ℕ) :
    ∏ k ∈ Finset.range N, (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) =
      ((N : ℝ) + 1) ^ N / (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [show (1 : ℝ) + 1 / ((N : ℝ) + 1) = ((N : ℝ) + 2) / ((N : ℝ) + 1) by
        field_simp [hN1]; ring,
      show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring,
      div_pow, pow_succ ((N : ℝ) + 1) N, pow_succ ((N : ℝ) + 2) N]
    field_simp [hN1, hfac]

private lemma abs_log_one_add_sub_poly_le (M : ℕ) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * u ^ (k + 1) / ((k : ℝ) + 1)| ≤
      2 * |u| ^ (M + 1) / ((M : ℝ) + 1) := by
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := -u) (by rw [abs_neg]; linarith)
  rw [sub_neg_eq_add] at hsum
  have hsplit := hsum.summable.sum_add_tsum_nat_add M
  rw [hsum.tsum_eq] at hsplit
  have hpoly : ∑ i ∈ Finset.range M, (-u) ^ (i + 1) / ((i : ℝ) + 1) =
      -(∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * u ^ (k + 1) / ((k : ℝ) + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_eq_neg_one_mul u, mul_pow, pow_succ (-1 : ℝ) i]
    ring
  have hdiff : Real.log (1 + u) - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * u ^ (k + 1) / ((k : ℝ) + 1) =
      -(∑' j : ℕ, (-u) ^ (j + M + 1) / ((j + M : ℕ) + 1 : ℝ)) := by
    have hEq : -Real.log (1 + u) =
        -(∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * u ^ (k + 1) / ((k : ℝ) + 1)) +
          ∑' j : ℕ, (-u) ^ (j + M + 1) / ((j + M : ℕ) + 1 : ℝ) := by
      simpa only [hpoly, Nat.cast_add] using hsplit.symm
    linarith
  have hgeom : Summable (fun j : ℕ ↦ |u| ^ (M + 1) / ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm_le (j : ℕ) :
      ‖(-u) ^ (j + M + 1) / ((j + M : ℕ) + 1 : ℝ)‖ ≤
        |u| ^ (M + 1) / ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
    have hden_ge : ((M : ℝ) + 1) ≤ ((j + M : ℕ) + 1 : ℝ) := by push_cast; linarith
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((j + M : ℕ) + 1 : ℝ)),
      show j + M + 1 = (M + 1) + j by omega, pow_add]
    calc |u| ^ (M + 1) * |u| ^ j / ((j + M : ℕ) + 1 : ℝ)
        ≤ |u| ^ (M + 1) * |u| ^ j / ((M : ℝ) + 1) := by gcongr
      _ = |u| ^ (M + 1) / ((M : ℝ) + 1) * |u| ^ j := by ring
      _ ≤ |u| ^ (M + 1) / ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by gcongr
  have hnorm_sum := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [hdiff, abs_neg]
  calc |∑' j : ℕ, (-u) ^ (j + M + 1) / ((j + M : ℕ) + 1 : ℝ)|
      ≤ ∑' j : ℕ, ‖(-u) ^ (j + M + 1) / ((j + M : ℕ) + 1 : ℝ)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, |u| ^ (M + 1) / ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ j :=
        hnorm_sum.tsum_le_tsum hterm_le hgeom
    _ = |u| ^ (M + 1) / ((M : ℝ) + 1) * (1 - 1 / 2 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 2 * |u| ^ (M + 1) / ((M : ℝ) + 1) := by norm_num; ring

private lemma barnesGPlusOne_one_eq_one : AutomorphicForm.barnesGPlusOne 1 = 1 := by
  let f : ℕ → ℝ := fun k ↦
    (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) * Real.exp (-1 + 1 / (2 * ((k : ℝ) + 1)))
  have hf_pos (k : ℕ) : 0 < f k := by dsimp only [f]; positivity
  have hfacC (k : ℕ) : AutomorphicForm.barnesFactor k 1 = (f k : ℂ) := by
    rw [AutomorphicForm.barnesFactor_def]; dsimp only [f]; push_cast; simp only [one_pow]
  have hlog_prod (N : ℕ) :
      Real.log (∏ k ∈ Finset.range N, f k) =
        -(Real.log (N.factorial : ℝ) - (((N : ℝ) + 1 / 2) * Real.log ((N : ℝ) + 1) -
          ((N : ℝ) + 1) + Real.log (2 * Real.pi) / 2)) +
          1 - Real.log (2 * Real.pi) / 2 +
          1 / 2 * ((harmonic N : ℝ) - Real.log ((N : ℝ) + 1)) := by
    have hsplit : ∏ k ∈ Finset.range N, f k =
        (∏ k ∈ Finset.range N, (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1)) *
          (∏ k ∈ Finset.range N, Real.exp (-1 + 1 / (2 * ((k : ℝ) + 1)))) :=
      Finset.prod_mul_distrib
    have hexp_prod : ∏ k ∈ Finset.range N, Real.exp (-1 + 1 / (2 * ((k : ℝ) + 1))) =
        Real.exp (-(N : ℝ) + 1 / 2 * (harmonic N : ℝ)) := by
      rw [← Real.exp_sum]; congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, harmonic]
      push_cast; rw [Finset.mul_sum]; congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        rw [one_div, one_div]; field_simp [hk1]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    rw [hsplit, prod_one_add_inv_pow, hexp_prod,
      Real.log_mul (div_pos (pow_pos hN1 N) hfac).ne' (Real.exp_pos _).ne',
      Real.log_div (pow_pos hN1 N).ne' hfac.ne', Real.log_pow, Real.log_exp]; ring
  have hlim_log : Tendsto (fun N : ℕ ↦ Real.log (∏ k ∈ Finset.range N, f k)) atTop
      (𝓝 (1 - Real.log (2 * Real.pi) / 2 + 1 / 2 * Real.eulerMascheroniConstant)) := by
    have h1 := Stirling.tendsto_log_factorial_sub_stirling.neg
    have h2 := Real.tendsto_harmonic_sub_log_add_one.const_mul (1 / 2 : ℝ)
    simpa only [neg_zero, zero_add, sub_add_eq_add_sub] using
      ((h1.add_const (1 - Real.log (2 * Real.pi) / 2)).add h2).congr fun N ↦ by
        rw [hlog_prod N]; ring
  have hlim_prod : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, f k) atTop
      (𝓝 (Real.exp (1 - Real.log (2 * Real.pi) / 2 + 1 / 2 * Real.eulerMascheroniConstant))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp hlim_log).congr fun N ↦
      Real.exp_log (Finset.prod_pos fun k _ ↦ hf_pos k)
  have hE_bd (k : ℕ) (hk : 1 ≤ k) :
      |((k : ℝ) + 1) * Real.log (1 + 1 / ((k : ℝ) + 1)) - 1 + 1 / (2 * ((k : ℝ) + 1))| ≤
        (2 / 3 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hu : |1 / ((k : ℝ) + 1)| ≤ 1 / 2 := by
      rw [abs_of_pos (one_div_pos.mpr hk1), one_div_le hk1 (by norm_num)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hlog : |Real.log (1 + 1 / ((k : ℝ) + 1)) -
        (1 / ((k : ℝ) + 1) - (1 / ((k : ℝ) + 1)) ^ 2 / 2)| ≤
        2 * |1 / ((k : ℝ) + 1)| ^ 3 / 3 := by
      rw [show 1 / ((k : ℝ) + 1) - (1 / ((k : ℝ) + 1)) ^ 2 / 2 =
          ∑ j ∈ Finset.range 2,
            (-1 : ℝ) ^ j * (1 / ((k : ℝ) + 1)) ^ (j + 1) / ((j : ℝ) + 1) by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num; ring]
      exact (abs_log_one_add_sub_poly_le 2 hu).trans_eq (by norm_num)
    rw [show ((k : ℝ) + 1) * Real.log (1 + 1 / ((k : ℝ) + 1)) - 1 + 1 / (2 * ((k : ℝ) + 1)) =
        ((k : ℝ) + 1) * (Real.log (1 + 1 / ((k : ℝ) + 1)) -
          (1 / ((k : ℝ) + 1) - (1 / ((k : ℝ) + 1)) ^ 2 / 2)) by field_simp [hk1.ne']; ring,
      abs_mul, abs_of_pos hk1]
    calc ((k : ℝ) + 1) * |Real.log (1 + 1 / ((k : ℝ) + 1)) -
          (1 / ((k : ℝ) + 1) - (1 / ((k : ℝ) + 1)) ^ 2 / 2)|
        ≤ ((k : ℝ) + 1) * (2 * |1 / ((k : ℝ) + 1)| ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left hlog hk1.le
      _ = (2 / 3 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
          rw [abs_of_pos (one_div_pos.mpr hk1), one_div_pow]; field_simp [hk1.ne']
  have hsum_norm : Summable (fun k : ℕ ↦ ‖AutomorphicForm.barnesFactor k 1 - 1‖) := by
    have hs : Summable (fun k : ℕ ↦ (4 / 3 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using
        ((summable_nat_add_iff 1).mpr h1).mul_left (4 / 3)
    refine hs.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hf_eq : f k = Real.exp (((k : ℝ) + 1) * Real.log (1 + 1 / ((k : ℝ) + 1)) - 1 +
        1 / (2 * ((k : ℝ) + 1))) := by
      dsimp only [f]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
      congr 1; push_cast; ring
    rw [hfacC k, show ((f k : ℂ) - 1) = ((f k - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_norm, hf_eq]
    have hE := hE_bd k hk
    have hk1_ge : (2 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hE1 : |((k : ℝ) + 1) * Real.log (1 + 1 / ((k : ℝ) + 1)) - 1 +
        1 / (2 * ((k : ℝ) + 1))| ≤ 1 :=
      hE.trans (by rw [div_le_one (by positivity)]; nlinarith)
    calc |Real.exp _ - 1| ≤ 2 * |((k : ℝ) + 1) * Real.log (1 + 1 / ((k : ℝ) + 1)) - 1 +
          1 / (2 * ((k : ℝ) + 1))| := Real.abs_exp_sub_one_le hE1
      _ ≤ 2 * ((2 / 3 : ℝ) / ((k : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left hE (by norm_num)
      _ = (4 / 3 : ℝ) / ((k : ℝ) + 1) ^ 2 := by ring
  have hm : Multipliable (fun k : ℕ ↦ AutomorphicForm.barnesFactor k 1) := by
    simpa only [add_sub_cancel] using
      multipliable_one_add_of_summable (f := fun k : ℕ ↦ AutomorphicForm.barnesFactor k 1 - 1)
        hsum_norm
  have ht_C : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, AutomorphicForm.barnesFactor k 1)
      atTop (𝓝 (((Real.exp (1 - Real.log (2 * Real.pi) / 2 +
        1 / 2 * Real.eulerMascheroniConstant) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_prod).congr fun N ↦ by simp [hfacC]
  rw [AutomorphicForm.barnesGPlusOne_def, tendsto_nhds_unique hm.hasProd.tendsto_prod_nat ht_C]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcpow : (2 * (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) =
      ((Real.exp (Real.log (2 * Real.pi) / 2) : ℝ) : ℂ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) / 2 = (((1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow h2pi.le, Real.rpow_def_of_pos h2pi]; push_cast; ring_nf
  have hexp_pre : Complex.exp (-(1 : ℂ) / 2 -
      (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * (1 : ℂ) ^ 2) =
      ((Real.exp (-1 / 2 - (Real.eulerMascheroniConstant + 1) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hcpow, hexp_pre, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
    show Real.log (2 * Real.pi) / 2 + (-1 / 2 - (Real.eulerMascheroniConstant + 1) / 2) +
      (1 - Real.log (2 * Real.pi) / 2 + 1 / 2 * Real.eulerMascheroniConstant) = 0 by ring,
    Real.exp_zero, Complex.ofReal_one]

/-- Normalization at `z = 2`: `Real.barnesG 2 = 1`. -/
@[simp, grind =]
theorem barnesG_two : barnesG 2 = 1 := by
  rw [barnesG_def, show ((2 : ℝ) : ℂ) = (1 : ℂ) + 1 by norm_num, AutomorphicForm.barnesG_def,
    add_sub_cancel_right, barnesGPlusOne_one_eq_one, Complex.one_re]

private lemma complex_barnesG_add_one_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    AutomorphicForm.barnesG (u + 1) = Complex.Gamma u * AutomorphicForm.barnesG u := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let q : ℂ → ℂ := fun z ↦
    AutomorphicForm.barnesG (z + 1) / (Complex.Gamma z * AutomorphicForm.barnesG z)
  have hnonpole {z : ℂ} (hz : z ∈ U) : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have : (0 : ℝ) < z.re := hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_ne {z : ℂ} (hz : z ∈ U) : AutomorphicForm.barnesG z ≠ 0 :=
    AutomorphicForm.barnesG_ne_zero_of_re_pos hz
  have hG1_ne {z : ℂ} (hz : z ∈ U) : AutomorphicForm.barnesG (z + 1) ≠ 0 :=
    AutomorphicForm.barnesG_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.one_re]; exact lt_trans hz (lt_add_one z.re))
  have hGam_ne {z : ℂ} (hz : z ∈ U) : Complex.Gamma z ≠ 0 :=
    Complex.Gamma_ne_zero (hnonpole hz)
  have hq_diff : DifferentiableOn ℂ q U := by
    intro z hz
    have hdG1 : DifferentiableAt ℂ (fun w ↦ AutomorphicForm.barnesG (w + 1)) z :=
      (AutomorphicForm.differentiable_barnesG.comp (differentiable_id.add_const (1 : ℂ))) z
    have hdGam : DifferentiableAt ℂ Complex.Gamma z :=
      Complex.differentiableAt_Gamma z (hnonpole hz)
    have hdG : DifferentiableAt ℂ AutomorphicForm.barnesG z :=
      AutomorphicForm.differentiable_barnesG z
    exact (hdG1.div (hdGam.mul hdG) (mul_ne_zero (hGam_ne hz) (hG_ne hz))).differentiableWithinAt
  have hq_deriv_zero : ∀ z ∈ U, deriv q z = 0 := by
    intro z hz
    have hdG1 : DifferentiableAt ℂ (fun w ↦ AutomorphicForm.barnesG (w + 1)) z :=
      (AutomorphicForm.differentiable_barnesG.comp (differentiable_id.add_const (1 : ℂ))) z
    have hdGam : DifferentiableAt ℂ Complex.Gamma z :=
      Complex.differentiableAt_Gamma z (hnonpole hz)
    have hdG : DifferentiableAt ℂ AutomorphicForm.barnesG z :=
      AutomorphicForm.differentiable_barnesG z
    have hq_ne : q z ≠ 0 := div_ne_zero (hG1_ne hz) (mul_ne_zero (hGam_ne hz) (hG_ne hz))
    have hld_q : logDeriv q z = 0 := by
      have heq_q : q = fun w ↦ AutomorphicForm.barnesG (w + 1) /
          (Complex.Gamma w * AutomorphicForm.barnesG w) := rfl
      rw [heq_q, logDeriv_fun_div (f := fun w ↦ AutomorphicForm.barnesG (w + 1))
          (g := fun w ↦ Complex.Gamma w * AutomorphicForm.barnesG w) z (hG1_ne hz)
          (mul_ne_zero (hGam_ne hz) (hG_ne hz)) hdG1 (hdGam.mul hdG),
        logDeriv_fun_mul (f := Complex.Gamma) (g := AutomorphicForm.barnesG) z
          (hGam_ne hz) (hG_ne hz) hdGam hdG]
      have hld1 : logDeriv (fun w ↦ AutomorphicForm.barnesG (w + 1)) z =
          logDeriv AutomorphicForm.barnesGPlusOne z := by
        have hcomp : (fun w : ℂ ↦ AutomorphicForm.barnesG (w + 1)) =
            AutomorphicForm.barnesGPlusOne := by
          funext w; rw [AutomorphicForm.barnesG_def, add_sub_cancel_right]
        rw [hcomp]
      have hld2 : logDeriv AutomorphicForm.barnesG z =
          logDeriv AutomorphicForm.barnesGPlusOne (z - 1) := by
        have hcomp : AutomorphicForm.barnesG =
            fun w : ℂ ↦ AutomorphicForm.barnesGPlusOne (w - 1) :=
          funext AutomorphicForm.barnesG_def
        rw [hcomp, logDeriv_fun_comp (f := AutomorphicForm.barnesGPlusOne) (g := fun w : ℂ ↦ w - 1)
          (AutomorphicForm.differentiable_barnesGPlusOne (z - 1))
          (differentiableAt_fun_id.sub_const 1)]
        simp
      have hz_p1 : ∀ k : ℕ, z ≠ -((k : ℂ) + 1) :=
        fun k hk ↦ hnonpole hz (k + 1) (by push_cast; exact hk)
      have hz_m1 : ∀ k : ℕ, z - 1 ≠ -((k : ℂ) + 1) :=
        fun k hk ↦ hnonpole hz k (by linear_combination hk)
      have hz0 : z ≠ 0 := by simpa using hnonpole hz 0
      rw [hld1, hld2, AutomorphicForm.logDeriv_barnesGPlusOne hz_p1,
        AutomorphicForm.logDeriv_barnesGPlusOne hz_m1, sub_add_cancel, ← Complex.digamma_def,
        Complex.digamma_apply_add_one z (hnonpole hz)]
      field_simp [hz0]; ring
    rw [logDeriv_apply] at hld_q
    exact (div_eq_zero_iff.mp hld_q).resolve_right hq_ne
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hconst : q u = q 1 :=
    hU_open.is_const_of_deriv_eq_zero hU_pre hq_diff hq_deriv_zero hu
      (show (0 : ℝ) < (1 : ℂ).re by norm_num)
  have hq1 : q 1 = 1 := by
    dsimp only [q]
    have hb2 : AutomorphicForm.barnesG (1 + 1) = 1 := by
      rw [AutomorphicForm.barnesG_def, add_sub_cancel_right, barnesGPlusOne_one_eq_one]
    have hb1 : AutomorphicForm.barnesG 1 = 1 := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← ofReal_barnesG, barnesG_one,
        Complex.ofReal_one]
    rw [hb2, hb1, Complex.Gamma_one, mul_one, div_one]
  rw [hq1] at hconst
  dsimp only [q] at hconst
  exact (div_eq_one_iff_eq (mul_ne_zero (hGam_ne hu) (hG_ne hu))).mp hconst

private lemma joinedIn_segment {S : Set ℂ} {a b : ℂ}
    (h : ∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ S) : JoinedIn S a b :=
  ⟨Path.mk ⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩
    (by simp) (by simp), h⟩

private lemma complex_barnesG_add_one {u : ℂ} (hu : u ≠ 0) :
    AutomorphicForm.barnesG (u + 1) = Complex.Gamma u * AutomorphicForm.barnesG u := by
  by_cases hneg : ∃ m : ℕ, u = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := hneg
    rcases m with _ | m
    · simp at hu
    · have h1 : AutomorphicForm.barnesG (-(m : ℂ)) = 0 :=
        (AutomorphicForm.barnesG_eq_zero_iff _).mpr ⟨m, rfl⟩
      have h2 : AutomorphicForm.barnesG (-((m + 1 : ℕ) : ℂ)) = 0 :=
        (AutomorphicForm.barnesG_eq_zero_iff _).mpr ⟨m + 1, rfl⟩
      rw [show -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) by push_cast; ring, h1, h2, mul_zero]
  · push Not at hneg
    let S : Set ℂ := {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)}
    have hS_open : IsOpen S := by
      have heq : S = {z : ℂ | ∀ m : ℕ, z + m ≠ 0} := by
        ext z; simp only [Set.mem_ofPred_eq, ne_eq, add_eq_zero_iff_eq_neg]; rfl
      rw [heq]
      exact Complex.isOpen_forall_add_natCast_ne_zero
    have hS_path : IsPathConnected S := by
      refine ⟨1, fun m hm ↦ ?_, fun z hz ↦ ?_⟩
      · have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
      · have him_ne {w : ℂ} (hw : w.im ≠ 0) : w ∈ S := fun m hm ↦ hw (by rw [hm]; simp)
        have hre_pos {w : ℂ} (hw : 0 < w.re) : w ∈ S := fun m hm ↦ by
          have h := congrArg Complex.re hm; simp at h; linarith [Nat.cast_nonneg (α := ℝ) m]
        by_cases hzim : z.im = 0
        · by_cases hzre : 0 < z.re
          · refine (joinedIn_segment fun t ↦ hre_pos ?_).symm
            simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re]
            have ht0 : 0 ≤ (t : ℝ) := t.property.1
            have ht1 : (t : ℝ) ≤ 1 := t.property.2
            rcases eq_or_lt_of_le ht1 with ht1' | ht1'
            · simp [ht1']
            · nlinarith
          · have h1 : JoinedIn S (1 : ℂ) (1 + Complex.I) :=
              joinedIn_segment fun t ↦ hre_pos (by simp)
            have h2 : JoinedIn S (1 + Complex.I) (z + Complex.I) :=
              joinedIn_segment fun t ↦ him_ne (by simp [hzim])
            have h3 : JoinedIn S (z + Complex.I) z := by
              refine joinedIn_segment fun t ↦ ?_
              rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
              · have hpt : (1 - (t : ℝ)) • (z + Complex.I) + (t : ℝ) • z = z := by
                  simp [ht1]
                rwa [hpt]
              · refine him_ne ?_
                simp only [Complex.add_im, Complex.smul_im, smul_eq_mul,
                  Complex.I_im, hzim, mul_zero, add_zero]
                linarith
            exact (h1.trans h2).trans h3
        · have h1 : JoinedIn S (1 : ℂ) (1 + (z.im : ℂ) * Complex.I) :=
            joinedIn_segment fun t ↦ hre_pos (by simp)
          have h2 : JoinedIn S (1 + (z.im : ℂ) * Complex.I) z :=
            joinedIn_segment fun t ↦ him_ne (by
              simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
                Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero,
                Complex.one_im, zero_add, Complex.smul_im, smul_eq_mul]
              ring_nf
              exact hzim)
          exact h1.trans h2
    have hf_an : AnalyticOnNhd ℂ (fun z ↦ AutomorphicForm.barnesG (z + 1)) S :=
      (DifferentiableOn.analyticOnNhd
        (AutomorphicForm.differentiable_barnesG.comp
          (differentiable_id.add_const 1)).differentiableOn
        isOpen_univ).mono (Set.subset_univ _)
    have hg_an : AnalyticOnNhd ℂ (fun z ↦ Complex.Gamma z * AutomorphicForm.barnesG z) S := by
      refine AnalyticOnNhd.mul ?_ ?_
      · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hS_open
        exact (Complex.differentiableAt_Gamma z hz).differentiableWithinAt
      · exact (DifferentiableOn.analyticOnNhd
          AutomorphicForm.differentiable_barnesG.differentiableOn isOpen_univ).mono
          (Set.subset_univ _)
    have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
        AutomorphicForm.barnesG (z + 1) = Complex.Gamma z * AutomorphicForm.barnesG z := by
      have hmem : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < z.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by norm_num : (0 : ℝ) < (1 : ℂ).re)
      exact ((hmem.filter_mono nhdsWithin_le_nhds).mono
        fun z hz ↦ complex_barnesG_add_one_of_re_pos hz).frequently
    exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hS_path.isConnected.isPreconnected
      (fun m hm ↦ by
        have h := congrArg Complex.re hm; simp at h; linarith [Nat.cast_nonneg (α := ℝ) m])
      hfreq hneg

/-- Shift functional equation for `Real.barnesG`: for every `z ≠ 0`,
`barnesG (z + 1) = Gamma z * barnesG z`. -/
theorem barnesG_add_one {z : ℝ} (hz : z ≠ 0) :
    barnesG (z + 1) = Gamma z * barnesG z := by
  rw [← Complex.ofReal_inj, Complex.ofReal_mul, ofReal_barnesG, ofReal_barnesG,
    Complex.ofReal_add, Complex.ofReal_one, ← Complex.Gamma_ofReal]
  exact complex_barnesG_add_one (Complex.ofReal_ne_zero.mpr hz)

/-- Positivity of `Real.barnesG` on `(0, ∞)`: `0 < barnesG z` for `0 < z`. -/
theorem barnesG_pos {z : ℝ} (hz : 0 < z) : 0 < barnesG z := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hlt
  · exact barnesG_ne_zero_of_pos hz h0
  · rcases le_total z 1 with hz1 | h1z
    · have hiv := intermediate_value_Icc hz1 continuous_barnesG.continuousOn
      have h0mem : (0 : ℝ) ∈ Set.Icc (barnesG z) (barnesG 1) := ⟨hlt.le, by simp⟩
      obtain ⟨w, hw, hw0⟩ := hiv h0mem
      exact barnesG_ne_zero_of_pos (lt_of_lt_of_le hz hw.1) hw0
    · have hiv := intermediate_value_Icc' h1z continuous_barnesG.continuousOn
      have h0mem : (0 : ℝ) ∈ Set.Icc (barnesG z) (barnesG 1) := ⟨hlt.le, by simp⟩
      obtain ⟨w, hw, hw0⟩ := hiv h0mem
      exact barnesG_ne_zero_of_pos (lt_of_lt_of_le zero_lt_one hw.1) hw0

/-- Superfactorial evaluation at `n + 1`:
`barnesG (n + 1) = ∏ k ∈ Finset.range n, (k ! : ℝ)`. -/
theorem barnesG_nat_add_one (n : ℕ) :
    barnesG ((n : ℝ) + 1) = ∏ k ∈ Finset.range n, (k.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_succ, add_assoc, add_comm (1 : ℝ) 1, ← add_assoc, barnesG_add_one hn1, ih,
      Gamma_nat_eq_factorial, Finset.prod_range_succ, mul_comm]

/-- Superfactorial evaluation at `n + 2`:
`barnesG (n + 2) = ∏ k ∈ Finset.range n, ((k + 1)! : ℝ)`. -/
theorem barnesG_nat_add_two (n : ℕ) :
    barnesG ((n : ℝ) + 2) = ∏ k ∈ Finset.range n, ((k + 1).factorial : ℝ) := by
  rw [show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring, barnesG_nat_add_one,
    Finset.prod_range_succ']
  simp

/-- Exact value `Real.barnesG 3 = 1`. -/
theorem barnesG_three : barnesG 3 = 1 := by
  have h := barnesG_nat_add_two 1
  norm_num at h
  exact h

/-- Exact value `Real.barnesG 4 = 2`. -/
theorem barnesG_four : barnesG 4 = 2 := by
  have h := barnesG_nat_add_two 2
  norm_num [Finset.prod_range_succ] at h
  exact h

/-- Exact value `Real.barnesG 5 = 12`. -/
theorem barnesG_five : barnesG 5 = 12 := by
  have h := barnesG_nat_add_two 3
  norm_num [Finset.prod_range_succ] at h
  exact h

/-- Sharpness witness showing `0 < z` cannot be dropped from `Real.barnesG_pos`:
`barnesG (-1 / 2) < 0`. -/
theorem barnesG_neg_one_half_lt_zero : barnesG (-1 / 2) < 0 := by
  have hrec := barnesG_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hrec
  have hpos : 0 < barnesG (1 / 2) := barnesG_pos (by norm_num)
  have hGam : Gamma (-1 / 2) < 0 := by
    have hg := Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Gamma_one_half_eq] at hg
    have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    linarith
  nlinarith

/-! ### Glaisher–Kinkelin constant, integral representation, and Raabe's integral -/

/-- The real part of $\zeta'(-1)$, appearing as the constant term in the NIST 5.17.5 asymptotic
expansion of $\log G(z + 1)$. -/
noncomputable def zetaPrimeNegOne : ℝ := (deriv riemannZeta (-1 : ℂ)).re

/-- Definitional unfolding of `Real.zetaPrimeNegOne`. -/
theorem zetaPrimeNegOne_def : zetaPrimeNegOne = (deriv riemannZeta (-1 : ℂ)).re := rfl

/-- The logarithm of the Glaisher–Kinkelin constant, $\log A = 1 / 12 - \mathrm{Re}(\zeta'(-1))$. -/
noncomputable def glaisherKinkelinLog : ℝ := 1 / 12 - zetaPrimeNegOne

/-- Definitional unfolding of `Real.glaisherKinkelinLog`. -/
theorem glaisherKinkelinLog_def : glaisherKinkelinLog = 1 / 12 - zetaPrimeNegOne := rfl

/-- `Real.glaisherKinkelinLog` agrees with `Real.log Real.glaisherKinkelinConstant`. -/
theorem glaisherKinkelinLog_eq_log_glaisherKinkelinConstant :
    glaisherKinkelinLog = Real.log glaisherKinkelinConstant :=
  Real.log_glaisherKinkelinConstant.symm

/-- Relation $\zeta'(-1) = 1 / 12 - \log A$. -/
theorem zetaPrimeNegOne_eq_one_twelfth_sub_log :
    zetaPrimeNegOne = 1 / 12 - Real.log glaisherKinkelinConstant := by
  rw [← glaisherKinkelinLog_eq_log_glaisherKinkelinConstant, glaisherKinkelinLog_def]
  ring

private lemma continuousOn_log_Gamma_Ioi : ContinuousOn (fun y : ℝ ↦ Real.log (Gamma y)) (Ioi 0) :=
  fun y (hy : 0 < y) ↦ ((differentiableAt_Gamma fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.log
      (Gamma_pos_of_pos hy).ne').continuousWithinAt

/-- Derivative of $\log G(x + 1)$ on $(-1, \infty)$:
$\frac{d}{dx} \log G(x + 1) = \frac{\log(2\pi)}{2} - \frac{1}{2} - x + x \psi(x + 1)$. -/
theorem hasDerivAt_log_barnesG_add_one {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (barnesG (t + 1)))
      (Real.log (2 * Real.pi) / 2 - 1 / 2 - x + x * digamma (x + 1)) x := by
  have hx1 : 0 < x + 1 := by linarith
  have hG_pos : 0 < barnesG (x + 1) := barnesG_pos hx1
  have hfun : (fun t : ℝ ↦ AutomorphicForm.barnesG ((t + 1 : ℝ) : ℂ)) =
      fun t : ℝ ↦ AutomorphicForm.barnesGPlusOne (t : ℂ) :=
    funext fun t ↦ by
      rw [AutomorphicForm.barnesG_def, Complex.ofReal_add, Complex.ofReal_one,
        add_sub_cancel_right]
  have hof : HasDerivAt (fun t : ℝ ↦ AutomorphicForm.barnesG ((t + 1 : ℝ) : ℂ))
      (deriv AutomorphicForm.barnesGPlusOne (x : ℂ)) x := by
    rw [hfun]
    exact (AutomorphicForm.differentiable_barnesGPlusOne (x : ℂ)).hasDerivAt.comp_ofReal
  have hr : HasDerivAt (fun t : ℝ ↦ barnesG (t + 1))
      (deriv AutomorphicForm.barnesGPlusOne (x : ℂ)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hof
  have hnp : ∀ k : ℕ, (x : ℂ) ≠ -((k : ℂ) + 1) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.add_re, Complex.natCast_re,
      Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hG_eq : AutomorphicForm.barnesGPlusOne (x : ℂ) = (barnesG (x + 1) : ℂ) := by
    rw [ofReal_barnesG]; exact (congrFun hfun x).symm
  have hG_ne : AutomorphicForm.barnesGPlusOne (x : ℂ) ≠ 0 := by
    rw [hG_eq]; exact Complex.ofReal_ne_zero.mpr hG_pos.ne'
  have hderiv_eq : deriv AutomorphicForm.barnesGPlusOne (x : ℂ) =
      (((Real.log (2 * Real.pi) / 2 - 1 / 2 - x + x * digamma (x + 1)) *
        barnesG (x + 1) : ℝ) : ℂ) := by
    have hld := AutomorphicForm.logDeriv_barnesGPlusOne hnp
    rw [logDeriv_apply] at hld
    rw [(div_eq_iff hG_ne).mp hld, hG_eq]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h2pi.le, show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.digamma_ofReal]
    push_cast; ring
  rw [hderiv_eq, Complex.ofReal_re] at hr
  exact (hr.log hG_pos.ne').congr_deriv (by field_simp [hG_pos.ne'])

/-- Integral representation of $\log G(x + 1)$ for $x > -1$:
$\log G(x + 1) = \left(\frac{\log(2\pi)}{2} - \frac{1}{2}\right) x - \frac{x^2}{2} +
x \log \Gamma(x + 1) - \int_0^x \log \Gamma(t + 1)\,dt$. -/
theorem log_barnesG_add_one_eq_integral {x : ℝ} (hx : -1 < x) :
    Real.log (barnesG (x + 1)) =
      (Real.log (2 * Real.pi) / 2 - 1 / 2) * x - x ^ 2 / 2 +
        x * Real.log (Gamma (x + 1)) - ∫ t in (0 : ℝ)..x, Real.log (Gamma (t + 1)) := by
  let F : ℝ → ℝ := fun t ↦ Real.log (barnesG (t + 1))
  let G : ℝ → ℝ := fun t ↦
    (Real.log (2 * Real.pi) / 2 - 1 / 2) * t - t ^ 2 / 2 +
      t * Real.log (Gamma (t + 1)) - ∫ s in (0 : ℝ)..t, Real.log (Gamma (s + 1))
  have hcont_lG : ContinuousOn (fun s : ℝ ↦ Real.log (Gamma (s + 1))) (Ioi (-1 : ℝ)) :=
    continuousOn_log_Gamma_Ioi.comp (continuous_id.add continuous_const).continuousOn
      fun s (hs : -1 < s) ↦ mem_Ioi.mpr (by linarith)
  have hd_diff (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) x) : HasDerivAt (fun u ↦ F u - G u) 0 t := by
    have ht1 : -1 < t := by
      rcases le_total 0 x with h | h
      · rw [uIcc_of_le h] at ht; linarith [ht.1]
      · rw [uIcc_of_ge h] at ht; linarith [ht.1]
    have hpoly : HasDerivAt (fun u : ℝ ↦ (Real.log (2 * Real.pi) / 2 - 1 / 2) * u - u ^ 2 / 2)
        (Real.log (2 * Real.pi) / 2 - 1 / 2 - t) t :=
      (((hasDerivAt_id t).const_mul _).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by norm_num)
    have hlg : HasDerivAt (fun u : ℝ ↦ Real.log (Gamma (u + 1))) (digamma (t + 1)) t := by
      have hnp : ∀ m : ℕ, t + 1 ≠ -(m : ℝ) := fun m hm ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      simpa [Function.comp_def] using (hasDerivAt_log_Gamma hnp).comp t
        ((hasDerivAt_id t).add_const 1)
    have hGam : HasDerivAt (fun u : ℝ ↦ u * Real.log (Gamma (u + 1)))
        (1 * Real.log (Gamma (t + 1)) + t * digamma (t + 1)) t :=
      (hasDerivAt_id t).mul hlg
    have hint : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Real.log (Gamma (s + 1)))
        (Real.log (Gamma (t + 1))) t := by
      have hint_iv : IntervalIntegrable (fun s : ℝ ↦ Real.log (Gamma (s + 1))) volume 0 t :=
        (hcont_lG.mono fun s hs ↦ mem_Ioi.mpr (by
          rcases le_total 0 t with h | h
          · rw [uIcc_of_le h] at hs; linarith [hs.1]
          · rw [uIcc_of_ge h] at hs; linarith [hs.1])).intervalIntegrable
      exact intervalIntegral.integral_hasDerivAt_right hint_iv
        (hcont_lG.stronglyMeasurableAtFilter isOpen_Ioi t (mem_Ioi.mpr ht1))
        (hcont_lG.continuousAt (isOpen_Ioi.mem_nhds ht1))
    exact ((hasDerivAt_log_barnesG_add_one ht1).sub ((hpoly.add hGam).sub hint)).congr_deriv
      (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_diff intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  dsimp only [F, G] at hftc
  simp only [zero_add, barnesG_one, Gamma_one, Real.log_one, mul_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    intervalIntegral.integral_same] at hftc
  linarith

/-- **Raabe's integral** for $\log \Gamma$: $\int_0^1 \log \Gamma(t)\,dt = \frac{\log(2\pi)}{2}$. -/
theorem integral_log_Gamma_zero_one :
    ∫ t in (0 : ℝ)..1, Real.log (Gamma t) = Real.log (2 * Real.pi) / 2 := by
  have h1 := log_barnesG_add_one_eq_integral (x := 1) (by norm_num)
  rw [show (1 : ℝ) + 1 = 2 by norm_num, barnesG_two, Gamma_two, Real.log_one,
    mul_zero, add_zero, one_pow] at h1
  have hshift : ∫ t in (0 : ℝ)..1, Real.log (Gamma (t + 1)) =
      (∫ t in (0 : ℝ)..1, Real.log t) + ∫ t in (0 : ℝ)..1, Real.log (Gamma t) := by
    rw [← intervalIntegral.integral_add intervalIntegral.intervalIntegrable_log'
      intervalIntegrable_log_Gamma]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    rw [Gamma_add_one ht.1.ne', Real.log_mul ht.1.ne' (Gamma_pos_of_pos ht.1).ne']
  rw [hshift, integral_log, mul_one, zero_mul, Real.log_one] at h1
  linarith

/-- Half-interval Raabe integral:
$\int_0^{1/2} \log \Gamma(t)\,dt = \frac{\log(2\pi)}{4} - \frac{\log 2}{24} + \frac{3}{2}\log A$. -/
theorem integral_log_Gamma_zero_one_half :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Gamma t) =
      Real.log (2 * Real.pi) / 4 - Real.log 2 / 24 + (3 / 2 : ℝ) * glaisherKinkelinLog := by
  have ii_sub {c d : ℝ} (hcd : c ≤ d) (hc : 0 ≤ c) (hd : d ≤ 1) :
      IntervalIntegrable (fun t ↦ Real.log (Gamma t)) volume c d :=
    intervalIntegrable_log_Gamma.mono_set
      (by rw [uIcc_of_le hcd, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hc hd)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (ii_sub (by norm_num) le_rfl (by norm_num)) (ii_sub (by norm_num) (by norm_num) le_rfl)
  rw [integral_log_Gamma_zero_one] at hadj
  have hL : ∫ x in (0 : ℝ)..1, Real.log (Gamma ((1 + x) / 2)) =
      2 * ∫ t in (1 / 2 : ℝ)..1, Real.log (Gamma t) := by
    have hc := intervalIntegral.integral_comp_mul_add (fun t ↦ Real.log (Gamma t))
      (a := (0 : ℝ)) (b := 1) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
    norm_num at hc
    rw [← hc]; exact intervalIntegral.integral_congr fun x _ ↦ by ring_nf
  have hR : ∫ x in (0 : ℝ)..1, Real.log (Gamma ((1 - x) / 2)) =
      2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Gamma t) := by
    have hc := intervalIntegral.integral_comp_sub_mul (fun t ↦ Real.log (Gamma t))
      (a := (0 : ℝ)) (b := 1) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
    norm_num at hc
    rw [← hc]; exact intervalIntegral.integral_congr fun x _ ↦ by ring_nf
  have hi1 : IntervalIntegrable (fun x ↦ Real.log (Gamma ((1 + x) / 2))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_log_Gamma_Ioi.comp
      ((continuous_const.add continuous_id).div_const 2).continuousOn
      fun x hx ↦ mem_Ioi.mpr (by linarith [hx.1])
  have hi2 : IntervalIntegrable (fun x ↦ Real.log (Gamma ((1 - x) / 2))) volume 0 1 := by
    have hc := ((ii_sub (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl (by norm_num)).comp_mul_left
      (c := (1 / 2 : ℝ))).comp_sub_left (1 : ℝ)
    norm_num at hc
    exact hc.symm.congr_ae (ae_of_all _ fun x ↦ by dsimp; ring_nf)
  have hratio := Real.integral_log_Gamma_half_ratio
  rw [← glaisherKinkelinLog_eq_log_glaisherKinkelinConstant] at hratio
  have hsplit : ∫ x in (0 : ℝ)..1, Real.log (Gamma ((1 + x) / 2) / Gamma ((1 - x) / 2)) =
      (∫ x in (0 : ℝ)..1, Real.log (Gamma ((1 + x) / 2))) -
        ∫ x in (0 : ℝ)..1, Real.log (Gamma ((1 - x) / 2)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rcases eq_or_lt_of_le hx.2 with rfl | _
    · simp
    · exact Real.log_div (Gamma_pos_of_pos (by linarith [hx.1])).ne'
        (Gamma_pos_of_pos (by linarith)).ne'
  rw [hsplit, hL, hR] at hratio
  simp only [one_div] at hadj hratio ⊢
  linarith

/-- Exact value $\log G(3 / 2) = \frac{1}{8} + \frac{\log \pi}{4} + \frac{\log 2}{24} -
\frac{3}{2}\log A$. -/
theorem log_barnesG_three_halves :
    Real.log (barnesG (3 / 2)) =
      1 / 8 + Real.log Real.pi / 4 + Real.log 2 / 24 - (3 / 2 : ℝ) * glaisherKinkelinLog := by
  have h := log_barnesG_add_one_eq_integral (x := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
  have hGam : Real.log (Gamma (3 / 2)) = Real.log Real.pi / 2 - Real.log 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq,
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.log_sqrt Real.pi_pos.le,
      Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]; ring
  have hint : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Gamma (t + 1)) =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log t) +
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Gamma t) := by
    have hsub : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl (by norm_num)
    rw [← intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_log'.mono_set hsub)
      (intervalIntegrable_log_Gamma.mono_set hsub)]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le (by norm_num)] at ht
    rw [Gamma_add_one ht.1.ne', Real.log_mul ht.1.ne' (Gamma_pos_of_pos ht.1).ne']
  rw [hGam, hint, integral_log, integral_log_Gamma_zero_one_half,
    Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_div one_ne_zero two_ne_zero,
    Real.log_one] at h
  simp only [zero_mul, Real.log_zero] at h
  linarith

/-- Exact value $\log G(1 / 2) = \frac{1}{8} - \frac{\log \pi}{4} + \frac{\log 2}{24} -
\frac{3}{2}\log A$. -/
theorem log_barnesG_one_half :
    Real.log (barnesG (1 / 2)) =
      1 / 8 - Real.log Real.pi / 4 + Real.log 2 / 24 - (3 / 2 : ℝ) * glaisherKinkelinLog := by
  have hrec := barnesG_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Gamma_one_half_eq] at hrec
  have h32 := congrArg Real.log hrec
  rw [Real.log_mul (Real.sqrt_pos.mpr Real.pi_pos).ne' (barnesG_pos (by norm_num)).ne',
    Real.log_sqrt Real.pi_pos.le, log_barnesG_three_halves] at h32
  linarith

private lemma continuousOn_binetMu_Ioi : ContinuousOn binetMu (Ioi 0) := by
  intro u (hu : 0 < u)
  have hcont : ContinuousOn (fun v ↦
      Real.log (Gamma v) - ((v - 1 / 2) * Real.log v - v + Real.log (2 * Real.pi) / 2))
      (Ioi 0) :=
    continuousOn_log_Gamma_Ioi.sub (fun v (hv : 0 < v) ↦
      (((continuousAt_id.sub continuousAt_const).mul
        (Real.continuousAt_log hv.ne')).sub continuousAt_id |>.add
        continuousAt_const).continuousWithinAt)
  exact (hcont.congr fun v hv ↦ by rw [log_Gamma_eq_binetMu hv]; ring) u hu

private lemma log_barnesG_add_one_eq_binetMu {x : ℝ} (hx : 0 ≤ x) :
    Real.log (barnesG (x + 1)) =
      x ^ 2 / 2 * Real.log (x + 1) - 3 / 4 * x ^ 2 + (Real.log (2 * Real.pi) - 1) / 2 * x +
        x * binetMu (x + 1) - ∫ u in (1 : ℝ)..(x + 1), binetMu u := by
  let P : ℝ → ℝ := fun u ↦
    (u ^ 2 - u) / 2 * Real.log u - 3 / 4 * u ^ 2 + (1 + Real.log (2 * Real.pi)) / 2 * u
  let S : ℝ → ℝ := fun u ↦ (u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2
  have hP_deriv (u : ℝ) (hu : u ∈ uIcc (1 : ℝ) (x + 1)) : HasDerivAt P (S u) u := by
    rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ x + 1)] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have h1 : HasDerivAt (fun v : ℝ ↦ (v ^ 2 - v) / 2) (u - 1 / 2) u :=
      (((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun v : ℝ ↦ 3 / 4 * v ^ 2) (3 / 2 * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (3 / 4 : ℝ)).congr_deriv (by norm_num; ring)
    have h4 := (hasDerivAt_id u).const_mul ((1 + Real.log (2 * Real.pi)) / 2)
    refine (((h1.mul (Real.hasDerivAt_log hu0.ne')).sub h3).add h4).congr_deriv ?_
    field_simp [hu0.ne']; ring
  have hS_int : IntervalIntegrable S volume 1 (x + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ x + 1)]
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    exact (((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_log hu0.ne')).sub continuousAt_id |>.add
      continuousAt_const).continuousWithinAt
  have hmu_int : IntervalIntegrable binetMu volume 1 (x + 1) :=
    (continuousOn_binetMu_Ioi.mono fun u hu ↦ by
      rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ x + 1)] at hu
      exact mem_Ioi.mpr (by linarith [hu.1])).intervalIntegrable
  have hshift_int : ∫ t in (0 : ℝ)..x, Real.log (Gamma (t + 1)) =
      ∫ u in (1 : ℝ)..(x + 1), Real.log (Gamma u) := by
    simpa [zero_add] using intervalIntegral.integral_comp_add_right
      (fun u ↦ Real.log (Gamma u)) (1 : ℝ) (a := (0 : ℝ)) (b := x)
  have hgam_split : ∫ u in (1 : ℝ)..(x + 1), Real.log (Gamma u) =
      (P (x + 1) - P 1) + ∫ u in (1 : ℝ)..(x + 1), binetMu u := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv hS_int,
      ← intervalIntegral.integral_add hS_int hmu_int]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ x + 1)] at hu
    rw [log_Gamma_eq_binetMu (by linarith [hu.1])]
  rw [log_barnesG_add_one_eq_integral (by linarith : -1 < x), hshift_int, hgam_split,
    log_Gamma_eq_binetMu (by linarith)]
  dsimp only [P]; rw [Real.log_one]; ring

private lemma abs_binetMu_sub_one_twelfth_le {u : ℝ} (hu : 0 < u) :
    |binetMu u - 1 / (12 * u)| ≤ 1 / (360 * u ^ 3) := by
  have hlt := abs_binetMu_sub_sum_lt hu 1
  simp only [Finset.sum_range_one, mul_zero, zero_add, Nat.reduceMul,
    bernoulli_two, Nat.reduceAdd, pow_succ] at hlt
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_four]; norm_num
  rw [hb4] at hlt; norm_num at hlt
  rw [show (1 / 6 : ℝ) / (2 * u) = 1 / (12 * u) by ring,
    show (1 / 30 : ℝ) / (12 * (u * u * u)) = 1 / (360 * u ^ 3) by ring] at hlt
  exact hlt.le

private lemma integrableOn_binetMu_sub_Ioi_one :
    IntegrableOn (fun u : ℝ ↦ binetMu u - 1 / (12 * u)) (Ioi 1) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ (1 / 360 : ℝ) * u ^ (-3 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
  have hm : AEStronglyMeasurable (fun u : ℝ ↦ binetMu u - 1 / (12 * u))
      (volume.restrict (Ioi 1)) := by
    refine ((continuousOn_binetMu_Ioi.mono (Ioi_subset_Ioi zero_le_one)).sub fun u (hu : 1 < u) ↦
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero (by norm_num) (by dsimp; linarith))).continuousWithinAt).aestronglyMeasurable
      measurableSet_Ioi
  refine hdom.mono' hm ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 1 < u) ↦ ?_)
  have hu0 : 0 < u := zero_lt_one.trans hu
  rw [Real.norm_eq_abs, show (1 / 360 : ℝ) * u ^ (-3 : ℝ) = 1 / (360 * u ^ 3) by
    rw [Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
  exact abs_binetMu_sub_one_twelfth_le hu0

private noncomputable def barnesGAsympConst : ℝ :=
  -1 / 6 - ∫ u in Ioi (1 : ℝ), (binetMu u - 1 / (12 * u))

private lemma abs_binetMu_sub_two_terms_le {u : ℝ} (hu : 0 < u) :
    |binetMu u - (1 / (12 * u) - 1 / (360 * u ^ 3))| ≤
      |(bernoulli 6 : ℝ)| / (30 * u ^ 5) := by
  have hlt := abs_binetMu_sub_sum_lt hu 2
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_four]; norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    mul_zero, mul_one, Nat.reduceAdd, Nat.reduceMul, pow_one, bernoulli_two, hb4] at hlt
  norm_num at hlt
  rw [show (1 / 6 : ℝ) / (2 * u) + -(1 / 30) / (12 * u ^ 3) =
    1 / (12 * u) - 1 / (360 * u ^ 3) by ring] at hlt
  exact hlt.le.trans_eq (by rw [bernoulli_six]; norm_num)

private lemma integral_binetMu_Ioc_split {x : ℝ} (hx : 0 < x) :
    (∫ u in Ioi (1 : ℝ), (binetMu u - 1 / (12 * u))) -
      (∫ u in Ioi (x + 1), (binetMu u - 1 / (12 * u))) =
      (∫ u in (1 : ℝ)..(x + 1), binetMu u) - 1 / 12 * Real.log (x + 1) := by
  have hx1 : 1 < x + 1 := by linarith
  have hint_tail : IntegrableOn (fun u : ℝ ↦ binetMu u - 1 / (12 * u)) (Ioi (x + 1)) :=
    integrableOn_binetMu_sub_Ioi_one.mono_set (Ioi_subset_Ioi hx1.le)
  have hi_full : ∫ u in Ioi (1 : ℝ), (binetMu u - 1 / (12 * u)) =
      (∫ u in Ioc (1 : ℝ) (x + 1), (binetMu u - 1 / (12 * u))) +
        ∫ u in Ioi (x + 1), (binetMu u - 1 / (12 * u)) := by
    have hdisj : Disjoint (Ioc (1 : ℝ) (x + 1)) (Ioi (x + 1)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2 h1.2
    rw [← Ioc_union_Ioi_eq_Ioi hx1.le, setIntegral_union hdisj measurableSet_Ioi
      (integrableOn_binetMu_sub_Ioi_one.mono_set Ioc_subset_Ioi_self) hint_tail]
  have hIoc_eq : ∫ u in Ioc (1 : ℝ) (x + 1), (binetMu u - 1 / (12 * u)) =
      (∫ u in (1 : ℝ)..(x + 1), binetMu u) - 1 / 12 * Real.log (x + 1) := by
    rw [← intervalIntegral.integral_of_le hx1.le]
    have h2 : IntervalIntegrable (fun u : ℝ ↦ 1 / (12 * u)) volume 1 (x + 1) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hx1.le]
      intro u hu
      exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero (by norm_num) (by dsimp; linarith [hu.1]))).continuousWithinAt
    have h1 : IntervalIntegrable binetMu volume 1 (x + 1) := by
      have hsub := intervalIntegrable_iff_integrableOn_Ioc_of_le hx1.le |>.mpr
        (integrableOn_binetMu_sub_Ioi_one.mono_set Ioc_subset_Ioi_self)
      simpa using hsub.add h2
    rw [intervalIntegral.integral_sub h1 h2, show ∫ u in (1 : ℝ)..(x + 1), 1 / (12 * u) =
        1 / 12 * ∫ u in (1 : ℝ)..(x + 1), u⁻¹ by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      integral_inv_of_pos zero_lt_one (by linarith), div_one]
  rw [hi_full, hIoc_eq]; ring

private lemma abs_integral_binetMu_tail_sub_le {x : ℝ} (hx : 0 < x) :
    |(∫ u in Ioi (x + 1), (binetMu u - 1 / (12 * u))) - (-1 / (720 * (x + 1) ^ 2))| ≤
      |(bernoulli 6 : ℝ)| / (120 * x ^ 4) := by
  have hx1 : 1 < x + 1 := by linarith
  have hint_tail : IntegrableOn (fun u : ℝ ↦ binetMu u - 1 / (12 * u)) (Ioi (x + 1)) :=
    integrableOn_binetMu_sub_Ioi_one.mono_set (Ioi_subset_Ioi hx1.le)
  have hint_pow3 : IntegrableOn (fun u : ℝ ↦ -1 / (360 * u ^ 3)) (Ioi (x + 1)) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1)
      (by positivity : 0 < x + 1)).const_mul (-1 / 360 : ℝ))
      (fun u hu ↦ by
        rw [Real.rpow_neg (by linarith [hu.out]), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]; ring) measurableSet_Ioi
  have hpow3_val : ∫ u in Ioi (x + 1), (-1 / (360 * u ^ 3)) = -1 / (720 * (x + 1) ^ 2) := by
    have h0 := integral_Ioi_rpow_of_lt (a := -3) (c := x + 1) (by norm_num) (by positivity)
    rw [show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h0
    have hcongr : ∫ u in Ioi (x + 1), (-1 / (360 * u ^ 3)) =
        (-1 / 360 : ℝ) * ∫ u in Ioi (x + 1), u ^ (-3 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [Real.rpow_neg (by linarith [hu.out]),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hcongr, h0]; field_simp [(by positivity : x + 1 ≠ 0)]; ring
  have hint_rem : IntegrableOn (fun u : ℝ ↦ binetMu u - (1 / (12 * u) - 1 / (360 * u ^ 3)))
      (Ioi (x + 1)) :=
    (hint_tail.sub hint_pow3).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  have hint_dom : IntegrableOn (fun u : ℝ ↦ |(bernoulli 6 : ℝ)| / 30 * u ^ (-5 : ℝ))
      (Ioi (x + 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1)
      (by positivity : 0 < x + 1)).const_mul _
  have hdom_val : ∫ u in Ioi (x + 1), |(bernoulli 6 : ℝ)| / 30 * u ^ (-5 : ℝ) =
      |(bernoulli 6 : ℝ)| / (120 * (x + 1) ^ 4) := by
    have h0 := integral_Ioi_rpow_of_lt (a := -5) (c := x + 1) (by norm_num) (by positivity)
    rw [show (-5 : ℝ) + 1 = -4 by norm_num, Real.rpow_neg (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h0
    rw [integral_const_mul, h0]; field_simp [(by positivity : x + 1 ≠ 0)]; ring
  have hsub : (∫ u in Ioi (x + 1), (binetMu u - 1 / (12 * u))) - (-1 / (720 * (x + 1) ^ 2)) =
      ∫ u in Ioi (x + 1), (binetMu u - (1 / (12 * u) - 1 / (360 * u ^ 3))) := by
    rw [← hpow3_val, ← integral_sub hint_tail hint_pow3]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hsub]
  calc |∫ u in Ioi (x + 1), (binetMu u - (1 / (12 * u) - 1 / (360 * u ^ 3)))|
      ≤ ∫ u in Ioi (x + 1), ‖binetMu u - (1 / (12 * u) - 1 / (360 * u ^ 3))‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (x + 1), |(bernoulli 6 : ℝ)| / 30 * u ^ (-5 : ℝ) := by
        refine setIntegral_mono_on hint_rem.norm hint_dom measurableSet_Ioi fun u hu ↦ ?_
        have hu0 : 0 < u := by linarith [hu.out]
        rw [Real.norm_eq_abs, Real.rpow_neg hu0.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        exact (abs_binetMu_sub_two_terms_le hu0).trans_eq (by ring)
    _ = |(bernoulli 6 : ℝ)| / (120 * (x + 1) ^ 4) := hdom_val
    _ ≤ |(bernoulli 6 : ℝ)| / (120 * x ^ 4) := by gcongr; linarith

private lemma abs_log_barnesG_add_one_sub_const_le {x : ℝ} (hx : 2 ≤ x) :
    |Real.log (barnesG (x + 1)) -
        (x ^ 2 / 2 * Real.log x - 3 / 4 * x ^ 2 + Real.log (2 * Real.pi) / 2 * x -
          1 / 12 * Real.log x + barnesGAsympConst - 1 / (240 * x ^ 2))| ≤
      (1 / 3 + |(bernoulli 6 : ℝ)| / 24) / x ^ 4 := by
  have hx0 : 0 < x := by linarith
  have hx1_ne : x + 1 ≠ 0 := by positivity
  have hu_le : |1 / x| ≤ 1 / 2 := by
    rw [abs_of_pos (one_div_pos.mpr hx0), one_div_le hx0 (by norm_num)]; norm_num; exact hx
  have hlog_eq : Real.log (x + 1) - Real.log x = Real.log (1 + 1 / x) := by
    rw [← Real.log_div (by positivity) hx0.ne',
      show (x + 1) / x = 1 + 1 / x by field_simp [hx0.ne']]
  have hp1 : |x ^ 2 / 2 * (Real.log (x + 1) - Real.log x) -
      (x / 2 - 1 / 4 + 1 / (6 * x) - 1 / (8 * x ^ 2) + 1 / (10 * x ^ 3))| ≤ 1 / (6 * x ^ 4) := by
    have hL' : |Real.log (1 + 1 / x) - (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 -
        (1 / x) ^ 4 / 4 + (1 / x) ^ 5 / 5)| ≤ 2 * |1 / x| ^ 6 / 6 := by
      rw [show 1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - (1 / x) ^ 4 / 4 + (1 / x) ^ 5 / 5 =
          ∑ k ∈ Finset.range 5, (-1 : ℝ) ^ k * (1 / x) ^ (k + 1) / ((k : ℝ) + 1) by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num; ring]
      exact (abs_log_one_add_sub_poly_le 5 hu_le).trans_eq (by norm_num)
    rw [hlog_eq, show x ^ 2 / 2 * Real.log (1 + 1 / x) -
        (x / 2 - 1 / 4 + 1 / (6 * x) - 1 / (8 * x ^ 2) + 1 / (10 * x ^ 3)) =
        x ^ 2 / 2 * (Real.log (1 + 1 / x) - (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 -
          (1 / x) ^ 4 / 4 + (1 / x) ^ 5 / 5)) by field_simp [hx0.ne']; ring,
      abs_mul, abs_of_nonneg (by positivity)]
    calc x ^ 2 / 2 * |Real.log (1 + 1 / x) - (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 -
          (1 / x) ^ 4 / 4 + (1 / x) ^ 5 / 5)|
        ≤ x ^ 2 / 2 * (2 * |1 / x| ^ 6 / 6) := mul_le_mul_of_nonneg_left hL' (by positivity)
      _ = 1 / (6 * x ^ 4) := by
          rw [abs_of_pos (one_div_pos.mpr hx0), one_div_pow]; field_simp [hx0.ne']
  have hp2a : |x * (binetMu (x + 1) - (1 / (12 * (x + 1)) - 1 / (360 * (x + 1) ^ 3)))| ≤
      |(bernoulli 6 : ℝ)| / (30 * x ^ 4) := by
    rw [abs_mul, abs_of_pos hx0]
    calc x * |binetMu (x + 1) - (1 / (12 * (x + 1)) - 1 / (360 * (x + 1) ^ 3))|
        ≤ x * (|(bernoulli 6 : ℝ)| / (30 * (x + 1) ^ 5)) :=
          mul_le_mul_of_nonneg_left (abs_binetMu_sub_two_terms_le (by linarith)) hx0.le
      _ ≤ x * (|(bernoulli 6 : ℝ)| / (30 * x ^ 5)) := by gcongr; linarith
      _ = |(bernoulli 6 : ℝ)| / (30 * x ^ 4) := by field_simp [hx0.ne']
  have hp2b : |x / (12 * (x + 1)) -
      (1 / 12 - 1 / (12 * x) + 1 / (12 * x ^ 2) - 1 / (12 * x ^ 3))| ≤ 1 / (12 * x ^ 4) := by
    rw [show x / (12 * (x + 1)) - (1 / 12 - 1 / (12 * x) + 1 / (12 * x ^ 2) - 1 / (12 * x ^ 3)) =
        1 / (12 * x ^ 3 * (x + 1)) by field_simp [hx0.ne', hx1_ne]; ring,
      abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith [pow_nonneg hx0.le 3])
  have hp2c : |-x / (360 * (x + 1) ^ 3) - (-1 / (360 * x ^ 2) + 3 / (360 * x ^ 3))| ≤
      1 / (30 * x ^ 4) := by
    rw [show -x / (360 * (x + 1) ^ 3) - (-1 / (360 * x ^ 2) + 3 / (360 * x ^ 3)) =
        -(6 * x ^ 2 + 8 * x + 3) / (360 * x ^ 3 * (x + 1) ^ 3) by
        field_simp [hx0.ne', hx1_ne]; ring,
      abs_div, abs_neg, abs_of_pos (by positivity : 0 < 6 * x ^ 2 + 8 * x + 3),
      abs_of_pos (by positivity : 0 < 360 * x ^ 3 * (x + 1) ^ 3)]
    have hnum : 6 * x ^ 2 + 8 * x + 3 ≤ 12 * x ^ 2 := by nlinarith
    have hden : 360 * x ^ 6 ≤ 360 * x ^ 3 * (x + 1) ^ 3 := by
      have : x ^ 3 ≤ (x + 1) ^ 3 := by gcongr; linarith
      nlinarith [pow_nonneg hx0.le 3]
    calc (6 * x ^ 2 + 8 * x + 3) / (360 * x ^ 3 * (x + 1) ^ 3)
        ≤ (12 * x ^ 2) / (360 * x ^ 6) := by gcongr
      _ = 1 / (30 * x ^ 4) := by field_simp [hx0.ne']; ring
  have hp3a : |-(1 / 12 : ℝ) * (Real.log (x + 1) - Real.log x) -
      (-1 / (12 * x) + 1 / (24 * x ^ 2) - 1 / (36 * x ^ 3))| ≤ 1 / (24 * x ^ 4) := by
    have hL' : |Real.log (1 + 1 / x) - (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3)| ≤
        2 * |1 / x| ^ 4 / 4 := by
      rw [show 1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 =
          ∑ k ∈ Finset.range 3, (-1 : ℝ) ^ k * (1 / x) ^ (k + 1) / ((k : ℝ) + 1) by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num; ring]
      exact (abs_log_one_add_sub_poly_le 3 hu_le).trans_eq (by norm_num)
    rw [hlog_eq, show -(1 / 12 : ℝ) * Real.log (1 + 1 / x) -
        (-1 / (12 * x) + 1 / (24 * x ^ 2) - 1 / (36 * x ^ 3)) =
        -(1 / 12 : ℝ) * (Real.log (1 + 1 / x) - (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3)) by
        field_simp [hx0.ne']; ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num)]
    calc (1 / 12 : ℝ) * |Real.log (1 + 1 / x) - (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3)|
        ≤ (1 / 12 : ℝ) * (2 * |1 / x| ^ 4 / 4) := mul_le_mul_of_nonneg_left hL' (by norm_num)
      _ = 1 / (24 * x ^ 4) := by
          rw [abs_of_pos (one_div_pos.mpr hx0), one_div_pow]; field_simp [hx0.ne']; ring
  have hp3b := abs_integral_binetMu_tail_sub_le hx0
  have hp3c : |-1 / (720 * (x + 1) ^ 2) - (-1 / (720 * x ^ 2) + 2 / (720 * x ^ 3))| ≤
      1 / (144 * x ^ 4) := by
    rw [show -1 / (720 * (x + 1) ^ 2) - (-1 / (720 * x ^ 2) + 2 / (720 * x ^ 3)) =
        -(3 * x + 2) / (720 * x ^ 3 * (x + 1) ^ 2) by field_simp [hx0.ne', hx1_ne]; ring,
      abs_div, abs_neg, abs_of_pos (by positivity : 0 < 3 * x + 2),
      abs_of_pos (by positivity : 0 < 720 * x ^ 3 * (x + 1) ^ 2)]
    have hnum : 3 * x + 2 ≤ 5 * x := by linarith
    have hden : 720 * x ^ 5 ≤ 720 * x ^ 3 * (x + 1) ^ 2 := by
      have : x ^ 2 ≤ (x + 1) ^ 2 := by gcongr; linarith
      nlinarith [pow_nonneg hx0.le 3]
    calc (3 * x + 2) / (720 * x ^ 3 * (x + 1) ^ 2)
        ≤ (5 * x) / (720 * x ^ 5) := by gcongr
      _ = 1 / (144 * x ^ 4) := by field_simp [hx0.ne']; ring
  have hcomb : Real.log (barnesG (x + 1)) -
      (x ^ 2 / 2 * Real.log x - 3 / 4 * x ^ 2 + Real.log (2 * Real.pi) / 2 * x -
        1 / 12 * Real.log x + barnesGAsympConst - 1 / (240 * x ^ 2)) =
      (x ^ 2 / 2 * (Real.log (x + 1) - Real.log x) -
        (x / 2 - 1 / 4 + 1 / (6 * x) - 1 / (8 * x ^ 2) + 1 / (10 * x ^ 3))) +
      x * (binetMu (x + 1) - (1 / (12 * (x + 1)) - 1 / (360 * (x + 1) ^ 3))) +
      (x / (12 * (x + 1)) - (1 / 12 - 1 / (12 * x) + 1 / (12 * x ^ 2) - 1 / (12 * x ^ 3))) +
      (-x / (360 * (x + 1) ^ 3) - (-1 / (360 * x ^ 2) + 3 / (360 * x ^ 3))) +
      (-(1 / 12 : ℝ) * (Real.log (x + 1) - Real.log x) -
        (-1 / (12 * x) + 1 / (24 * x ^ 2) - 1 / (36 * x ^ 3))) +
      ((∫ u in Ioi (x + 1), (binetMu u - 1 / (12 * u))) - (-1 / (720 * (x + 1) ^ 2))) +
      (-1 / (720 * (x + 1) ^ 2) - (-1 / (720 * x ^ 2) + 2 / (720 * x ^ 3))) := by
    rw [log_barnesG_add_one_eq_binetMu hx0.le, barnesGAsympConst]
    have hs := integral_binetMu_Ioc_split hx0
    linear_combination hs
  rw [hcomb]
  have hsum_le : 1 / (6 * x ^ 4) + |(bernoulli 6 : ℝ)| / (30 * x ^ 4) + 1 / (12 * x ^ 4) +
      1 / (30 * x ^ 4) + 1 / (24 * x ^ 4) + |(bernoulli 6 : ℝ)| / (120 * x ^ 4) +
      1 / (144 * x ^ 4) ≤ (1 / 3 + |(bernoulli 6 : ℝ)| / 24) / x ^ 4 := by
    rw [show 1 / (6 * x ^ 4) + |(bernoulli 6 : ℝ)| / (30 * x ^ 4) + 1 / (12 * x ^ 4) +
        1 / (30 * x ^ 4) + 1 / (24 * x ^ 4) + |(bernoulli 6 : ℝ)| / (120 * x ^ 4) +
        1 / (144 * x ^ 4) = (239 / 720 + |(bernoulli 6 : ℝ)| / 24) / x ^ 4 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hp1 hp2a)) hp2b))
      hp2c)) hp3a)) hp3b)) hp3c)
  exact htri.trans hsum_le

private lemma isBigO_log_barnesG_add_one_sub_const :
    (fun x : ℝ ↦ Real.log (barnesG (x + 1)) -
        (x ^ 2 / 2 * Real.log x - 3 / 4 * x ^ 2 + Real.log (2 * Real.pi) / 2 * x -
          1 / 12 * Real.log x + barnesGAsympConst - 1 / (240 * x ^ 2))) =O[atTop]
      fun x : ℝ ↦ x ^ (-4 : ℝ) := by
  refine IsBigO.of_bound (1 / 3 + |(bernoulli 6 : ℝ)| / 24) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
    Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv]
  exact abs_log_barnesG_add_one_sub_const_le hx

private lemma tendsto_log_barnesG_add_one_sub_const :
    Tendsto (fun x : ℝ ↦ Real.log (barnesG (x + 1)) -
        (x ^ 2 / 2 * Real.log x - 3 / 4 * x ^ 2 + Real.log (2 * Real.pi) / 2 * x -
          1 / 12 * Real.log x))
      atTop (𝓝 barnesGAsympConst) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (-4 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)
  have h1 := isBigO_log_barnesG_add_one_sub_const.trans_tendsto h0
  have h2 : Tendsto (fun x : ℝ ↦ -1 / (240 * x ^ 2)) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (-1 / 240 : ℝ))).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).congr fun x ↦ by ring
  have hadd := h1.add h2
  rw [add_zero] at hadd
  have hlim := hadd.add (tendsto_const_nhds (x := barnesGAsympConst))
  rw [zero_add] at hlim
  exact hlim.congr fun x ↦ by ring

private lemma prod_Gamma_two_mul_add_two (n : ℕ) :
    ∏ k ∈ Finset.range n, Gamma (2 * (k : ℝ) + 2) =
      (2 : ℝ) ^ (n ^ 2) * Real.pi ^ (-(n : ℝ) / 2) *
        (barnesG ((n : ℝ) + 1) * barnesG ((n : ℝ) + 3 / 2) / barnesG (3 / 2)) := by
  induction n with
  | zero =>
    simp [barnesG_one, div_self (barnesG_pos (by norm_num : (0 : ℝ) < 3 / 2)).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hdup := Gamma_mul_Gamma_add_half ((n : ℝ) + 1)
    rw [show 2 * ((n : ℝ) + 1) = 2 * (n : ℝ) + 2 by ring,
      show 1 - (2 * (n : ℝ) + 2) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
      show ((n : ℝ) + 1) + 1 / 2 = (n : ℝ) + 3 / 2 by ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow] at hdup
    have h2 : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
    have hG2 : Gamma (2 * (n : ℝ) + 2) =
        (2 : ℝ) ^ (2 * n + 1) * Real.pi ^ (-(1 / 2 : ℝ)) *
          Gamma ((n : ℝ) + 1) * Gamma ((n : ℝ) + 3 / 2) := by
      rw [Real.rpow_neg Real.pi_pos.le]
      have hpi : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      field_simp [h2, hpi] at hdup ⊢; linarith
    have hrec1 := barnesG_add_one (by positivity : (n : ℝ) + 1 ≠ 0)
    have hrec2 := barnesG_add_one (by positivity : (n : ℝ) + 3 / 2 ≠ 0)
    rw [show (n : ℝ) + 1 + 1 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at hrec1
    rw [show (n : ℝ) + 3 / 2 + 1 = ((n + 1 : ℕ) : ℝ) + 3 / 2 by push_cast; ring] at hrec2
    have hpow2 : (2 : ℝ) ^ ((n + 1) ^ 2) = (2 : ℝ) ^ (n ^ 2) * (2 : ℝ) ^ (2 * n + 1) := by
      rw [← pow_add, show n ^ 2 + (2 * n + 1) = (n + 1) ^ 2 by ring]
    have hpowpi : Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 2) =
        Real.pi ^ (-(n : ℝ) / 2) * Real.pi ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add Real.pi_pos]; congr 1; push_cast; ring
    have hG32 : barnesG (3 / 2) ≠ 0 := (barnesG_pos (by norm_num)).ne'
    rw [hG2, hpow2, hpowpi, hrec1, hrec2]; field_simp [hG32]

private lemma barnesG_two_mul_add_two (n : ℕ) :
    barnesG (2 * (n : ℝ) + 2) =
      (2 : ℝ) ^ n * (n.factorial : ℝ) *
        (∏ k ∈ Finset.range n, Gamma (2 * (k : ℝ) + 2)) ^ 2 := by
  induction n with
  | zero => simp [barnesG_two]
  | succ n ih =>
    have h1 := barnesG_add_one (by positivity : 2 * (n : ℝ) + 3 ≠ 0)
    have h2 := barnesG_add_one (by positivity : 2 * (n : ℝ) + 2 ≠ 0)
    have hgam : Gamma (2 * (n : ℝ) + 3) = (2 * (n : ℝ) + 2) * Gamma (2 * (n : ℝ) + 2) := by
      rw [show 2 * (n : ℝ) + 3 = (2 * (n : ℝ) + 2) + 1 by ring]
      exact Gamma_add_one (by positivity)
    rw [show 2 * ((n + 1 : ℕ) : ℝ) + 2 = (2 * (n : ℝ) + 3) + 1 by push_cast; ring, h1, hgam,
      show 2 * (n : ℝ) + 3 = (2 * (n : ℝ) + 2) + 1 by ring, h2,
      Finset.prod_range_succ, Nat.factorial_succ, pow_succ, ih]
    push_cast; ring

private lemma tendsto_nat_mul_log_add_sub {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.log ((n : ℝ) + a) - Real.log n)) atTop (𝓝 a) := by
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.log (1 + a / n) - a / n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop).const_mul (2 * a ^ 2))
    filter_upwards [eventually_ge_atTop (⌈2 * a⌉₊ + 1)] with n hn
    have hn1 : 2 * a ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hL := abs_log_one_add_sub_poly_le 1 (by
      rw [abs_of_pos (div_pos ha hn0), div_le_iff₀ hn0]; linarith)
    rw [Finset.sum_range_one] at hL; norm_num at hL
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn0]
    calc (n : ℝ) * |Real.log (1 + a / n) - a / n|
        ≤ (n : ℝ) * (a / n) ^ 2 := mul_le_mul_of_nonneg_left (hL.trans_eq (by ring)) hn0.le
      _ = a ^ 2 / n := by field_simp [hn0.ne']
      _ ≤ 2 * a ^ 2 * (1 / n) := by rw [mul_one_div]; gcongr; linarith [sq_nonneg a]
  have hlin : (fun n : ℕ ↦ (n : ℝ) * (Real.log ((n : ℝ) + a) - Real.log n)) =ᶠ[atTop]
      fun n : ℕ ↦ (n : ℝ) * (Real.log (1 + a / n) - a / n) + a := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.log_div (by positivity) hn0.ne',
      show ((n : ℝ) + a) / n = 1 + a / n by field_simp [hn0.ne']]
    field_simp [hn0.ne']; ring
  simpa only [zero_add] using (hlim.add tendsto_const_nhds).congr' hlin.symm

private lemma tendsto_nat_sq_mul_log_add_sub {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log ((n : ℝ) + a) - Real.log n - a / n))
      atTop (𝓝 (-a ^ 2 / 2)) := by
  have hlim : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 * (Real.log (1 + a / n) - (a / n - (a / n) ^ 2 / 2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop).const_mul (2 * a ^ 3 / 3))
    filter_upwards [eventually_ge_atTop (⌈2 * a⌉₊ + 1)] with n hn
    have hn1 : 2 * a ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hL' : |Real.log (1 + a / n) - (a / n - (a / n) ^ 2 / 2)| ≤ 2 * |a / n| ^ 3 / 3 := by
      rw [show a / n - (a / n) ^ 2 / 2 =
          ∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k * (a / n) ^ (k + 1) / ((k : ℝ) + 1) by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num; ring]
      exact (abs_log_one_add_sub_poly_le 2 (by
        rw [abs_of_pos (div_pos ha hn0), div_le_iff₀ hn0]; linarith)).trans_eq (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hn0 2)]
    rw [abs_of_pos (div_pos ha hn0)] at hL'
    calc (n : ℝ) ^ 2 * |Real.log (1 + a / n) - (a / n - (a / n) ^ 2 / 2)|
        ≤ (n : ℝ) ^ 2 * (2 * (a / n) ^ 3 / 3) := mul_le_mul_of_nonneg_left hL' (by positivity)
      _ = 2 * a ^ 3 / 3 * (1 / n) := by field_simp [hn0.ne']
  have hlin : (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log ((n : ℝ) + a) - Real.log n - a / n)) =ᶠ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log (1 + a / n) - (a / n - (a / n) ^ 2 / 2)) +
        (-a ^ 2 / 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.log_div (by positivity) hn0.ne',
      show ((n : ℝ) + a) / n = 1 + a / n by field_simp [hn0.ne']]
    field_simp [hn0.ne']; ring
  simpa only [zero_add] using (hlim.add tendsto_const_nhds).congr' hlin.symm

private lemma barnesGAsympConst_eq_zetaPrimeNegOne :
    barnesGAsympConst = zetaPrimeNegOne := by
  let S : ℝ → ℝ := fun x ↦
    x ^ 2 / 2 * Real.log x - 3 / 4 * x ^ 2 + Real.log (2 * Real.pi) / 2 * x - 1 / 12 * Real.log x
  have hG1 : Tendsto (fun n : ℕ ↦ Real.log (barnesG ((2 * n + 1 : ℝ) + 1)) - S (2 * n + 1))
      atTop (𝓝 barnesGAsympConst) :=
    tendsto_log_barnesG_add_one_sub_const.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
  have hG2 : Tendsto (fun n : ℕ ↦ Real.log (barnesG ((n : ℝ) + 1)) - S n)
      atTop (𝓝 barnesGAsympConst) :=
    tendsto_log_barnesG_add_one_sub_const.comp tendsto_natCast_atTop_atTop
  have hG3 : Tendsto (fun n : ℕ ↦ Real.log (barnesG (((n : ℝ) + 1 / 2) + 1)) - S (n + 1 / 2))
      atTop (𝓝 barnesGAsympConst) :=
    tendsto_log_barnesG_add_one_sub_const.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hFac := Stirling.tendsto_log_factorial_sub_stirling
  have h_id (n : ℕ) : Real.log (barnesG ((2 * n + 1 : ℝ) + 1)) =
      (2 * (n : ℝ) ^ 2 + n) * Real.log 2 - (n : ℝ) * Real.log Real.pi +
        Real.log (n.factorial : ℝ) + 2 * Real.log (barnesG ((n : ℝ) + 1)) +
        2 * Real.log (barnesG (((n : ℝ) + 1 / 2) + 1)) - 2 * Real.log (barnesG (3 / 2)) := by
    have hB := barnesG_two_mul_add_two n
    rw [prod_Gamma_two_mul_add_two n] at hB
    have hLHS : barnesG (2 * (n : ℝ) + 2) = barnesG ((2 * (n : ℝ) + 1) + 1) := by ring_nf
    have hpow2 : (2 : ℝ) ^ n * ((2 : ℝ) ^ (n ^ 2)) ^ 2 = (2 : ℝ) ^ (2 * n ^ 2 + n) := by
      rw [← pow_mul, ← pow_add, show n + n ^ 2 * 2 = 2 * n ^ 2 + n by ring]
    have hpowpi : (Real.pi ^ (-(n : ℝ) / 2)) ^ 2 = Real.pi ^ (-(n : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le]; congr 1; push_cast; ring
    have hRHS_eq : (2 : ℝ) ^ n * (n.factorial : ℝ) *
        ((2 : ℝ) ^ (n ^ 2) * Real.pi ^ (-(n : ℝ) / 2) *
          (barnesG ((n : ℝ) + 1) * barnesG ((n : ℝ) + 3 / 2) / barnesG (3 / 2))) ^ 2 =
        (2 : ℝ) ^ (2 * n ^ 2 + n) * Real.pi ^ (-(n : ℝ)) * (n.factorial : ℝ) *
          (barnesG ((n : ℝ) + 1)) ^ 2 * (barnesG (((n : ℝ) + 1 / 2) + 1)) ^ 2 /
          (barnesG (3 / 2)) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, show (n : ℝ) + 3 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring]
      calc _ = ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n ^ 2)) ^ 2) * (Real.pi ^ (-(n : ℝ) / 2)) ^ 2 *
          (n.factorial : ℝ) * (barnesG ((n : ℝ) + 1)) ^ 2 *
          (barnesG (((n : ℝ) + 1 / 2) + 1)) ^ 2 / (barnesG (3 / 2)) ^ 2 := by ring
        _ = _ := by rw [hpow2, hpowpi]
    rw [hLHS, hRHS_eq] at hB
    have hlog := congrArg Real.log hB
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hG2_pos : 0 < barnesG ((n : ℝ) + 1) := barnesG_pos (by positivity)
    have hG3_pos : 0 < barnesG (((n : ℝ) + 1 / 2) + 1) := barnesG_pos (by positivity)
    have hG32_pos : 0 < barnesG (3 / 2) := barnesG_pos (by norm_num)
    rw [Real.log_div (by positivity) (pow_pos hG32_pos 2).ne',
      Real.log_mul (by positivity) (pow_pos hG3_pos 2).ne',
      Real.log_mul (by positivity) (pow_pos hG2_pos 2).ne',
      Real.log_mul (by positivity) hfac_pos.ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos Real.pi_pos _).ne',
      Real.log_pow, Real.log_rpow Real.pi_pos, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith [hlog]
  have hlog_zero {a : ℝ} (ha : 0 < a) :
      Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + a) - Real.log n) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ Real.log ((n : ℝ) + a) - Real.log n) =ᶠ[atTop]
        fun n : ℕ ↦ ((n : ℝ) * (Real.log ((n : ℝ) + a) - Real.log n)) * (1 / n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp [hn0.ne']
    simpa only [mul_zero] using ((tendsto_nat_mul_log_add_sub ha).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop)).congr' heq.symm
  let D : ℕ → ℝ := fun n ↦
    S (2 * n + 1) -
      ((2 * (n : ℝ) ^ 2 + n) * Real.log 2 - (n : ℝ) * Real.log Real.pi +
        (((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) +
          Real.log (2 * Real.pi) / 2) +
        2 * S n + 2 * S (n + 1 / 2) - 2 * Real.log (barnesG (3 / 2)))
  have hD_lim : Tendsto D atTop (𝓝 (1 / 4 - 3 * glaisherKinkelinLog)) := by
    have hD_rew : ∀ᶠ n : ℕ in atTop,
        D n =
          (n : ℝ) ^ 2 * (Real.log ((n : ℝ) + 1 / 2) - Real.log n - (1 / 2) / n) +
          (n : ℝ) * (Real.log ((n : ℝ) + 1 / 2) - Real.log n) -
          (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) +
          1 / 3 * (Real.log ((n : ℝ) + 1 / 2) - Real.log n) -
          1 / 2 * (Real.log ((n : ℝ) + 1) - Real.log n) +
          (7 / 8 - 3 * glaisherKinkelinLog) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      dsimp only [D, S]
      rw [show (2 * (n : ℝ) + 1) = 2 * ((n : ℝ) + 1 / 2) by ring,
        Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) Real.pi_pos.ne', log_barnesG_three_halves]
      field_simp [hn0.ne']; ring
    have hlim := (((((tendsto_nat_sq_mul_log_add_sub (by norm_num : (0 : ℝ) < 1 / 2)).add
      (tendsto_nat_mul_log_add_sub (by norm_num : (0 : ℝ) < 1 / 2))).sub
      (tendsto_nat_mul_log_add_sub one_pos)).add
      ((hlog_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (1 / 3))).sub
      ((hlog_zero one_pos).const_mul (1 / 2))).add
      (tendsto_const_nhds (x := 7 / 8 - 3 * glaisherKinkelinLog))
    rw [show -(1 / 2 : ℝ) ^ 2 / 2 + 1 / 2 - 1 + 1 / 3 * 0 - 1 / 2 * 0 +
      (7 / 8 - 3 * glaisherKinkelinLog) = 1 / 4 - 3 * glaisherKinkelinLog by ring] at hlim
    exact hlim.congr' (hD_rew.mono fun _ h ↦ h.symm)
  have hcombine : Tendsto (fun n : ℕ ↦
      (Real.log (barnesG ((2 * n + 1 : ℝ) + 1)) - S (2 * n + 1)) -
      (Real.log (n.factorial : ℝ) - (((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) +
        Real.log (2 * Real.pi) / 2)) -
      2 * (Real.log (barnesG ((n : ℝ) + 1)) - S n) -
      2 * (Real.log (barnesG (((n : ℝ) + 1 / 2) + 1)) - S (n + 1 / 2)))
      atTop (𝓝 (barnesGAsympConst - 0 - 2 * barnesGAsympConst - 2 * barnesGAsympConst)) :=
    ((hG1.sub hFac).sub (hG2.const_mul 2)).sub (hG3.const_mul 2)
  have hnegD : (fun n : ℕ ↦
      (Real.log (barnesG ((2 * n + 1 : ℝ) + 1)) - S (2 * n + 1)) -
      (Real.log (n.factorial : ℝ) - (((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) +
        Real.log (2 * Real.pi) / 2)) -
      2 * (Real.log (barnesG ((n : ℝ) + 1)) - S n) -
      2 * (Real.log (barnesG (((n : ℝ) + 1 / 2) + 1)) - S (n + 1 / 2))) =
      fun n : ℕ ↦ -D n := by
    funext n; dsimp only [D]; linarith [h_id n]
  have heq_lim := tendsto_nhds_unique (hcombine.congr fun n ↦ congrFun hnegD n) hD_lim.neg
  rw [glaisherKinkelinLog_def] at heq_lim; linarith

/-! ### NIST 5.17.5 asymptotic expansion and shifted expansions -/

/-- **NIST 5.17.5 asymptotic expansion** of $\log G(z + 1)$ as $z \to +\infty$ down to $O(z^{-4})$:
$\log G(z + 1) = \frac{z^2}{2}\log z - \frac{3}{4}z^2 + \frac{\log(2\pi)}{2}z -
\frac{1}{12}\log z + \zeta'(-1) - \frac{1}{240 z^2} + O(z^{-4})$. -/
theorem isBigO_log_barnesG_add_one_sub :
    (fun z : ℝ ↦ Real.log (barnesG (z + 1)) -
        (z ^ 2 / 2 * Real.log z - 3 / 4 * z ^ 2 + Real.log (2 * Real.pi) / 2 * z -
          1 / 12 * Real.log z + zetaPrimeNegOne - 1 / (240 * z ^ 2))) =O[atTop]
      fun z : ℝ ↦ z ^ (-4 : ℝ) := by
  simpa only [barnesGAsympConst_eq_zetaPrimeNegOne] using isBigO_log_barnesG_add_one_sub_const

/-- Convergence of the constant-order remainder of $\log G(z + 1)$ to $0$ as $z \to +\infty$. -/
theorem tendsto_log_barnesG_add_one_sub :
    Tendsto (fun z : ℝ ↦ Real.log (barnesG (z + 1)) -
        (z ^ 2 / 2 * Real.log z - 3 / 4 * z ^ 2 + Real.log (2 * Real.pi) / 2 * z -
          1 / 12 * Real.log z + zetaPrimeNegOne))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun z : ℝ ↦ z ^ (-4 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)
  have h1 := isBigO_log_barnesG_add_one_sub.trans_tendsto h0
  have h2 : Tendsto (fun z : ℝ ↦ -1 / (240 * z ^ 2)) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (-1 / 240 : ℝ))).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).congr fun z ↦ by ring
  have hadd := h1.add h2
  rw [add_zero] at hadd
  exact hadd.congr fun z ↦ by ring

/-- Euler–Maclaurin/Stirling limit defining $\zeta'(-1)$ from the superfactorial sum
$\sum_{k=0}^{n-1} \log(k!)$. -/
theorem tendsto_sum_log_factorial_sub :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (k.factorial : ℝ)) -
        ((n : ℝ) ^ 2 / 2 * Real.log n - 3 / 4 * (n : ℝ) ^ 2 +
          Real.log (2 * Real.pi) / 2 * n - 1 / 12 * Real.log n))
      atTop (𝓝 zetaPrimeNegOne) := by
  have hcomp := tendsto_log_barnesG_add_one_sub_const.comp tendsto_natCast_atTop_atTop
  rw [barnesGAsympConst_eq_zetaPrimeNegOne] at hcomp
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [barnesG_nat_add_one n, Real.log_prod fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- Shifted NIST 5.17.5 asymptotic expansion of $\log G(z + a + 1)$ as $z \to +\infty$ with error
$O(z^{-1})$ for any fixed $a \in \mathbb{R}$. -/
theorem isBigO_log_barnesG_add_one_add_sub (a : ℝ) :
    (fun z : ℝ ↦ Real.log (barnesG (z + a + 1)) -
        (z ^ 2 / 2 * Real.log z - 3 / 4 * z ^ 2 +
          (a * Real.log z - a + Real.log (2 * Real.pi) / 2) * z +
          (a ^ 2 / 2 - 1 / 12) * Real.log z + (zetaPrimeNegOne + a * Real.log (2 * Real.pi) / 2)))
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  let C0 : ℝ := 1 / 3 + |(bernoulli 6 : ℝ)| / 24
  let C : ℝ := 16 * C0 + 1 + 4 * |a| ^ 3 / 3 + |a| ^ 4 / 16 + |a| / 6
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max 4 (2 * |a| + 2))] with z hz
  have hz4 : 4 ≤ z := (le_max_left _ _).trans hz
  have hza_ge : 2 * |a| + 2 ≤ z := (le_max_right _ _).trans hz
  have hz0 : 0 < z := by linarith
  have hu : 2 ≤ z + a := by linarith [neg_le_abs a]
  have hu0 : 0 < z + a := by linarith
  have hhalf_z : z / 2 ≤ z + a := by linarith [neg_le_abs a]
  have h2z : z + a ≤ 2 * z := by linarith [le_abs_self a]
  have hau : |a / z| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hz0, div_le_iff₀ hz0]; linarith
  have hlog_div : Real.log (z + a) - Real.log z = Real.log (1 + a / z) := by
    rw [← Real.log_div hu0.ne' hz0.ne', show (z + a) / z = 1 + a / z by field_simp [hz0.ne']]
  have hbase : |Real.log (barnesG (z + a + 1)) -
      ((z + a) ^ 2 / 2 * Real.log (z + a) - 3 / 4 * (z + a) ^ 2 +
        Real.log (2 * Real.pi) / 2 * (z + a) - 1 / 12 * Real.log (z + a) +
        zetaPrimeNegOne - 1 / (240 * (z + a) ^ 2))| ≤ 16 * C0 / z := by
    have h0 := abs_log_barnesG_add_one_sub_const_le hu
    rw [barnesGAsympConst_eq_zetaPrimeNegOne] at h0
    refine h0.trans ?_
    have hpow : (z / 2) ^ 4 ≤ (z + a) ^ 4 := by gcongr
    have hz2 : z ≤ z ^ 2 := by nlinarith
    have hz3 : z ^ 2 ≤ z ^ 3 := by nlinarith
    have hpow1 : z ≤ z ^ 4 := by nlinarith
    calc C0 / (z + a) ^ 4 ≤ C0 / (z / 2) ^ 4 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = 16 * C0 / z ^ 4 := by ring
      _ ≤ 16 * C0 / z := div_le_div_of_nonneg_left (by positivity) hz0 hpow1
  have hinv2 : |-(1 / (240 * (z + a) ^ 2))| ≤ 1 / z := by
    rw [abs_neg, abs_of_pos (by positivity)]
    exact (one_div_le_one_div_of_le hz0 (by nlinarith)).trans_eq (by ring)
  have hquad : |(z + a) ^ 2 / 2 * (Real.log (z + a) - Real.log z) -
      (a / 2 * z + 3 / 4 * a ^ 2)| ≤ (4 * |a| ^ 3 / 3 + |a| ^ 4 / 16) / z := by
    have hL' : |Real.log (1 + a / z) - (a / z - (a / z) ^ 2 / 2)| ≤ 2 * |a / z| ^ 3 / 3 := by
      rw [show a / z - (a / z) ^ 2 / 2 =
          ∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k * (a / z) ^ (k + 1) / ((k : ℝ) + 1) by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num; ring]
      exact (abs_log_one_add_sub_poly_le 2 hau).trans_eq (by norm_num)
    have h1 : |(z + a) ^ 2 / 2 * (Real.log (1 + a / z) - (a / z - (a / z) ^ 2 / 2))| ≤
        (4 * |a| ^ 3 / 3) / z := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (z + a) ^ 2 / 2 * |Real.log (1 + a / z) - (a / z - (a / z) ^ 2 / 2)|
          ≤ (2 * z ^ 2) * (2 * |a / z| ^ 3 / 3) :=
            mul_le_mul (by nlinarith) hL' (abs_nonneg _) (by positivity)
        _ = (4 * |a| ^ 3 / 3) / z := by
            rw [abs_div, abs_of_pos hz0, div_pow]; field_simp [hz0.ne']; ring
    have h2 : |(z + a) ^ 2 / 2 * (a / z - (a / z) ^ 2 / 2) - (a / 2 * z + 3 / 4 * a ^ 2)| ≤
        (|a| ^ 4 / 16) / z := by
      rw [show (z + a) ^ 2 / 2 * (a / z - (a / z) ^ 2 / 2) - (a / 2 * z + 3 / 4 * a ^ 2) =
          -(a ^ 4 / (4 * z ^ 2)) by field_simp [hz0.ne']; ring,
        abs_neg, abs_div, abs_pow, abs_of_pos (by positivity : 0 < 4 * z ^ 2),
        show (|a| ^ 4 / 16) / z = |a| ^ 4 / (16 * z) by ring]
      exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg a) 4)
        (by positivity : (0 : ℝ) < 16 * z) (by nlinarith)
    rw [hlog_div, show (z + a) ^ 2 / 2 * Real.log (1 + a / z) - (a / 2 * z + 3 / 4 * a ^ 2) =
        (z + a) ^ 2 / 2 * (Real.log (1 + a / z) - (a / z - (a / z) ^ 2 / 2)) +
        ((z + a) ^ 2 / 2 * (a / z - (a / z) ^ 2 / 2) - (a / 2 * z + 3 / 4 * a ^ 2)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hlin : |-(1 / 12 : ℝ) * (Real.log (z + a) - Real.log z)| ≤ (|a| / 6) / z := by
    have hL := abs_log_one_add_sub_poly_le 0 hau
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, zero_add,
      pow_one, div_one] at hL
    rw [hlog_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
    calc (1 / 12 : ℝ) * |Real.log (1 + a / z)| ≤ (1 / 12 : ℝ) * (2 * |a / z|) :=
          mul_le_mul_of_nonneg_left hL (by norm_num)
      _ = (|a| / 6) / z := by rw [abs_div, abs_of_pos hz0]; ring
  have hdiff : Real.log (barnesG (z + a + 1)) -
      (z ^ 2 / 2 * Real.log z - 3 / 4 * z ^ 2 +
        (a * Real.log z - a + Real.log (2 * Real.pi) / 2) * z +
        (a ^ 2 / 2 - 1 / 12) * Real.log z + (zetaPrimeNegOne + a * Real.log (2 * Real.pi) / 2)) =
      (Real.log (barnesG (z + a + 1)) -
        ((z + a) ^ 2 / 2 * Real.log (z + a) - 3 / 4 * (z + a) ^ 2 +
          Real.log (2 * Real.pi) / 2 * (z + a) - 1 / 12 * Real.log (z + a) +
          zetaPrimeNegOne - 1 / (240 * (z + a) ^ 2))) +
      (-(1 / (240 * (z + a) ^ 2))) +
      ((z + a) ^ 2 / 2 * (Real.log (z + a) - Real.log z) - (a / 2 * z + 3 / 4 * a ^ 2)) +
      (-(1 / 12 : ℝ) * (Real.log (z + a) - Real.log z)) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz0), hdiff, ← div_eq_mul_inv]
  have hsum : 16 * C0 / z + 1 / z + (4 * |a| ^ 3 / 3 + |a| ^ 4 / 16) / z + (|a| / 6) / z =
      C / z := by dsimp only [C]; ring
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hbase hinv2)) hquad)) hlin)).trans_eq hsum

/-- Shifted NIST 5.17.5 asymptotic expansion of $\log G(z + a)$ as $z \to +\infty$ with error
$O(z^{-1})$ for any fixed $a \in \mathbb{R}$. -/
theorem isBigO_log_barnesG_add_sub (a : ℝ) :
    (fun z : ℝ ↦ Real.log (barnesG (z + a)) -
        (z ^ 2 / 2 * Real.log z - 3 / 4 * z ^ 2 +
          ((a - 1) * Real.log z - (a - 1) + Real.log (2 * Real.pi) / 2) * z +
          ((a - 1) ^ 2 / 2 - 1 / 12) * Real.log z +
          (zetaPrimeNegOne + (a - 1) * Real.log (2 * Real.pi) / 2)))
      =O[atTop] fun z : ℝ ↦ z⁻¹ := by
  simpa only [show ∀ z : ℝ, z + (a - 1) + 1 = z + a by intro z; ring] using
    isBigO_log_barnesG_add_one_add_sub (a - 1)

end Real
