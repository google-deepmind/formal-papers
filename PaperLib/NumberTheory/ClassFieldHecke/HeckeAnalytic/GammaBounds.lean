/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.Hadamard
public import PaperLib.NumberTheory.LSeries.Uncompleted
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.FiniteOrder

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.NumberTheory.LFunctions.GammaFactor.Order

/-!
# Digamma, Archimedean Gamma-Factor, and Order-One Growth Bounds

This module establishes the archimedean analytic estimates for completed `L`-functions
(`TauCeti.LFunctions.AnalyticLFunctionData`) with real gamma shifts in `{0, 1}` and complex
gamma shifts equal to `0`:

1. **Uniform digamma logarithmic bound**: `‖Γ'(z) / Γ(z)‖ ≤ C * log (‖z‖ + 3)` on
   `Re z ≥ 1 / 4` (and in particular on `Re z ≥ 1 / 2`), derived from the uniform sectorial
   digamma asymptotic `Complex.norm_digamma_sub_log_le_of_abs_arg_le`.
2. **Nonvanishing, zero order at `0`, and logarithmic derivative bounds for `d.gammaFactor`**:
   nonvanishing on `{s | 0 < s.re}` and `{s | -1 / 2 ≤ s.re ∧ s ≠ 0}`, order bound
   `analyticOrderNatAt d.invGammaFactor 0 ≤ d.degree`, and uniform logarithmic bounds for
   `‖logDeriv d.gammaFactor s‖` on `1 / 2 ≤ Re s ≤ 3` and on the vertical line `Re s = -1 / 2`.
3. **Logarithmic derivative decomposition** of `d.entireCompletion` into polar polynomial,
   conductor, archimedean gamma factor, and uncompleted `L`-function terms.
4. **Order-at-most-one upgrade**: `d.IsFiniteOrder` together with Stirling's formula, the
   functional equation, and Phragmén–Lindelöf strip convexity upgrades to
   `TauCeti.OrderLE d.entireCompletion 1`.

## Main results

* `TauCeti.LFunctions.norm_logDeriv_Gamma_le_of_quarter_le_re`,
  `TauCeti.LFunctions.norm_logDeriv_Gamma_le`: uniform digamma bounds.
* `TauCeti.LFunctions.gammaFactor_ne_zero_of_re_pos`,
  `TauCeti.LFunctions.gammaFactor_ne_zero_of_neg_half_le_re`,
  `TauCeti.LFunctions.analyticOrderNatAt_invGammaFactor_zero_le_degree`: pole-lattice
  nonvanishing and origin order bound.
* `TauCeti.LFunctions.logDeriv_gammaFactor_eq_sum`,
  `TauCeti.LFunctions.norm_logDeriv_gammaFactor_le`: archimedean logarithmic derivative bounds.
* `TauCeti.LFunctions.logDeriv_entireCompletion_eq_add_logDeriv_lFunction`: exact logarithmic
  derivative decomposition for `d.entireCompletion`.
* `TauCeti.LFunctions.orderLE_entireCompletion_one`: order-at-most-one bound for completed
  `L`-functions.
-/

public noncomputable section

open Complex ComplexConjugate Filter Metric Set Topology
open scoped BigOperators Real

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-! ### 1. Uniform Digamma and Logarithmic Derivative Bounds for `Γ` -/

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) he

private lemma log_norm_add_three_ge_one (z : ℂ) : (1 : ℝ) ≤ Real.log (‖z‖ + 3) :=
  one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith [norm_nonneg z]))

private lemma log_abs_add_three_ge_one (t : ℝ) : (1 : ℝ) ≤ Real.log (|t| + 3) :=
  one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))

private lemma log_two_pi_le_three : Real.log (2 * Real.pi) ≤ 3 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith
  rw [← Real.log_exp 3]
  exact Real.log_le_log (by positivity) (by linarith [Real.pi_lt_four])

private lemma abs_re_log_le_of_quarter_le_norm {z : ℂ} (hz : (1 / 4 : ℝ) ≤ ‖z‖) :
    |Real.log ‖z‖| ≤ 3 * Real.log (‖z‖ + 3) := by
  have h1 : (1 : ℝ) ≤ Real.log (‖z‖ + 3) := log_norm_add_three_ge_one z
  have hpos : (0 : ℝ) < ‖z‖ := by linarith
  rw [abs_le]
  constructor
  · have h4 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖z‖ := Real.log_le_log (by norm_num) hz
    have hlog4 : Real.log 4 ≤ 2 * Real.log 3 := by
      calc Real.log 4 ≤ Real.log ((3 : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 2 * Real.log 3 := by rw [Real.log_pow]; norm_num
    rw [one_div, Real.log_inv] at h4
    have h3 : Real.log 3 ≤ Real.log (‖z‖ + 3) :=
      Real.log_le_log (by norm_num) (by linarith [norm_nonneg z])
    linarith
  · have hup : Real.log ‖z‖ ≤ Real.log (‖z‖ + 3) := Real.log_le_log hpos (by linarith)
    linarith

private lemma norm_digamma_le_of_quarter_le_re {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ 26 * Real.log (‖z‖ + 3) := by
  have hz_norm : (1 / 4 : ℝ) ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hz_pos : 0 < ‖z‖ := by linarith
  have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hsect := Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg
  rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hsect
  have h5 : (1 + 4 : ℝ) / ‖z‖ ≤ 20 := by rw [div_le_iff₀ hz_pos]; linarith
  have hlog : ‖Complex.log z‖ ≤ 3 * Real.log (‖z‖ + 3) + Real.pi / 2 := by
    have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    rw [Complex.log_re, Complex.log_im] at htri
    have harg' : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
    linarith [abs_re_log_le_of_quarter_le_norm hz_norm]
  have hdig : ‖Complex.digamma z‖ ≤ ‖Complex.digamma z - Complex.log z‖ + ‖Complex.log z‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (Complex.digamma z - Complex.log z) (Complex.log z)
  have h1 : (1 : ℝ) ≤ Real.log (‖z‖ + 3) := log_norm_add_three_ge_one z
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  linarith

/-- Uniform digamma logarithmic bound on the half-plane `Re z ≥ 1 / 4`. -/
theorem norm_logDeriv_Gamma_le_of_quarter_le_re :
    ∃ C > (0 : ℝ), ∀ z : ℂ, 1 / 4 ≤ z.re →
      ‖deriv Complex.Gamma z / Complex.Gamma z‖ ≤ C * Real.log (‖z‖ + 3) := by
  refine ⟨26, by norm_num, fun z hz ↦ ?_⟩
  have hld : deriv Complex.Gamma z / Complex.Gamma z = Complex.digamma z := by
    rw [Complex.digamma_def, logDeriv_apply]
  rw [hld]
  exact norm_digamma_le_of_quarter_le_re hz

/-- Uniform digamma logarithmic bound on the half-plane `Re z ≥ 1 / 2`. -/
theorem norm_logDeriv_Gamma_le :
    ∃ C > (0 : ℝ), ∀ z : ℂ, 1 / 2 ≤ z.re →
      ‖deriv Complex.Gamma z / Complex.Gamma z‖ ≤ C * Real.log (‖z‖ + 3) := by
  obtain ⟨C, hC, hbound⟩ := norm_logDeriv_Gamma_le_of_quarter_le_re
  exact ⟨C, hC, fun z hz ↦ hbound z (by linarith)⟩

/-! ### 2. Pole-Lattice Nonvanishing and Origin Order of `d.gammaFactor` -/

/-- Under `gammaR ⊆ {0, 1}` and `gammaC ⊆ {0}`, `d.gammaFactor` has no poles on `Re s > 0`. -/
theorem gammaFactor_ne_zero_of_re_pos {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    {s : ℂ} (hs : 0 < s.re) : d.gammaFactor s ≠ 0 := by
  refine d.gammaFactor_ne_zero_of_forall_re_add_pos (fun μ hμ ↦ ?_) (fun ν hν ↦ ?_)
  · rcases hR μ hμ with rfl | rfl <;> simp <;> linarith
  · rw [hC ν hν]; simpa using hs

/-- Under `gammaR ⊆ {0, 1}` and `gammaC ⊆ {0}`, `d.gammaFactor` has no poles on
`-1 / 2 ≤ Re s` away from `s = 0`. -/
theorem gammaFactor_ne_zero_of_neg_half_le_re {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    {s : ℂ} (hlo : -1 / 2 ≤ s.re) (hs0 : s ≠ 0) : d.gammaFactor s ≠ 0 := by
  rw [Ne, d.gammaFactor_eq_zero_iff]
  rintro (⟨μ, hμ, n, hn⟩ | ⟨ν, hν, n, hn⟩)
  · rcases hR μ hμ with rfl | rfl
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp only [add_zero, Nat.cast_zero, mul_zero, neg_zero] at hn
        exact hs0 hn
      · have hre := congrArg Complex.re hn
        simp only [add_zero, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im,
          mul_zero, sub_zero] at hre
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
        linarith
    · have hre := congrArg Complex.re hn
      simp only [add_re, one_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im,
        mul_zero, sub_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [hC ν hν] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [add_zero, Nat.cast_zero, neg_zero] at hn
      exact hs0 hn
    · have hre := congrArg Complex.re hn
      simp only [add_zero, neg_re, natCast_re] at hre
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      linarith

/-- The zero order of `d.invGammaFactor` at `s = 0` is at most `d.degree`. -/
theorem analyticOrderNatAt_invGammaFactor_zero_le_degree (d : AnalyticLFunctionData) :
    analyticOrderNatAt d.invGammaFactor 0 ≤ d.degree := by
  classical
  have hc := d.analyticOrderAt_invGammaFactor_eq_count 0
  rw [analyticOrderNatAt, hc, ENat.toNat_natCast, d.degree_def]
  have h1 := Multiset.countP_le_card
    (p := fun μ : ℂ ↦ ∃ n : ℕ, (0 : ℂ) + μ = -(2 * (n : ℂ))) (s := d.gammaR)
  have h2 := Multiset.countP_le_card
    (p := fun ν : ℂ ↦ ∃ n : ℕ, (0 : ℂ) + ν = -(n : ℂ)) (s := d.gammaC)
  omega

/-! ### 3. Logarithmic Derivative Decomposition and Bounds for `d.gammaFactor` -/

private lemma differentiableAt_fun_multisetProd {α : Type*} (m : Multiset α) (f : α → ℂ → ℂ)
    (s : ℂ) (hdiff : ∀ a ∈ m, DifferentiableAt ℂ (f a) s) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (m.map fun a ↦ f a z).prod) s := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiableAt_const]
  | cons a m ih =>
    have hstep : (fun z : ℂ ↦ ((a ::ₘ m).map fun b ↦ f b z).prod) =
        fun z ↦ f a z * (m.map fun b ↦ f b z).prod := funext fun z ↦ by simp
    rw [hstep]
    exact (hdiff a (Multiset.mem_cons_self a m)).mul
      (ih fun b hb ↦ hdiff b (Multiset.mem_cons_of_mem hb))

private lemma logDeriv_fun_multisetProd {α : Type*} (m : Multiset α) (f : α → ℂ → ℂ) (s : ℂ)
    (hne : ∀ a ∈ m, f a s ≠ 0) (hdiff : ∀ a ∈ m, DifferentiableAt ℂ (f a) s) :
    logDeriv (fun z : ℂ ↦ (m.map fun a ↦ f a z).prod) s =
      (m.map fun a ↦ logDeriv (f a) s).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have hmul : (fun z : ℂ ↦ ((a ::ₘ m).map fun b ↦ f b z).prod) =
        fun z : ℂ ↦ f a z * (m.map fun b ↦ f b z).prod := funext fun z ↦ by simp
    have hm_ne : (m.map fun b ↦ f b s).prod ≠ 0 := by
      intro h0
      obtain ⟨b, hb, hbf⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
      exact hne b (Multiset.mem_cons_of_mem hb) hbf
    have hm_diff := differentiableAt_fun_multisetProd m f s
      fun b hb ↦ hdiff b (Multiset.mem_cons_of_mem hb)
    rw [hmul, logDeriv_fun_mul s (hne a (Multiset.mem_cons_self a m)) hm_ne
      (hdiff a (Multiset.mem_cons_self a m)) hm_diff,
      ih (fun b hb ↦ hne b (Multiset.mem_cons_of_mem hb))
        (fun b hb ↦ hdiff b (Multiset.mem_cons_of_mem hb)),
      Multiset.map_cons, Multiset.sum_cons]

/-- Away from its poles, `logDeriv d.gammaFactor s` is the multiset sum of the shifted real and
complex gamma logarithmic derivatives. -/
theorem logDeriv_gammaFactor_eq_sum {d : AnalyticLFunctionData} {s : ℂ}
    (hs : d.gammaFactor s ≠ 0) :
    logDeriv d.gammaFactor s =
      (d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum +
        (d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum := by
  have hR_ne : ∀ μ ∈ d.gammaR, Complex.Gammaℝ (s + μ) ≠ 0 := by
    intro μ hμ h0
    have hmem : (0 : ℂ) ∈ d.gammaR.map fun μ' ↦ Complex.Gammaℝ (s + μ') :=
      h0 ▸ Multiset.mem_map_of_mem (fun μ' ↦ Complex.Gammaℝ (s + μ')) hμ
    exact hs (by rw [d.gammaFactor_def, Multiset.prod_eq_zero hmem, zero_mul])
  have hC_ne : ∀ ν ∈ d.gammaC, Complex.Gammaℂ (s + ν) ≠ 0 := by
    intro ν hν h0
    have hmem : (0 : ℂ) ∈ d.gammaC.map fun ν' ↦ Complex.Gammaℂ (s + ν') :=
      h0 ▸ Multiset.mem_map_of_mem (fun ν' ↦ Complex.Gammaℂ (s + ν')) hν
    exact hs (by rw [d.gammaFactor_def, Multiset.prod_eq_zero hmem, mul_zero])
  have hR_prod_ne : (d.gammaR.map fun μ ↦ Complex.Gammaℝ (s + μ)).prod ≠ 0 := by
    rw [d.gammaFactor_def] at hs; exact left_ne_zero_of_mul hs
  have hC_prod_ne : (d.gammaC.map fun ν ↦ Complex.Gammaℂ (s + ν)).prod ≠ 0 := by
    rw [d.gammaFactor_def] at hs; exact right_ne_zero_of_mul hs
  have hR_diff_at (μ : ℂ) (hμ : μ ∈ d.gammaR) : DifferentiableAt ℂ Complex.Gammaℝ (s + μ) := by
    have h := (Complex.differentiable_Gammaℝ_inv.analyticAt (s + μ)).inv (inv_ne_zero (hR_ne μ hμ))
    rw [show (fun z ↦ (Complex.Gammaℝ z)⁻¹)⁻¹ = Complex.Gammaℝ from
      funext fun z ↦ inv_inv _] at h
    exact h.differentiableAt
  have hC_diff_at (ν : ℂ) (hν : ν ∈ d.gammaC) : DifferentiableAt ℂ Complex.Gammaℂ (s + ν) := by
    have h := (Complex.differentiable_Gammaℂ_inv.analyticAt (s + ν)).inv (inv_ne_zero (hC_ne ν hν))
    rw [show (fun z ↦ (Complex.Gammaℂ z)⁻¹)⁻¹ = Complex.Gammaℂ from
      funext fun z ↦ inv_inv _] at h
    exact h.differentiableAt
  have hR_diff : ∀ μ ∈ d.gammaR, DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gammaℝ (z + μ)) s :=
    fun μ hμ ↦ (hR_diff_at μ hμ).comp s (differentiableAt_id.add_const μ)
  have hC_diff : ∀ ν ∈ d.gammaC, DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gammaℂ (z + ν)) s :=
    fun ν hν ↦ (hC_diff_at ν hν).comp s (differentiableAt_id.add_const ν)
  have hR_prod_diff :=
    differentiableAt_fun_multisetProd d.gammaR (fun μ z ↦ Complex.Gammaℝ (z + μ)) s hR_diff
  have hC_prod_diff :=
    differentiableAt_fun_multisetProd d.gammaC (fun ν z ↦ Complex.Gammaℂ (z + ν)) s hC_diff
  have hgf : d.gammaFactor = fun z ↦
      (d.gammaR.map fun μ ↦ Complex.Gammaℝ (z + μ)).prod *
        (d.gammaC.map fun ν ↦ Complex.Gammaℂ (z + ν)).prod := funext d.gammaFactor_def
  rw [hgf, logDeriv_fun_mul s hR_prod_ne hC_prod_ne hR_prod_diff hC_prod_diff,
    logDeriv_fun_multisetProd d.gammaR _ s hR_ne hR_diff,
    logDeriv_fun_multisetProd d.gammaC _ s hC_ne hC_diff]
  congr 1
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun μ hμ ↦ ?_)
    simpa using logDeriv_fun_comp (f := Complex.Gammaℝ) (g := fun z : ℂ ↦ z + μ)
      (hR_diff_at μ hμ) (differentiableAt_id.add_const μ)
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun ν hν ↦ ?_)
    simpa using logDeriv_fun_comp (f := Complex.Gammaℂ) (g := fun z : ℂ ↦ z + ν)
      (hC_diff_at ν hν) (differentiableAt_id.add_const ν)

private lemma norm_multiset_sum_le {m : Multiset ℂ} {B : ℝ}
    (hm : ∀ x ∈ m, ‖x‖ ≤ B) : ‖m.sum‖ ≤ (m.card : ℝ) * B := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ B + (s.card : ℝ) * B :=
          add_le_add (hm a (Multiset.mem_cons_self a s))
            (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))
      _ = (s.card : ℝ) * B + B := add_comm _ _

private lemma norm_logDeriv_Gammaℝ_le_of_re {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 4) :
    ‖logDeriv Complex.Gammaℝ s‖ ≤ 60 * Real.log (|s.im| + 3) := by
  have hnonpole : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
      sub_zero] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.logDeriv_Gammaℝ hnonpole]
  have hdig : ‖Complex.digamma (s / 2)‖ ≤ 26 * Real.log (‖s / 2‖ + 3) :=
    norm_digamma_le_of_quarter_le_re (by simp; linarith)
  have hnorm_half : ‖s / 2‖ + 3 ≤ 2 * (|s.im| + 3) := by
    have htri := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at htri
    rw [norm_div, Complex.norm_two]
    linarith [abs_nonneg s.im]
  have hlog_cmp : Real.log (‖s / 2‖ + 3) ≤ 2 * Real.log (|s.im| + 3) := by
    have hle := Real.log_le_log (by positivity) hnorm_half
    rw [Real.log_mul (by norm_num) (by positivity)] at hle
    have h2 : Real.log 2 ≤ Real.log (|s.im| + 3) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
    linarith
  have hlogpi : |Real.log Real.pi| ≤ 3 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    have hle : Real.log Real.pi ≤ Real.log (2 * Real.pi) :=
      Real.log_le_log Real.pi_pos (by linarith [Real.pi_pos])
    linarith [log_two_pi_le_three]
  have h1t : (1 : ℝ) ≤ Real.log (|s.im| + 3) := log_abs_add_three_ge_one s.im
  calc ‖Complex.digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2‖
      ≤ ‖Complex.digamma (s / 2) / 2‖ + ‖(Real.log Real.pi : ℂ) / 2‖ := norm_sub_le _ _
    _ = ‖Complex.digamma (s / 2)‖ / 2 + |Real.log Real.pi| / 2 := by
        rw [norm_div, norm_div, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (26 * (2 * Real.log (|s.im| + 3))) / 2 + 3 / 2 := by linarith
    _ ≤ 60 * Real.log (|s.im| + 3) := by linarith

private lemma norm_logDeriv_Gammaℂ_le_of_re {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 4) :
    ‖logDeriv Complex.Gammaℂ s‖ ≤ 100 * Real.log (|s.im| + 3) := by
  have hnonpole : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.logDeriv_Gammaℂ hnonpole]
  have hdig : ‖Complex.digamma s‖ ≤ 26 * Real.log (‖s‖ + 3) :=
    norm_digamma_le_of_quarter_le_re (by linarith)
  have hnorm_s : ‖s‖ + 3 ≤ 3 * (|s.im| + 3) := by
    have htri := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at htri
    linarith [abs_nonneg s.im]
  have hlog_cmp : Real.log (‖s‖ + 3) ≤ 2 * Real.log (|s.im| + 3) := by
    have hle := Real.log_le_log (by positivity) hnorm_s
    rw [Real.log_mul (by norm_num) (by positivity)] at hle
    have h3 : Real.log 3 ≤ Real.log (|s.im| + 3) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
    linarith
  have hlog2pi : |Real.log (2 * Real.pi)| ≤ 3 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    exact log_two_pi_le_three
  have h1t : (1 : ℝ) ≤ Real.log (|s.im| + 3) := log_abs_add_three_ge_one s.im
  calc ‖Complex.digamma s - (Real.log (2 * Real.pi) : ℂ)‖
      ≤ ‖Complex.digamma s‖ + ‖(Real.log (2 * Real.pi) : ℂ)‖ := norm_sub_le _ _
    _ = ‖Complex.digamma s‖ + |Real.log (2 * Real.pi)| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 26 * (2 * Real.log (|s.im| + 3)) + 3 := by linarith
    _ ≤ 100 * Real.log (|s.im| + 3) := by linarith

private lemma norm_logDeriv_Gammaℝ_neg_half_add (t : ℝ) :
    ‖logDeriv Complex.Gammaℝ (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 70 * Real.log (|t| + 3) := by
  set s : ℂ := -1 / 2 + (t : ℂ) * Complex.I
  have hs_re : s.re = -1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hnonpole : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [hs_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
      sub_zero] at hre
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num at hre
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      linarith
  have hnonpole2 : ∀ n : ℕ, s + 2 ≠ -(2 * (n : ℂ)) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [add_re, hs_re, re_ofNat, neg_re, mul_re, im_ofNat, natCast_re, natCast_im,
      mul_zero, sub_zero] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hhalf_nonpole : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m hm ↦
    hnonpole m (by linear_combination 2 * hm)
  have hrec := Complex.digamma_apply_add_one (s / 2) hhalf_nonpole
  have hadd : s / 2 + 1 = (s + 2) / 2 := by ring
  rw [hadd] at hrec
  have hrel : logDeriv Complex.Gammaℝ s = logDeriv Complex.Gammaℝ (s + 2) - s⁻¹ := by
    rw [Complex.logDeriv_Gammaℝ hnonpole, Complex.logDeriv_Gammaℝ hnonpole2, hrec, inv_div]
    ring
  have hs_inv : ‖s⁻¹‖ ≤ 2 := by
    have hge : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hs_re] at this; norm_num at this; exact this
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hs2 := norm_logDeriv_Gammaℝ_le_of_re (s := s + 2)
    (by simp [hs_re]; norm_num) (by simp [hs_re]; norm_num)
  have hs2_im : (s + 2).im = t := by simp [hs_im]
  rw [hs2_im] at hs2
  have h1t : (1 : ℝ) ≤ Real.log (|t| + 3) := log_abs_add_three_ge_one t
  rw [hrel]
  calc ‖logDeriv Complex.Gammaℝ (s + 2) - s⁻¹‖
      ≤ ‖logDeriv Complex.Gammaℝ (s + 2)‖ + ‖s⁻¹‖ := norm_sub_le _ _
    _ ≤ 60 * Real.log (|t| + 3) + 2 := add_le_add hs2 hs_inv
    _ ≤ 70 * Real.log (|t| + 3) := by linarith

private lemma norm_logDeriv_Gammaℂ_neg_half_add (t : ℝ) :
    ‖logDeriv Complex.Gammaℂ (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 110 * Real.log (|t| + 3) := by
  set s : ℂ := -1 / 2 + (t : ℂ) * Complex.I
  have hs_re : s.re = -1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hnonpole : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [hs_re, neg_re, natCast_re] at hre
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num at hre
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      linarith
  have hnonpole1 : ∀ n : ℕ, s + 1 ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [add_re, hs_re, one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrec := Complex.digamma_apply_add_one s hnonpole
  have hrel : logDeriv Complex.Gammaℂ s = logDeriv Complex.Gammaℂ (s + 1) - s⁻¹ := by
    rw [Complex.logDeriv_Gammaℂ hnonpole, Complex.logDeriv_Gammaℂ hnonpole1, hrec]
    ring
  have hs_inv : ‖s⁻¹‖ ≤ 2 := by
    have hge : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hs_re] at this; norm_num at this; exact this
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hs1 := norm_logDeriv_Gammaℂ_le_of_re (s := s + 1)
    (by simp [hs_re]; norm_num) (by simp [hs_re]; norm_num)
  have hs1_im : (s + 1).im = t := by simp [hs_im]
  rw [hs1_im] at hs1
  have h1t : (1 : ℝ) ≤ Real.log (|t| + 3) := log_abs_add_three_ge_one t
  rw [hrel]
  calc ‖logDeriv Complex.Gammaℂ (s + 1) - s⁻¹‖
      ≤ ‖logDeriv Complex.Gammaℂ (s + 1)‖ + ‖s⁻¹‖ := norm_sub_le _ _
    _ ≤ 100 * Real.log (|t| + 3) + 2 := add_le_add hs1 hs_inv
    _ ≤ 110 * Real.log (|t| + 3) := by linarith

/-- Uniform logarithmic bound for `logDeriv d.gammaFactor` on `1 / 2 ≤ Re s ≤ 3` and on the
vertical line `Re s = -1 / 2`, for every `AnalyticLFunctionData` with real gamma shifts in
`{0, 1}` and complex gamma shifts equal to `0`. -/
theorem norm_logDeriv_gammaFactor_le :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData),
      (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) → (∀ ν ∈ d.gammaC, ν = 0) →
      (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
        ‖logDeriv d.gammaFactor s‖ ≤ C * (d.degree : ℝ) * Real.log (|s.im| + 3)) ∧
      (∀ t : ℝ,
        ‖logDeriv d.gammaFactor (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * (d.degree : ℝ) * Real.log (|t| + 3)) := by
  refine ⟨70, by norm_num, fun d hR hC ↦ ⟨fun s hlo hhi ↦ ?_, fun t ↦ ?_⟩⟩
  · have hne := gammaFactor_ne_zero_of_re_pos hR hC (by linarith)
    rw [logDeriv_gammaFactor_eq_sum hne]
    have hlog_nn : 0 ≤ Real.log (|s.im| + 3) := by linarith [log_abs_add_three_ge_one s.im]
    have hsumR : ‖(d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum‖ ≤
        (d.gammaR.card : ℝ) * (60 * Real.log (|s.im| + 3)) := by
      have h := norm_multiset_sum_le (m := d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ))
        (B := 60 * Real.log (|s.im| + 3)) fun x hx ↦ by
          obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
          rcases hR μ hμ with rfl | rfl
          · rw [add_zero]; exact norm_logDeriv_Gammaℝ_le_of_re hlo (by linarith)
          · have hb := norm_logDeriv_Gammaℝ_le_of_re (s := s + 1) (by simp; linarith)
              (by simp; linarith)
            simpa only [add_im, one_im, add_zero] using hb
      rwa [Multiset.card_map] at h
    have hsumC : ‖(d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum‖ ≤
        (d.gammaC.card : ℝ) * (100 * Real.log (|s.im| + 3)) := by
      have h := norm_multiset_sum_le (m := d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν))
        (B := 100 * Real.log (|s.im| + 3)) fun x hx ↦ by
          obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
          rw [hC ν hν, add_zero]
          exact norm_logDeriv_Gammaℂ_le_of_re hlo (by linarith)
      rwa [Multiset.card_map] at h
    have hdeg : (d.degree : ℝ) = (d.gammaR.card : ℝ) + 2 * (d.gammaC.card : ℝ) := by
      rw [d.degree_def]; push_cast; ring
    have htri := norm_add_le (d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum
      (d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum
    rw [hdeg]
    nlinarith [Nat.cast_nonneg (α := ℝ) d.gammaR.card, Nat.cast_nonneg (α := ℝ) d.gammaC.card]
  · set s : ℂ := -1 / 2 + (t : ℂ) * Complex.I
    have hs_re : s.re = -1 / 2 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hs0 : s ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; rw [hs_re, zero_re] at this; norm_num at this
    have hne := gammaFactor_ne_zero_of_neg_half_le_re hR hC (by linarith) hs0
    rw [logDeriv_gammaFactor_eq_sum hne]
    have hlog_nn : 0 ≤ Real.log (|t| + 3) := by linarith [log_abs_add_three_ge_one t]
    have hsumR : ‖(d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum‖ ≤
        (d.gammaR.card : ℝ) * (70 * Real.log (|t| + 3)) := by
      have h := norm_multiset_sum_le (m := d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ))
        (B := 70 * Real.log (|t| + 3)) fun x hx ↦ by
          obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
          rcases hR μ hμ with rfl | rfl
          · rw [add_zero]; exact norm_logDeriv_Gammaℝ_neg_half_add t
          · have hb := norm_logDeriv_Gammaℝ_le_of_re (s := s + 1)
              (by simp [hs_re]; norm_num) (by simp [hs_re]; norm_num)
            have him : (s + 1).im = t := by simp [hs_im]
            rw [him] at hb
            linarith
      rwa [Multiset.card_map] at h
    have hsumC : ‖(d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum‖ ≤
        (d.gammaC.card : ℝ) * (110 * Real.log (|t| + 3)) := by
      have h := norm_multiset_sum_le (m := d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν))
        (B := 110 * Real.log (|t| + 3)) fun x hx ↦ by
          obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
          rw [hC ν hν, add_zero]
          exact norm_logDeriv_Gammaℂ_neg_half_add t
      rwa [Multiset.card_map] at h
    have hdeg : (d.degree : ℝ) = (d.gammaR.card : ℝ) + 2 * (d.gammaC.card : ℝ) := by
      rw [d.degree_def]; push_cast; ring
    have htri := norm_add_le (d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum
      (d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum
    rw [hdeg]
    nlinarith [Nat.cast_nonneg (α := ℝ) d.gammaR.card, Nat.cast_nonneg (α := ℝ) d.gammaC.card]

/-! ### 4. Logarithmic Derivative Decomposition of `d.entireCompletion` -/

/-- Exact logarithmic-derivative decomposition of `d.entireCompletion` at any regular point where
neither `d.gammaFactor` nor `d.lFunction` vanishes. -/
theorem logDeriv_entireCompletion_eq_add_logDeriv_lFunction {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hp : d.polarOrder s = 0)
    (hγ : d.gammaFactor s ≠ 0) (hL : lFunction d s ≠ 0) :
    logDeriv d.entireCompletion s =
      (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)) +
        (Real.log (d.conductor : ℕ) : ℂ) / 2 +
        logDeriv d.gammaFactor s + logDeriv (lFunction d) s := by
  have hN0 : ((d.conductor : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.conductor.ne_zero
  have hpow_ne : ((d.conductor : ℕ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
  have hpoly_ne : d.polarPolynomial.eval s ≠ 0 := by
    rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not]
  have hpow_diff : DifferentiableAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2)) s :=
    (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hN0)).comp s
      (differentiableAt_id.div_const 2)
  have hγ_diff : DifferentiableAt ℂ d.gammaFactor s :=
    (d.analyticAt_gammaFactor hγ).differentiableAt
  have hL_diff : DifferentiableAt ℂ (lFunction d) s :=
    (HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hp).differentiableAt
  have hpoly_diff : DifferentiableAt ℂ (fun z : ℂ ↦ d.polarPolynomial.eval z) s :=
    (AnalyticOnNhd.eval_polynomial d.polarPolynomial s trivial).differentiableAt
  have hev_p : ∀ᶠ z in 𝓝 s, d.polarOrder z = 0 := by
    have hfin : (d.polarOrder.support : Set ℂ).Finite := d.polarOrder.support.finite_toSet
    have hopen : IsOpen ((d.polarOrder.support : Set ℂ)ᶜ) := hfin.isClosed.isOpen_compl
    have hmem : s ∈ (d.polarOrder.support : Set ℂ)ᶜ := by simp [hp]
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simpa using hz
  have hev_γ : ∀ᶠ z in 𝓝 s, d.gammaFactor z ≠ 0 :=
    (d.analyticAt_gammaFactor hγ).continuousAt.eventually_ne hγ
  have hev : d.entireCompletion =ᶠ[𝓝 s] fun z ↦
      d.polarPolynomial.eval z * (((d.conductor : ℕ) : ℂ) ^ (z / 2) *
        (d.gammaFactor z * lFunction d z)) := by
    filter_upwards [hev_p, hev_γ] with z hzp hzγ
    rw [hM.entireCompletion_eq hzp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hzp hzγ]
    ring
  have hld_eq : logDeriv d.entireCompletion s =
      logDeriv (fun z ↦ d.polarPolynomial.eval z * (((d.conductor : ℕ) : ℂ) ^ (z / 2) *
        (d.gammaFactor z * lFunction d z))) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hld_pow : logDeriv (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2)) s =
      (Real.log (d.conductor : ℕ) : ℂ) / 2 := by
    rw [logDeriv_fun_comp (f := fun w : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ w) (g := fun z ↦ z / 2)
      (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hN0))
      (differentiableAt_id.div_const 2), logDeriv_const_cpow hN0, deriv_div_const, deriv_id'',
      Complex.natCast_log]
    ring
  have hld_poly : logDeriv (fun z : ℂ ↦ d.polarPolynomial.eval z) s =
      ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p) := by
    have hpeq : (fun z : ℂ ↦ d.polarPolynomial.eval z) =
        fun z ↦ ∏ p ∈ d.polarOrder.support, (z - p) ^ d.polarOrder p :=
      funext d.polarPolynomial_eval
    rw [hpeq, logDeriv_fun_prod (fun p hp' ↦ pow_ne_zero _ (sub_ne_zero.mpr fun hsp ↦ by
        subst hsp; exact Finsupp.mem_support_iff.mp hp' hp))
      (fun p _ ↦ (differentiableAt_id.sub_const p).pow _)]
    refine Finset.sum_congr rfl fun p hp' ↦ ?_
    have hlin_diff : DifferentiableAt ℂ (fun z : ℂ ↦ z - p) s := differentiableAt_id.sub_const p
    have hpow := logDeriv_fun_pow (f := fun z : ℂ ↦ z - p) (x := s) (n := d.polarOrder p) hlin_diff
    have hlin : logDeriv (fun z : ℂ ↦ z - p) s = (s - p)⁻¹ := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    rw [hpow, hlin, div_eq_mul_inv]
  have h1 := logDeriv_fun_mul (f := fun z ↦ d.polarPolynomial.eval z)
    (g := fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2) * (d.gammaFactor z * lFunction d z))
    s hpoly_ne (mul_ne_zero hpow_ne (mul_ne_zero hγ hL)) hpoly_diff
    (hpow_diff.mul (hγ_diff.mul hL_diff))
  have h2 := logDeriv_fun_mul (f := fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2))
    (g := fun z ↦ d.gammaFactor z * lFunction d z)
    s hpow_ne (mul_ne_zero hγ hL) hpow_diff (hγ_diff.mul hL_diff)
  have h3 := logDeriv_fun_mul (f := d.gammaFactor) (g := lFunction d) s hγ hL hγ_diff hL_diff
  rw [hld_eq, h1, h2, h3, hld_poly, hld_pow]
  ring

/-! ### 5. Order-at-Most-One Upgrade via Stirling and Phragmén–Lindelöf -/

private lemma im_mul_arg_nonneg (z : ℂ) : 0 ≤ z.im * z.arg := by
  by_cases him : 0 ≤ z.im
  · exact mul_nonneg him (Complex.arg_nonneg_iff.mpr him)
  · push Not at him
    have harg : z.arg < 0 := by
      by_contra h
      push Not at h
      exact (not_le_of_gt him) (Complex.arg_nonneg_iff.mp h)
    exact mul_nonneg_of_nonpos_of_nonpos him.le harg.le

private lemma norm_Gamma_le_exp_mul_log {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖Complex.Gamma z‖ ≤ Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  have hz_norm : (1 / 2 : ℝ) ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hG0 : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hst := TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (by linarith) hz0
  have hre : (TauCeti.stirlingRemainder z).re ≤ 1 / (6 * ‖z‖) :=
    (Complex.re_le_norm _).trans hst.le
  rw [TauCeti.stirlingRemainder_re (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))] at hre
  have herr : 1 / (6 * ‖z‖) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hlog_upper : Real.log ‖Complex.Gamma z‖ ≤
      (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2 + 4 := by
    linarith
  have hterm1 : (z.re - 1 / 2) * Real.log ‖z‖ ≤ ‖z‖ * Real.log (2 + ‖z‖) := by
    have hre_le : z.re - 1 / 2 ≤ ‖z‖ := by linarith [Complex.re_le_norm z]
    by_cases h1 : 1 ≤ ‖z‖
    · calc (z.re - 1 / 2) * Real.log ‖z‖
          ≤ ‖z‖ * Real.log ‖z‖ := mul_le_mul_of_nonneg_right hre_le (Real.log_nonneg h1)
        _ ≤ ‖z‖ * Real.log (2 + ‖z‖) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (norm_nonneg z)
    · push Not at h1
      have hmul_nonpos : (z.re - 1 / 2) * Real.log ‖z‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) h1.le)
      have hmul_nonneg : 0 ≤ ‖z‖ * Real.log (2 + ‖z‖) :=
        mul_nonneg (norm_nonneg z) (Real.log_nonneg (by linarith [norm_nonneg z]))
      linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + ‖z‖) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [norm_nonneg z]))
  have hfinal : Real.log ‖Complex.Gamma z‖ ≤ 13 * (1 + ‖z‖) * Real.log (2 + ‖z‖) := by
    have him := im_mul_arg_nonneg z
    have hlog2pi : Real.log (2 * Real.pi) / 2 ≤ 2 := by linarith [log_two_pi_le_three]
    have h2 : Real.log ‖Complex.Gamma z‖ ≤ ‖z‖ * Real.log (2 + ‖z‖) + 6 := by linarith
    have h6 : 6 ≤ 12 * Real.log (2 + ‖z‖) := by linarith
    have h6' : 12 * Real.log (2 + ‖z‖) ≤ 12 * (1 + ‖z‖) * Real.log (2 + ‖z‖) := by
      have : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      nlinarith
    have hnz : ‖z‖ * Real.log (2 + ‖z‖) ≤ (1 + ‖z‖) * Real.log (2 + ‖z‖) := by nlinarith
    linarith
  rw [← Real.exp_log hG0]
  exact Real.exp_le_exp.mpr hfinal

private lemma norm_Gamma_le_pow_of_re_Icc {z : ℂ} (hlo : 1 / 2 ≤ z.re) (hhi : z.re ≤ 3) :
    ‖Complex.Gamma z‖ ≤ Real.exp 6 * (1 + ‖z‖) ^ 3 := by
  have hz_norm : (1 / 2 : ℝ) ≤ ‖z‖ := hlo.trans (Complex.re_le_norm z)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hG0 : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hst := TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (by linarith) hz0
  have hre : (TauCeti.stirlingRemainder z).re ≤ 1 / (6 * ‖z‖) :=
    (Complex.re_le_norm _).trans hst.le
  rw [TauCeti.stirlingRemainder_re (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))] at hre
  have herr : 1 / (6 * ‖z‖) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hlog_upper : Real.log ‖Complex.Gamma z‖ ≤
      (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2 + 4 := by
    linarith
  have hterm1 : (z.re - 1 / 2) * Real.log ‖z‖ ≤ 3 * Real.log (1 + ‖z‖) := by
    by_cases h1 : 1 ≤ ‖z‖
    · calc (z.re - 1 / 2) * Real.log ‖z‖
          ≤ 3 * Real.log ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg h1)
        _ ≤ 3 * Real.log (1 + ‖z‖) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by norm_num)
    · push Not at h1
      have hmul_nonpos : (z.re - 1 / 2) * Real.log ‖z‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) h1.le)
      have hmul_nonneg : 0 ≤ 3 * Real.log (1 + ‖z‖) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [norm_nonneg z]))
      linarith
  have him := im_mul_arg_nonneg z
  have hlog2pi : Real.log (2 * Real.pi) / 2 ≤ 2 := by linarith [log_two_pi_le_three]
  have hbound : Real.log ‖Complex.Gamma z‖ ≤ 6 + 3 * Real.log (1 + ‖z‖) := by linarith
  have hexp := Real.exp_le_exp.mpr hbound
  rw [Real.exp_log hG0, Real.exp_add, show 3 * Real.log (1 + ‖z‖) = Real.log ((1 + ‖z‖) ^ 3) by
    rw [Real.log_pow]; ring, Real.exp_log (by positivity)] at hexp
  exact hexp

private lemma norm_Gammaℝ_le_exp_mul_log {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.Gammaℝ z‖ ≤ Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hpi : Real.pi ^ (-z / 2).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have hG := norm_Gamma_le_exp_mul_log (z := z / 2) (by simp; linarith)
  have hhalf : ‖z / 2‖ ≤ ‖z‖ := by rw [norm_div, Complex.norm_two]; linarith [norm_nonneg z]
  have hlog_nn : 0 ≤ Real.log (2 + ‖z / 2‖) :=
    Real.log_nonneg (by linarith [norm_nonneg (z / 2)])
  have hmono : 13 * (1 + ‖z / 2‖) * Real.log (2 + ‖z / 2‖) ≤
      13 * (1 + ‖z‖) * Real.log (2 + ‖z‖) :=
    mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by linarith)) hlog_nn (by positivity)
  calc Real.pi ^ (-z / 2).re * ‖Complex.Gamma (z / 2)‖
      ≤ 1 * Real.exp (13 * (1 + ‖z / 2‖) * Real.log (2 + ‖z / 2‖)) :=
        mul_le_mul hpi hG (norm_nonneg _) zero_le_one
    _ ≤ Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
        rw [one_mul]; exact Real.exp_le_exp.mpr hmono

private lemma norm_Gammaℂ_le_exp_mul_log {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.Gammaℂ z‖ ≤ 2 * Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two]
  have h2pi_eq : ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h2pi_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have h2pi : (2 * Real.pi) ^ (-z).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have hG := norm_Gamma_le_exp_mul_log (z := z) (by linarith)
  calc 2 * (2 * Real.pi) ^ (-z).re * ‖Complex.Gamma z‖
      ≤ 2 * 1 * Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by gcongr
    _ = 2 * Real.exp (13 * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by ring

private lemma norm_Gammaℝ_le_pow_of_re_Icc {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 6) :
    ‖Complex.Gammaℝ z‖ ≤ Real.exp 6 * (1 + ‖z‖) ^ 3 := by
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hpi : Real.pi ^ (-z / 2).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have hG := norm_Gamma_le_pow_of_re_Icc (z := z / 2) (by simp; linarith) (by simp; linarith)
  have hhalf : ‖z / 2‖ ≤ ‖z‖ := by rw [norm_div, Complex.norm_two]; linarith [norm_nonneg z]
  calc Real.pi ^ (-z / 2).re * ‖Complex.Gamma (z / 2)‖
      ≤ 1 * (Real.exp 6 * (1 + ‖z / 2‖) ^ 3) := mul_le_mul hpi hG (norm_nonneg _) zero_le_one
    _ ≤ Real.exp 6 * (1 + ‖z‖) ^ 3 := by rw [one_mul]; gcongr

private lemma norm_Gammaℂ_le_pow_of_re_Icc {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 3) :
    ‖Complex.Gammaℂ z‖ ≤ 2 * Real.exp 6 * (1 + ‖z‖) ^ 3 := by
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two]
  have h2pi_eq : ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h2pi_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have h2pi : (2 * Real.pi) ^ (-z).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
  have hG := norm_Gamma_le_pow_of_re_Icc (z := z) (by linarith) hhi
  calc 2 * (2 * Real.pi) ^ (-z).re * ‖Complex.Gamma z‖
      ≤ 2 * 1 * (Real.exp 6 * (1 + ‖z‖) ^ 3) := by gcongr
    _ = 2 * Real.exp 6 * (1 + ‖z‖) ^ 3 := by ring

private lemma norm_multiset_prod_le {m : Multiset ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ x ∈ m, ‖x‖ ≤ B) : ‖m.prod‖ ≤ B ^ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hm a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)) (norm_nonneg _) hB

private lemma norm_polarPolynomial_eval_le (d : AnalyticLFunctionData) :
    ∃ C > (0 : ℝ), ∃ k : ℕ, ∀ s : ℂ, ‖d.polarPolynomial.eval s‖ ≤ C * (1 + ‖s‖) ^ k := by
  set D : ℝ := ∑ p ∈ d.polarOrder.support, (1 + ‖p‖)
  set k : ℕ := ∑ p ∈ d.polarOrder.support, d.polarOrder p
  refine ⟨max (1 + D) 1 ^ k, by positivity, k, fun s ↦ ?_⟩
  rw [d.polarPolynomial_eval, norm_prod]
  have hterm (p : ℂ) (hp : p ∈ d.polarOrder.support) :
      ‖(s - p) ^ d.polarOrder p‖ ≤ (max (1 + D) 1 * (1 + ‖s‖)) ^ d.polarOrder p := by
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have hpD : 1 + ‖p‖ ≤ D :=
      Finset.single_le_sum (fun q _ ↦ add_nonneg zero_le_one (norm_nonneg q)) hp
    have hsp : ‖s - p‖ ≤ ‖s‖ + ‖p‖ := norm_sub_le s p
    have h1D : 1 + ‖p‖ ≤ max (1 + D) 1 := le_trans (by linarith) (le_max_left _ _)
    have h1 : (1 : ℝ) ≤ max (1 + D) 1 := le_max_right _ _
    nlinarith [norm_nonneg s, norm_nonneg p]
  have hprod : ∏ p ∈ d.polarOrder.support, ‖(s - p) ^ d.polarOrder p‖ ≤
      ∏ p ∈ d.polarOrder.support, (max (1 + D) 1 * (1 + ‖s‖)) ^ d.polarOrder p := by
    gcongr with p hp
    exact hterm p hp
  calc ∏ p ∈ d.polarOrder.support, ‖(s - p) ^ d.polarOrder p‖
      ≤ ∏ p ∈ d.polarOrder.support, (max (1 + D) 1 * (1 + ‖s‖)) ^ d.polarOrder p := hprod
    _ = (max (1 + D) 1 * (1 + ‖s‖)) ^ k := by rw [Finset.prod_pow_eq_pow_sum]
    _ = max (1 + D) 1 ^ k * (1 + ‖s‖) ^ k := mul_pow _ _ _

private lemma norm_entireCompletion_le_exp_of_two_le_re {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hpole : ∀ s : ℂ, 2 ≤ s.re → d.polarOrder s = 0)
    (hL_bdd : ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖LSeries d.coeff s‖ ≤ M) :
    ∃ A₁ > (0 : ℝ), ∀ s : ℂ, 2 ≤ s.re →
      ‖d.entireCompletion s‖ ≤ Real.exp (A₁ * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  obtain ⟨M₀, hM₀⟩ := hL_bdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Cp, hCp, kp, hpoly⟩ := norm_polarPolynomial_eval_le d
  have hN1 : (1 : ℝ) ≤ (d.conductor : ℕ) := Nat.one_le_cast.mpr d.conductor.pos
  have hNpos : (0 : ℝ) < (d.conductor : ℕ) := by linarith
  have hlogN_nn : 0 ≤ Real.log (d.conductor : ℕ) := Real.log_nonneg hN1
  set B₀ : ℝ := max (Real.log Cp) 0 + max (Real.log M) 0 + (kp : ℝ) +
    Real.log (d.conductor : ℕ) + (d.gammaC.card : ℝ) * Real.log 2 +
    52 * ((d.gammaR.card : ℝ) + (d.gammaC.card : ℝ)) + 1
  refine ⟨4 * B₀, by positivity, fun s hs ↦ ?_⟩
  have hps := hpole s hs
  rw [hM.entireCompletion_eq hps, hD.completed_eq s (by linarith), norm_mul, norm_mul, norm_mul,
    ← mul_assoc, ← mul_assoc]
  have hL : ‖LSeries d.coeff s‖ ≤ M := (hM₀ s hs).trans (le_max_left _ _)
  have hpowN : ‖((d.conductor : ℕ) : ℂ) ^ (s / 2)‖ ≤
      Real.exp (Real.log (d.conductor : ℕ) * ‖s‖) := by
    rw [show ((d.conductor : ℕ) : ℂ) = (((d.conductor : ℕ) : ℝ) : ℂ) from rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Real.rpow_def_of_pos hNpos]
    refine Real.exp_le_exp.mpr ?_
    have hsre : (s / 2).re ≤ ‖s‖ := by simp; linarith [Complex.re_le_norm s]
    exact mul_le_mul_of_nonneg_left hsre hlogN_nn
  have hγR : ‖(d.gammaR.map fun μ ↦ Complex.Gammaℝ (s + μ)).prod‖ ≤
      Real.exp ((d.gammaR.card : ℝ) * (52 * (1 + ‖s‖) * Real.log (2 + ‖s‖))) := by
    have hfac : ∀ x ∈ d.gammaR.map fun μ ↦ Complex.Gammaℝ (s + μ),
        ‖x‖ ≤ Real.exp (52 * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
      intro x hx
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
      have hre : 1 ≤ (s + μ).re := by rcases hR μ hμ with rfl | rfl <;> simp <;> linarith
      have hnorm : ‖s + μ‖ ≤ ‖s‖ + 1 := by
        rcases hR μ hμ with rfl | rfl
        · simp
        · exact (norm_add_le s 1).trans (by simp)
      have h1 : 1 + ‖s + μ‖ ≤ 2 * (1 + ‖s‖) := by linarith [norm_nonneg s]
      have h2 : Real.log (2 + ‖s + μ‖) ≤ 2 * Real.log (2 + ‖s‖) := by
        have hle : 2 + ‖s + μ‖ ≤ 2 * (2 + ‖s‖) := by linarith [norm_nonneg s]
        have hlg := Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num) (by positivity)] at hlg
        have h2le : Real.log 2 ≤ Real.log (2 + ‖s‖) :=
          Real.log_le_log (by norm_num) (by linarith [norm_nonneg s])
        linarith
      refine (norm_Gammaℝ_le_exp_mul_log hre).trans (Real.exp_le_exp.mpr ?_)
      have hnn : 0 ≤ Real.log (2 + ‖s + μ‖) :=
        Real.log_nonneg (by linarith [norm_nonneg (s + μ)])
      calc 13 * (1 + ‖s + μ‖) * Real.log (2 + ‖s + μ‖)
          ≤ 13 * (2 * (1 + ‖s‖)) * (2 * Real.log (2 + ‖s‖)) :=
            mul_le_mul (by linarith) h2 hnn (by positivity)
        _ = 52 * (1 + ‖s‖) * Real.log (2 + ‖s‖) := by ring
    have hp := norm_multiset_prod_le (Real.exp_nonneg _) hfac
    rw [Multiset.card_map, ← Real.exp_natCast_mul] at hp
    exact hp
  have hγC : ‖(d.gammaC.map fun ν ↦ Complex.Gammaℂ (s + ν)).prod‖ ≤
      Real.exp ((d.gammaC.card : ℝ) * (Real.log 2 + 13 * (1 + ‖s‖) * Real.log (2 + ‖s‖))) := by
    have hfac : ∀ x ∈ d.gammaC.map fun ν ↦ Complex.Gammaℂ (s + ν),
        ‖x‖ ≤ Real.exp (Real.log 2 + 13 * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
      intro x hx
      obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
      rw [hC ν hν, add_zero, Real.exp_add, Real.exp_log (by norm_num)]
      exact norm_Gammaℂ_le_exp_mul_log (by linarith)
    have hp := norm_multiset_prod_le (Real.exp_nonneg _) hfac
    rw [Multiset.card_map, ← Real.exp_natCast_mul] at hp
    exact hp
  have hγ_norm : ‖d.gammaFactor s‖ ≤
      Real.exp (((d.gammaR.card : ℝ) * (52 * (1 + ‖s‖) * Real.log (2 + ‖s‖))) +
        ((d.gammaC.card : ℝ) * (Real.log 2 + 13 * (1 + ‖s‖) * Real.log (2 + ‖s‖)))) := by
    rw [d.gammaFactor_def, norm_mul, Real.exp_add]
    exact mul_le_mul hγR hγC (norm_nonneg _) (Real.exp_nonneg _)
  have hpoly_exp : ‖d.polarPolynomial.eval s‖ ≤
      Real.exp (Real.log Cp + (kp : ℝ) * Real.log (2 + ‖s‖)) := by
    calc ‖d.polarPolynomial.eval s‖ ≤ Cp * (1 + ‖s‖) ^ kp := hpoly s
      _ ≤ Cp * (2 + ‖s‖) ^ kp := by gcongr; linarith
      _ = Real.exp (Real.log Cp + (kp : ℝ) * Real.log (2 + ‖s‖)) := by
          rw [Real.exp_add, Real.exp_log hCp, ← Real.log_pow, Real.exp_log (by positivity)]
  have hM_exp : M = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
  have hprod_le : ‖d.polarPolynomial.eval s‖ * ‖((d.conductor : ℕ) : ℂ) ^ (s / 2)‖ *
      ‖d.gammaFactor s‖ * ‖LSeries d.coeff s‖ ≤
      Real.exp ((Real.log Cp + (kp : ℝ) * Real.log (2 + ‖s‖)) +
        Real.log (d.conductor : ℕ) * ‖s‖ +
        ((d.gammaR.card : ℝ) * (52 * (1 + ‖s‖) * Real.log (2 + ‖s‖)) +
          (d.gammaC.card : ℝ) * (Real.log 2 + 13 * (1 + ‖s‖) * Real.log (2 + ‖s‖))) +
        Real.log M) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, ← hM_exp]
    exact mul_le_mul (mul_le_mul (mul_le_mul hpoly_exp hpowN (norm_nonneg _) (Real.exp_nonneg _))
      hγ_norm (norm_nonneg _) (by positivity)) hL (norm_nonneg _) (by positivity)
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + ‖s‖) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [norm_nonneg s]))
  have h1ns : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  set U : ℝ := (1 + ‖s‖) * Real.log (2 + ‖s‖)
  have hU : (1 / 2 : ℝ) ≤ U := by dsimp only [U]; nlinarith
  have hU1 : Real.log (2 + ‖s‖) ≤ U := by dsimp only [U]; nlinarith
  have hU2 : ‖s‖ ≤ 2 * U := by dsimp only [U]; nlinarith [norm_nonneg s]
  have hCp_le : Real.log Cp ≤ max (Real.log Cp) 0 := le_max_left _ _
  have hM_le : Real.log M ≤ max (Real.log M) 0 := le_max_left _ _
  have hC1 : Real.log Cp + Real.log M + (d.gammaC.card : ℝ) * Real.log 2 ≤
      2 * (max (Real.log Cp) 0 + max (Real.log M) 0 + (d.gammaC.card : ℝ) * Real.log 2) * U := by
    have hnn : 0 ≤ max (Real.log Cp) 0 + max (Real.log M) 0 +
        (d.gammaC.card : ℝ) * Real.log 2 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
    nlinarith
  have hC2 : (kp : ℝ) * Real.log (2 + ‖s‖) ≤ (kp : ℝ) * U :=
    mul_le_mul_of_nonneg_left hU1 (Nat.cast_nonneg _)
  have hC3 : Real.log (d.conductor : ℕ) * ‖s‖ ≤ 2 * Real.log (d.conductor : ℕ) * U := by nlinarith
  have hC4 : (d.gammaR.card : ℝ) * (52 * U) + (d.gammaC.card : ℝ) * (13 * U) ≤
      52 * ((d.gammaR.card : ℝ) + (d.gammaC.card : ℝ)) * U := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d.gammaC.card]
  have hB₀_nn : 0 ≤ max (Real.log Cp) 0 + max (Real.log M) 0 + (kp : ℝ) +
      Real.log (d.conductor : ℕ) + (d.gammaC.card : ℝ) * Real.log 2 +
      52 * ((d.gammaR.card : ℝ) + (d.gammaC.card : ℝ)) := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
  have hrhs : 4 * B₀ * (1 + ‖s‖) * Real.log (2 + ‖s‖) = 4 * B₀ * U := by dsimp only [U]; ring
  rw [hrhs]
  dsimp only [B₀]
  nlinarith

private lemma norm_entireCompletion_le_pow_of_strip {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hFE : d.HasFunctionalEquation) (hFO : d.IsFiniteOrder)
    (hpole : ∀ s : ℂ, 2 ≤ s.re → d.polarOrder s = 0)
    (hL_bdd : ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖LSeries d.coeff s‖ ≤ M) :
    ∃ C₃ > (0 : ℝ), ∃ Kpow : ℕ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
      ‖d.entireCompletion s‖ ≤ C₃ * (5 + ‖s‖) ^ Kpow := by
  obtain ⟨M₀, hM₀⟩ := hL_bdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Cp, hCp, kp, hpoly⟩ := norm_polarPolynomial_eval_le d
  have hNpos : (0 : ℝ) < (d.conductor : ℕ) := Nat.cast_pos.mpr d.conductor.pos
  set Kpow : ℕ := kp + 3 * (d.gammaR.card + d.gammaC.card)
  have hedge2 : ∃ C₂ > (0 : ℝ), ∀ w : ℂ, w.re = 2 →
      ‖d.entireCompletion w‖ ≤ C₂ * (1 + ‖w‖) ^ Kpow := by
    set Cγ : ℝ := (Real.exp 6 * 2 ^ 3) ^ d.gammaR.card * (2 * Real.exp 6) ^ d.gammaC.card
    refine ⟨Cp * (d.conductor : ℕ) * Cγ * M, by positivity, fun w hw ↦ ?_⟩
    have hps := hpole w (by linarith)
    rw [hM.entireCompletion_eq hps, hD.completed_eq w (by linarith), norm_mul, norm_mul, norm_mul,
      ← mul_assoc, ← mul_assoc]
    have hpowN : ‖((d.conductor : ℕ) : ℂ) ^ (w / 2)‖ = (d.conductor : ℕ) := by
      rw [show ((d.conductor : ℕ) : ℂ) = (((d.conductor : ℕ) : ℝ) : ℂ) from rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
      simp [hw]
    have hγR : ‖(d.gammaR.map fun μ ↦ Complex.Gammaℝ (w + μ)).prod‖ ≤
        (Real.exp 6 * 2 ^ 3) ^ d.gammaR.card * (1 + ‖w‖) ^ (3 * d.gammaR.card) := by
      have hfac : ∀ x ∈ d.gammaR.map fun μ ↦ Complex.Gammaℝ (w + μ),
          ‖x‖ ≤ Real.exp 6 * 2 ^ 3 * (1 + ‖w‖) ^ 3 := by
        intro x hx
        obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
        have hre1 : 1 ≤ (w + μ).re := by rcases hR μ hμ with rfl | rfl <;> simp [hw]
        have hre6 : (w + μ).re ≤ 6 := by rcases hR μ hμ with rfl | rfl <;> simp [hw] <;> norm_num
        have hnorm : 1 + ‖w + μ‖ ≤ 2 * (1 + ‖w‖) := by
          rcases hR μ hμ with rfl | rfl
          · simp; linarith [norm_nonneg w]
          · have := norm_add_le w 1; simp only [norm_one] at this; linarith [norm_nonneg w]
        calc ‖Complex.Gammaℝ (w + μ)‖ ≤ Real.exp 6 * (1 + ‖w + μ‖) ^ 3 :=
              norm_Gammaℝ_le_pow_of_re_Icc hre1 hre6
          _ ≤ Real.exp 6 * (2 * (1 + ‖w‖)) ^ 3 := by gcongr
          _ = Real.exp 6 * 2 ^ 3 * (1 + ‖w‖) ^ 3 := by ring
      have hp := norm_multiset_prod_le (by positivity) hfac
      rw [Multiset.card_map, mul_pow, ← pow_mul] at hp
      exact hp
    have hγC : ‖(d.gammaC.map fun ν ↦ Complex.Gammaℂ (w + ν)).prod‖ ≤
        (2 * Real.exp 6) ^ d.gammaC.card * (1 + ‖w‖) ^ (3 * d.gammaC.card) := by
      have hfac : ∀ x ∈ d.gammaC.map fun ν ↦ Complex.Gammaℂ (w + ν),
          ‖x‖ ≤ 2 * Real.exp 6 * (1 + ‖w‖) ^ 3 := by
        intro x hx
        obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
        rw [hC ν hν, add_zero]
        exact norm_Gammaℂ_le_pow_of_re_Icc (by linarith) (by linarith)
      have hp := norm_multiset_prod_le (by positivity) hfac
      rw [Multiset.card_map, mul_pow, ← pow_mul] at hp
      exact hp
    have hγ_le : ‖d.gammaFactor w‖ ≤ Cγ * (1 + ‖w‖) ^ (3 * (d.gammaR.card + d.gammaC.card)) := by
      rw [d.gammaFactor_def, norm_mul]
      calc ‖(d.gammaR.map fun μ ↦ Complex.Gammaℝ (w + μ)).prod‖ *
            ‖(d.gammaC.map fun ν ↦ Complex.Gammaℂ (w + ν)).prod‖
          ≤ ((Real.exp 6 * 2 ^ 3) ^ d.gammaR.card * (1 + ‖w‖) ^ (3 * d.gammaR.card)) *
              ((2 * Real.exp 6) ^ d.gammaC.card * (1 + ‖w‖) ^ (3 * d.gammaC.card)) :=
            mul_le_mul hγR hγC (norm_nonneg _) (by positivity)
        _ = Cγ * (1 + ‖w‖) ^ (3 * (d.gammaR.card + d.gammaC.card)) := by
            dsimp only [Cγ]; rw [mul_add, pow_add]; ring
    have hL : ‖LSeries d.coeff w‖ ≤ M := (hM₀ w (by linarith)).trans (le_max_left _ _)
    calc ‖d.polarPolynomial.eval w‖ * ‖((d.conductor : ℕ) : ℂ) ^ (w / 2)‖ *
          ‖d.gammaFactor w‖ * ‖LSeries d.coeff w‖
        ≤ (Cp * (1 + ‖w‖) ^ kp) * (d.conductor : ℕ) *
            (Cγ * (1 + ‖w‖) ^ (3 * (d.gammaR.card + d.gammaC.card))) * M := by
          rw [hpowN]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hpoly w) (Nat.cast_nonneg _))
            hγ_le (norm_nonneg _) (by positivity)) hL (norm_nonneg _) (by positivity)
      _ = Cp * (d.conductor : ℕ) * Cγ * M * (1 + ‖w‖) ^ Kpow := by
          dsimp only [Kpow]; rw [pow_add]; ring
  obtain ⟨C₂, hC₂, hline2⟩ := hedge2
  have hsym_norm (s : ℂ) : ‖d.entireCompletion (1 - conj s)‖ = ‖d.entireCompletion s‖ := by
    rw [hFE.entireCompletion_one_sub_conj hM s, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, hFE.norm_rootNumber, one_mul, Complex.norm_conj]
  let g : ℂ → ℂ := fun z ↦ d.entireCompletion z / (z + 5) ^ Kpow
  have hadd5_ge (z : ℂ) (hz : -1 ≤ z.re) : (4 : ℝ) ≤ ‖z + 5‖ := by
    have hre : (4 : ℝ) ≤ (z + 5).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm _)
  have hadd5_ne (z : ℂ) (hz : -1 ≤ z.re) : z + 5 ≠ 0 :=
    norm_pos_iff.mp (by linarith [hadd5_ge z hz])
  have h1w_le (w : ℂ) (hw : -1 ≤ w.re) : 1 + ‖w‖ ≤ 3 * ‖w + 5‖ := by
    have hge := hadd5_ge w hw
    have htri : ‖w‖ ≤ ‖w + 5‖ + 5 := by
      simpa [add_sub_cancel_right] using norm_sub_le (w + 5) (5 : ℂ)
    linarith
  have hhd : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo (-1) 2) := by
    have hdiff : DifferentiableOn ℂ g (Complex.re ⁻¹' Icc (-1) 2) := fun z hz ↦
      ((hM.differentiable_entireCompletion z).div
        ((differentiableAt_id.add_const 5).pow Kpow)
        (pow_ne_zero Kpow (hadd5_ne z hz.1))).differentiableWithinAt
    have hcl : closure (Complex.re ⁻¹' Ioo (-1 : ℝ) 2) ⊆ Complex.re ⁻¹' Icc (-1) 2 :=
      (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
        (preimage_mono Ioo_subset_Icc_self)
    exact ⟨hdiff.mono (preimage_mono Ioo_subset_Icc_self), hdiff.continuousOn.mono hcl⟩
  obtain ⟨A₀, hA₀⟩ := TauCeti.isFiniteOrder_def.mp hFO
  have hgrowth : ∃ A B : ℝ, g =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-1) 2)]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    refine ⟨A₀ + 1, 1, ?_⟩
    have hbig : d.entireCompletion =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-1) 2)]
        (fun w ↦ Real.exp (1 * ‖w‖ ^ (A₀ + 1))) := by
      simpa only [one_mul] using (hA₀.isBigO (by linarith : A₀ < A₀ + 1)).mono inf_le_left
    refine Asymptotics.IsBigO.trans ?_ hbig
    refine Asymptotics.IsBigO.of_bound 1 ?_
    rw [Filter.eventually_inf_principal]
    refine Filter.Eventually.of_forall fun w hw ↦ ?_
    have hge1 : (1 : ℝ) ≤ ‖(w + 5) ^ Kpow‖ := by
      rw [norm_pow]; exact one_le_pow₀ (by linarith [hadd5_ge w hw.1.le])
    rw [one_mul]
    change ‖d.entireCompletion w / (w + 5) ^ Kpow‖ ≤ ‖d.entireCompletion w‖
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hge1
  set Bedge : ℝ := C₂ * 6 ^ Kpow
  have hline_neg1 : ∀ w : ℂ, w.re = -1 → ‖g w‖ ≤ Bedge := by
    intro w hw
    have h1w_re : (1 - conj w).re = 2 := by simp [hw]; norm_num
    have hnorm_ref : 1 + ‖1 - conj w‖ ≤ 2 * (1 + ‖w‖) := by
      have htri : ‖1 - conj w‖ ≤ 1 + ‖w‖ := by
        simpa [Complex.norm_conj] using norm_sub_le (1 : ℂ) (conj w)
      linarith [norm_nonneg w]
    have hgw : ‖d.entireCompletion w‖ ≤ C₂ * (2 * (1 + ‖w‖)) ^ Kpow := by
      rw [← hsym_norm w]
      exact (hline2 (1 - conj w) h1w_re).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hnorm_ref Kpow) hC₂.le)
    change ‖d.entireCompletion w / (w + 5) ^ Kpow‖ ≤ Bedge
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [hadd5_ge w (by linarith)]) Kpow)]
    calc ‖d.entireCompletion w‖ ≤ C₂ * (2 * (1 + ‖w‖)) ^ Kpow := hgw
      _ ≤ C₂ * (2 * (3 * ‖w + 5‖)) ^ Kpow := by gcongr; exact h1w_le w (by linarith)
      _ = Bedge * ‖w + 5‖ ^ Kpow := by
          dsimp only [Bedge]; rw [show 2 * (3 * ‖w + 5‖) = 6 * ‖w + 5‖ by ring, mul_pow]; ring
  have hline_pos2 : ∀ w : ℂ, w.re = 2 → ‖g w‖ ≤ Bedge := by
    intro w hw
    change ‖d.entireCompletion w / (w + 5) ^ Kpow‖ ≤ Bedge
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [hadd5_ge w (by linarith)]) Kpow)]
    calc ‖d.entireCompletion w‖ ≤ C₂ * (1 + ‖w‖) ^ Kpow := hline2 w hw
      _ ≤ C₂ * (6 * ‖w + 5‖) ^ Kpow := by
          gcongr; linarith [h1w_le w (by linarith), hadd5_ge w (by linarith)]
      _ = Bedge * ‖w + 5‖ ^ Kpow := by dsimp only [Bedge]; rw [mul_pow]; ring
  refine ⟨Bedge, by positivity, Kpow, fun s hlo hhi ↦ ?_⟩
  have hgb := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow
    (by norm_num : (-1 : ℝ) < 2) hhd hgrowth hline_neg1 hline_pos2 ⟨hlo, hhi⟩
  have hpos : 0 < ‖(s + 5) ^ Kpow‖ := by
    rw [norm_pow]; exact pow_pos (by linarith [hadd5_ge s hlo]) Kpow
  change ‖d.entireCompletion s / (s + 5) ^ Kpow‖ ≤ Bedge at hgb
  rw [norm_div, div_le_iff₀ hpos] at hgb
  calc ‖d.entireCompletion s‖ ≤ Bedge * ‖(s + 5) ^ Kpow‖ := hgb
    _ = Bedge * ‖s + 5‖ ^ Kpow := by rw [norm_pow]
    _ ≤ Bedge * (5 + ‖s‖) ^ Kpow := by
        gcongr
        simpa [add_comm] using norm_add_le s (5 : ℂ)

/-- **Order-at-most-one upgrade.** Any completed `L`-function record with real gamma shifts in
`{0, 1}`, complex gamma shifts equal to `0`, Dirichlet agreement with bounded `L`-series on
`Re s ≥ 2`, meromorphic continuation (regular on `Re s ≥ 2`), functional equation, and finite order
actually has `OrderLE d.entireCompletion 1`. -/
theorem orderLE_entireCompletion_one {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation)
    (hFE : d.HasFunctionalEquation) (hFO : d.IsFiniteOrder)
    (hpole : ∀ s : ℂ, 2 ≤ s.re → d.polarOrder s = 0)
    (hL_bdd : ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖LSeries d.coeff s‖ ≤ M) :
    TauCeti.OrderLE d.entireCompletion 1 := by
  obtain ⟨A₁, hA₁, hright⟩ :=
    norm_entireCompletion_le_exp_of_two_le_re hR hC hD hM hpole hL_bdd
  obtain ⟨C₃, hC₃, Kpow, hmid⟩ :=
    norm_entireCompletion_le_pow_of_strip hR hC hD hM hFE hFO hpole hL_bdd
  have hsym_norm (s : ℂ) : ‖d.entireCompletion (1 - conj s)‖ = ‖d.entireCompletion s‖ := by
    rw [hFE.entireCompletion_one_sub_conj hM s, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, hFE.norm_rootNumber, one_mul, Complex.norm_conj]
  set A_all : ℝ := 4 * A₁ + 2 * max (Real.log C₃) 0 + 3 * (Kpow : ℝ) + 1
  refine TauCeti.orderLE_one_of_norm_le_exp_mul_log (C := A_all) fun s ↦ ?_
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + ‖s‖) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [norm_nonneg s]))
  have h1ns : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  set U : ℝ := (1 + ‖s‖) * Real.log (2 + ‖s‖)
  have hU_ge : (1 / 2 : ℝ) ≤ U := by dsimp only [U]; nlinarith
  have hU_nn : 0 ≤ U := by linarith
  have hrhs_eq : A_all * (1 + ‖s‖) * Real.log (2 + ‖s‖) = A_all * U := by dsimp only [U]; ring
  rw [hrhs_eq]
  by_cases h2 : 2 ≤ s.re
  · refine (hright s h2).trans (Real.exp_le_exp.mpr ?_)
    have hA_le : A₁ ≤ A_all := by
      dsimp only [A_all]; linarith [le_max_right (Real.log C₃) 0, Nat.cast_nonneg (α := ℝ) Kpow]
    have : A₁ * (1 + ‖s‖) * Real.log (2 + ‖s‖) = A₁ * U := by dsimp only [U]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hA_le hU_nn
  · by_cases hm1 : s.re ≤ -1
    · have h1s : 2 ≤ (1 - conj s).re := by simp; linarith
      rw [← hsym_norm s]
      refine (hright (1 - conj s) h1s).trans (Real.exp_le_exp.mpr ?_)
      have hnorm : ‖1 - conj s‖ ≤ 1 + ‖s‖ := by
        simpa [Complex.norm_conj] using norm_sub_le (1 : ℂ) (conj s)
      have h1 : 1 + ‖1 - conj s‖ ≤ 2 * (1 + ‖s‖) := by linarith [norm_nonneg s]
      have hlg : Real.log (2 + ‖1 - conj s‖) ≤ 2 * Real.log (2 + ‖s‖) := by
        have hle : 2 + ‖1 - conj s‖ ≤ 2 * (2 + ‖s‖) := by linarith [norm_nonneg s]
        have h := Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num) (by positivity)] at h
        have h2le : Real.log 2 ≤ Real.log (2 + ‖s‖) :=
          Real.log_le_log (by norm_num) (by linarith [norm_nonneg s])
        linarith
      have hnn1 : 0 ≤ Real.log (2 + ‖1 - conj s‖) :=
        Real.log_nonneg (by linarith [norm_nonneg (1 - conj s)])
      have h4A : 4 * A₁ ≤ A_all := by
        dsimp only [A_all]; linarith [le_max_right (Real.log C₃) 0, Nat.cast_nonneg (α := ℝ) Kpow]
      calc A₁ * (1 + ‖1 - conj s‖) * Real.log (2 + ‖1 - conj s‖)
          ≤ A₁ * (2 * (1 + ‖s‖)) * (2 * Real.log (2 + ‖s‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hA₁.le) hlg hnn1 (by positivity)
        _ = 4 * A₁ * U := by dsimp only [U]; ring
        _ ≤ A_all * U := mul_le_mul_of_nonneg_right h4A hU_nn
    · push Not at h2 hm1
      refine (hmid s hm1.le h2.le).trans ?_
      have h5 : 5 + ‖s‖ ≤ 3 * (2 + ‖s‖) := by linarith [norm_nonneg s]
      have hlog5 : Real.log (5 + ‖s‖) ≤ 3 * Real.log (2 + ‖s‖) := by
        have h := Real.log_le_log (by positivity) h5
        rw [Real.log_mul (by norm_num) (by positivity)] at h
        have h3 : Real.log 3 ≤ 2 * Real.log (2 + ‖s‖) := by
          have h34 : Real.log 3 ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
            Real.log_le_log (by norm_num) (by norm_num)
          rw [Real.log_pow] at h34
          have h2le : Real.log 2 ≤ Real.log (2 + ‖s‖) :=
            Real.log_le_log (by norm_num) (by linarith [norm_nonneg s])
          norm_num at h34
          linarith
        linarith
      have hexp_mid : C₃ * (5 + ‖s‖) ^ Kpow =
          Real.exp (Real.log C₃ + (Kpow : ℝ) * Real.log (5 + ‖s‖)) := by
        rw [Real.exp_add, Real.exp_log hC₃, ← Real.log_pow, Real.exp_log (by positivity)]
      rw [hexp_mid]
      refine Real.exp_le_exp.mpr ?_
      have hlog_le_U : Real.log (2 + ‖s‖) ≤ U := by dsimp only [U]; nlinarith
      have hK_le : (Kpow : ℝ) * Real.log (5 + ‖s‖) ≤ 3 * (Kpow : ℝ) * U := by
        calc (Kpow : ℝ) * Real.log (5 + ‖s‖)
            ≤ (Kpow : ℝ) * (3 * Real.log (2 + ‖s‖)) :=
              mul_le_mul_of_nonneg_left hlog5 (Nat.cast_nonneg _)
          _ = 3 * (Kpow : ℝ) * Real.log (2 + ‖s‖) := by ring
          _ ≤ 3 * (Kpow : ℝ) * U := mul_le_mul_of_nonneg_left hlog_le_U (by positivity)
      have hC_le : Real.log C₃ ≤ 2 * max (Real.log C₃) 0 * U := by
        have hnn : 0 ≤ max (Real.log C₃) 0 := le_max_right _ _
        have hle1 : Real.log C₃ ≤ max (Real.log C₃) 0 := le_max_left _ _
        have hle2 : max (Real.log C₃) 0 ≤ 2 * max (Real.log C₃) 0 * U := by nlinarith
        linarith
      dsimp only [A_all]
      nlinarith

end TauCeti.LFunctions
