/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.LandauPositivity

import Mathlib.Algebra.Field.Shrink
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeMaster
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.SummatoryAsymptotic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Classical Zero-Free Region for Unitary Hecke L-Functions

This module proves the classical de la Vallée Poussin–Landau zero-free region for the global
analytic continuation `unitaryHeckeLFunctionC χ hχ` of any unitary Hecke character
`χ : HeckeCharacter K` (`χ.shift = 0`) over any number field `K : Type*`:

1. **Classical zero-free region** (`classical_zero_free_region_unitaryHeckeLFunctionC`):
   There exists an absolute constant `A > 0` such that for every number field `K` and every unitary
   Hecke character `χ : HeckeCharacter K`, there exists `A_{K,χ} ≥ 1` such that
   `unitaryHeckeLFunctionC χ hχ` has no zeros in
   `Re s ≥ 1 - A / ([K : ℚ] ^ 4 * log (A_{K,χ} * (|Im s| + 3)))` away from any pole
   `s = 1 - I * t` (when `χ = normPow K (I * t)`), except possibly a single simple real zero
   `σ ∈ [1 - A / ([K : ℚ] ^ 4 * log (A_{K,χ} * 3)), 1)` when `χ ^ 2 = 1`.
2. **Explicit conductor specialization for finite-order ray class characters**
   (`classical_zero_free_region_rayClassCharacter`): bridges `HeckeMaster.heckeTate_master_proof`
   to give `A_{K,χ} = |d_K| * N(f_χ)` with explicit degree dependence in the denominator.

## Main declarations

* `HeckeAnalytic.classical_zero_free_region_unitaryHeckeLFunctionC`
* `HeckeAnalytic.classical_zero_free_region_rayClassCharacter`

## Remarks

* **Real-zero interval**: For a general unitary Hecke character `χ`, uniqueness, simplicity, and
  the quadratic-character condition (`χ ^ 2 = 1`) for real zeros of `L_f(s, χ)` hold on the
  classical Hadamard–de la Vallée Poussin interval
  `[1 - A / ([K : ℚ] ^ 4 * log (A_{K,χ} * 3)), 1)` rather than on all of `[1 / 2, 1]`. At the
  central point `s = 1 / 2`, finite Hecke L-functions can vanish to higher order or vanish for
  non-quadratic characters (for example, algebraic Hecke characters attached to CM elliptic curves
  of rank `≥ 2`). Accordingly, `classical_zero_free_region_unitaryHeckeLFunctionC` and
  `classical_zero_free_region_rayClassCharacter` establish uniqueness, simplicity, and `χ ^ 2 = 1`
  on `[1 - A / ([K : ℚ] ^ 4 * log (A_{K,χ} * 3)), 1)`.
-/

public noncomputable section

open Complex ComplexConjugate Filter IsDedekindDomain Metric NumberField Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions Topology
open scoped BigOperators NumberField Real

namespace HeckeAnalytic

attribute [local instance] Classical.propDecidable

/-! ### 1. Degree-weighted logarithmic bounds -/

private lemma one_le_log_abs_add_three (t : ℝ) : 1 ≤ Real.log (|t| + 3) := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg t])

private lemma landau_log_le_finrank_pow_four (K : Type*) [Field K] [NumberField K]
    {B : ℝ} (hB1 : 1 ≤ B) {A_K : ℝ} (hBA : B ≤ A_K) {N : ℕ}
    (hN : N ≤ Module.finrank ℚ K + 2) (t : ℝ) :
    250 * Real.log (B * (|t| + 3) ^ N) ≤
      750 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_K * (|t| + 3))) := by
  have ht3 : (1 : ℝ) ≤ |t| + 3 := by linarith [abs_nonneg t]
  have hlog3 : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg ht3
  have hA1 : 1 ≤ A_K := hB1.trans hBA
  have hlogA : 0 ≤ Real.log A_K := Real.log_nonneg hA1
  have hlogB : Real.log B ≤ Real.log A_K := Real.log_le_log (by linarith) hBA
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hN_le : (N : ℝ) ≤ 3 * (Module.finrank ℚ K : ℝ) ^ 4 := by
    have h1 : (N : ℝ) ≤ (Module.finrank ℚ K : ℝ) + 2 := by exact_mod_cast hN
    have h2 : (Module.finrank ℚ K : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 :=
      le_self_pow₀ hd1 (by norm_num)
    have h3 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 := one_le_pow₀ hd1
    linarith
  have hd4 : (1 : ℝ) ≤ 3 * (Module.finrank ℚ K : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 := one_le_pow₀ hd1
    linarith
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow,
    Real.log_mul (by linarith) (by positivity)]
  have h1 : Real.log B + (N : ℝ) * Real.log (|t| + 3) ≤
      3 * (Module.finrank ℚ K : ℝ) ^ 4 * (Real.log A_K + Real.log (|t| + 3)) := by
    nlinarith
  linarith

private lemma landau_log_two_mul_le_finrank_pow_four (K : Type*) [Field K] [NumberField K]
    {B : ℝ} (hB1 : 1 ≤ B) {A_K : ℝ} (hBA : 2 * B ≤ A_K) {N : ℕ}
    (hN : N ≤ Module.finrank ℚ K + 2) (t : ℝ) :
    250 * Real.log (B * (|2 * t| + 3) ^ N) ≤
      1500 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_K * (|t| + 3))) := by
  have ht3 : (1 : ℝ) ≤ |t| + 3 := by linarith [abs_nonneg t]
  have h2t : |2 * t| + 3 ≤ 2 * (|t| + 3) := by
    rw [abs_mul, abs_of_pos zero_lt_two]; linarith [abs_nonneg t]
  have hA1 : 1 ≤ A_K := by linarith
  have hlogB : Real.log B ≤ Real.log A_K := Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log (|t| + 3) :=
    Real.log_le_log zero_lt_two (by linarith [abs_nonneg t])
  have hlog2t : Real.log (|2 * t| + 3) ≤ 2 * Real.log (|t| + 3) := by
    calc Real.log (|2 * t| + 3) ≤ Real.log (2 * (|t| + 3)) := Real.log_le_log (by positivity) h2t
      _ = Real.log 2 + Real.log (|t| + 3) := Real.log_mul two_ne_zero (by positivity)
      _ ≤ 2 * Real.log (|t| + 3) := by linarith
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hN_le : (N : ℝ) ≤ 3 * (Module.finrank ℚ K : ℝ) ^ 4 := by
    have h1 : (N : ℝ) ≤ (Module.finrank ℚ K : ℝ) + 2 := by exact_mod_cast hN
    have h2 : (Module.finrank ℚ K : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 :=
      le_self_pow₀ hd1 (by norm_num)
    have h3 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 := one_le_pow₀ hd1
    linarith
  have hd4 : (1 : ℝ) ≤ 6 * (Module.finrank ℚ K : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 := one_le_pow₀ hd1
    linarith
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow,
    Real.log_mul (by linarith) (by positivity)]
  have hlog3 : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg ht3
  have hlogA : 0 ≤ Real.log A_K := Real.log_nonneg hA1
  have hmul : (N : ℝ) * Real.log (|2 * t| + 3) ≤
      6 * (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (|t| + 3) := by
    calc (N : ℝ) * Real.log (|2 * t| + 3)
        ≤ (3 * (Module.finrank ℚ K : ℝ) ^ 4) * (2 * Real.log (|t| + 3)) :=
          mul_le_mul hN_le hlog2t (Real.log_nonneg (by linarith [abs_nonneg (2 * t)]))
            (by positivity)
      _ = 6 * (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (|t| + 3) := by ring
  nlinarith

section ZeroFreeMain

variable {K : Type*} [Field K] [NumberField K]

/-! ### 2. Case splits for the classical zero-free region -/

/-- Zero-free region when `χ ^ 2` is not a pure-imaginary norm power. -/
private lemma zfr_case_sq_not_normPow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (hsq_nt : ∀ t : ℝ, χ ^ 2 ≠ normPow K (I * (t : ℂ))) :
    ∃ A_χ ≥ (1 : ℝ), ∀ s : ℂ,
      1 - (1 / (19200 * 1500 : ℝ)) /
        ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|s.im| + 3))) ≤ s.re →
      unitaryHeckeLFunctionC χ hχ s ≠ 0 := by
  have hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ)) := fun t ht ↦ hsq_nt (2 * t) <| by
    rw [ht, sq, ← normPow_add]; congr 1; push_cast; ring
  have hχ2 : (χ ^ 2).shift = 0 := by rw [sq, shift_mul, hχ, add_zero]
  obtain ⟨B₁, hB₁, hL1⟩ := landau_sum_zeros_bound_one (K := K)
  obtain ⟨B₂, hB₂, hL2⟩ := landau_sum_zeros_bound_entire hχ hnt
  obtain ⟨B₃, hB₃, hL3⟩ := landau_sum_zeros_bound_entire hχ2 hsq_nt
  set A_χ : ℝ := max (max B₁ B₂) (2 * B₃)
  have hA1 : 1 ≤ A_χ := hB₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨A_χ, hA1, fun ρ hρ_re hρ0 ↦ ?_⟩
  have hρ_lt1 : ρ.re < 1 := by
    by_contra hge; push Not at hge
    exact unitaryHeckeLFunctionC_ne_zero_of_one_le_re hχ hnt hge hρ0
  set L : ℝ := (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|ρ.im| + 3))
  have hL1_ge : 1 ≤ L := by
    have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 :=
      one_le_pow₀ (Nat.one_le_cast.mpr Module.finrank_pos)
    have hlog : 1 ≤ Real.log (A_χ * (|ρ.im| + 3)) := by
      rw [Real.log_mul (by linarith) (by positivity)]
      linarith [Real.log_nonneg hA1, one_le_log_abs_add_three ρ.im]
    exact one_le_mul_of_one_le_of_one_le hd1 hlog
  have hρ_ge_half : 1 / 2 ≤ ρ.re := by
    have hc : (1 / (19200 * 1500 : ℝ)) / L ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hbd_alg : (1 / (9600 * 1500 : ℝ)) / L ≤ 1 - ρ.re := by
    refine zfr_complex_algebra (A_val := 1500) (L := L) (β := ρ.re) (by norm_num) hL1_ge hρ_lt1
      fun σ hσ1 hσ2 ↦ ?_
    have hpos := positivity_three_four_one_unitary χ hχ hσ1 ρ.im
    obtain ⟨Z₁, _, hZ₁_nn, hZ₁_bd⟩ := hL1 0 σ hσ1 hσ2
    have hZ₁_sum_nn : 0 ≤ (∑ z ∈ Z₁, (analyticOrderNatAt (subOneMulDedekindZeta K) z : ℂ) /
        (((σ : ℂ) + ((0 : ℝ) : ℂ) * I) - z)).re := by
      rw [re_sum]; exact Finset.sum_nonneg fun z hz ↦ hZ₁_nn z hz
    have h1_bd : (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) (σ : ℂ)).re ≤
        (σ - 1)⁻¹ + 1500 * L := by
      have hp0 : (σ - 1) / ((σ - 1) ^ 2 + 0 ^ 2) = (σ - 1)⁻¹ := by
        have : σ - 1 ≠ 0 := by linarith
        rw [sq (0 : ℝ), mul_zero, add_zero, sq, div_mul_cancel_left₀ this]
      have hB₁_le : B₁ ≤ A_χ := (le_max_left B₁ B₂).trans (le_max_left (max B₁ B₂) (2 * B₃))
      have hlog0 : 250 * Real.log (B₁ * (|(0 : ℝ)| + 3) ^ (Module.finrank ℚ K + 2)) ≤
          1500 * L := by
        have hstep := landau_log_le_finrank_pow_four K hB₁ hB₁_le le_rfl 0
        have hmono : Real.log (A_χ * (|(0 : ℝ)| + 3)) ≤ Real.log (A_χ * (|ρ.im| + 3)) :=
          Real.log_le_log (by positivity)
            (mul_le_mul_of_nonneg_left
              (by simp only [abs_zero, zero_add]; linarith [abs_nonneg ρ.im])
              (by linarith))
        have hd4 : 0 ≤ (Module.finrank ℚ K : ℝ) ^ 4 := by positivity
        have h750 : 750 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|(0 : ℝ)| + 3))) ≤
            750 * L := by dsimp only [L]; nlinarith
        exact hstep.trans (h750.trans (by linarith))
      have h1_step : (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one)
          ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re ≤
          (σ - 1) / ((σ - 1) ^ 2 + 0 ^ 2) +
            250 * Real.log (B₁ * (|(0 : ℝ)| + 3) ^ (Module.finrank ℚ K + 2)) := by
        linarith
      simp only [ofReal_zero, zero_mul, add_zero] at h1_step
      rw [hp0] at h1_step
      exact h1_step.trans (add_le_add_right hlog0 _)
    obtain ⟨Z₂, hZ₂_mem, hZ₂_nn, hZ₂_bd⟩ := hL2 ρ.im σ hσ1 hσ2
    have hρ_cb : ρ ∈ Metric.closedBall ((2 : ℂ) + (ρ.im : ℂ) * I) (3 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show ρ - ((2 : ℂ) + (ρ.im : ℂ) * I) = ((ρ.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hρ_Z₂ : ρ ∈ Z₂ := hZ₂_mem ρ hρ_cb hρ0
    have hord_ge1 : (1 : ℝ) ≤ (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℝ) := by
      exact_mod_cast analyticOrderNatAt_ge_one_of_zero_entire hχ hnt hρ0
    have hterm_ρ : (σ - ρ.re)⁻¹ ≤ ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
        (((σ : ℂ) + (ρ.im : ℂ) * I) - ρ)).re := by
      rw [show ((σ : ℂ) + (ρ.im : ℂ) * I) - ρ = ((σ - ρ.re : ℝ) : ℂ) by apply Complex.ext <;> simp,
        div_eq_mul_inv, ← ofReal_inv, mul_re, natCast_re, natCast_im, ofReal_re, zero_mul, sub_zero]
      have : 0 ≤ (σ - ρ.re)⁻¹ := inv_nonneg.mpr (by linarith)
      nlinarith
    have hZ₂_lb : (σ - ρ.re)⁻¹ ≤
        (∑ z ∈ Z₂, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z : ℂ) /
          (((σ : ℂ) + (ρ.im : ℂ) * I) - z)).re := by
      rw [re_sum]; exact hterm_ρ.trans (Finset.single_le_sum hZ₂_nn hρ_Z₂)
    have h2_bd : (-logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (ρ.im : ℂ) * I)).re ≤
        1500 * L - (σ - ρ.re)⁻¹ := by
      have hB₂_le : B₂ ≤ A_χ := (le_max_right B₁ B₂).trans (le_max_left (max B₁ B₂) (2 * B₃))
      have hlog2 := landau_log_le_finrank_pow_four K hB₂ hB₂_le (Nat.le_succ _) ρ.im
      linarith
    obtain ⟨Z₃, _, hZ₃_nn, hZ₃_bd⟩ := hL3 (2 * ρ.im) σ hσ1 hσ2
    have hZ₃_sum_nn : 0 ≤
        (∑ z ∈ Z₃, (analyticOrderNatAt (unitaryHeckeLFunctionC (χ ^ 2) hχ2) z : ℂ) /
          (((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I) - z)).re := by
      rw [re_sum]; exact Finset.sum_nonneg fun z hz ↦ hZ₃_nn z hz
    have h3_bd : (-logDeriv (unitaryHeckeLFunctionC (χ ^ 2) hχ2)
        ((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I)).re ≤ 1500 * L := by
      have h2B₃_le : 2 * B₃ ≤ A_χ := le_max_right (max B₁ B₂) (2 * B₃)
      have hlog3 :=
        landau_log_two_mul_le_finrank_pow_four K hB₃ h2B₃_le (Nat.le_succ _) ρ.im
      linarith
    linarith
  have hstrict : (1 / (19200 * 1500 : ℝ)) / L < (1 / (9600 * 1500 : ℝ)) / L :=
    div_lt_div_of_pos_right (by norm_num) (by linarith)
  linarith

/-- Zeta logarithmic derivative bound at `σ` for `zfr_case_sq_eq_one`. -/
private lemma zfr_sq_one_zeta_bound {B₁ A_χ : ℝ} (hB₁ : 1 ≤ B₁) (hB₁_le : B₁ ≤ A_χ)
    (hL1 : ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          ρ ≠ 1 → unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one)
            ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) +
            250 * Real.log (B₁ * (|t| + 3) ^ (Module.finrank ℚ K + 2)))
    (t σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) (σ : ℂ)).re ≤
      (σ - 1)⁻¹ + 1500 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|t| + 3))) := by
  obtain ⟨Z₁, _, hZ₁_nn, hZ₁_bd⟩ := hL1 0 σ hσ1 hσ2
  have hZ₁_sum_nn : 0 ≤ (∑ z ∈ Z₁, (analyticOrderNatAt (subOneMulDedekindZeta K) z : ℂ) /
      (((σ : ℂ) + ((0 : ℝ) : ℂ) * I) - z)).re := by
    rw [re_sum]; exact Finset.sum_nonneg fun z hz ↦ hZ₁_nn z hz
  have h1_step : (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one)
      ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re ≤
      (σ - 1) / ((σ - 1) ^ 2 + 0 ^ 2) +
        250 * Real.log (B₁ * (|(0 : ℝ)| + 3) ^ (Module.finrank ℚ K + 2)) := by
    linarith
  simp only [ofReal_zero, zero_mul, add_zero] at h1_step
  have hp0 : (σ - 1) / ((σ - 1) ^ 2 + 0 ^ 2) = (σ - 1)⁻¹ := by
    have : σ - 1 ≠ 0 := by linarith
    rw [sq (0 : ℝ), mul_zero, add_zero, sq, div_mul_cancel_left₀ this]
  have hA1 : 1 ≤ A_χ := hB₁.trans hB₁_le
  have hstep := landau_log_le_finrank_pow_four K hB₁ hB₁_le le_rfl 0
  have hmono : Real.log (A_χ * (|(0 : ℝ)| + 3)) ≤ Real.log (A_χ * (|t| + 3)) :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (by simp only [abs_zero, zero_add]; linarith [abs_nonneg t])
        (by linarith))
  have hd4 : 0 ≤ (Module.finrank ℚ K : ℝ) ^ 4 := by positivity
  have h750 : 750 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|(0 : ℝ)| + 3))) ≤
      750 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|t| + 3))) := by nlinarith
  have hL_nn : 0 ≤ (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|t| + 3)) := by
    have hlog : 0 ≤ Real.log (A_χ * (|t| + 3)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hA1 (by linarith [abs_nonneg t]))
    exact mul_nonneg hd4 hlog
  have h250_le : 250 * Real.log (B₁ * (|(0 : ℝ)| + 3) ^ (Module.finrank ℚ K + 2)) ≤
      1500 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|t| + 3))) :=
    hstep.trans (h750.trans (by linarith))
  rw [hp0] at h1_step
  exact h1_step.trans (add_le_add_right h250_le _)

/-- Single-zero Landau bound for a quadratic unitary Hecke character (`χ ^ 2 = 1`). -/
private lemma zfr_sq_one_single_zero_bound (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {B₁ B₂ A_χ : ℝ} (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (hB₁_le : B₁ ≤ A_χ) (hB₂_le : B₂ ≤ A_χ)
    (hnt_of_ne1 : χ ≠ 1 → ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ)))
    (hL1 : ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          ρ ≠ 1 → unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one)
            ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) +
            250 * Real.log (B₁ * (|t| + 3) ^ (Module.finrank ℚ K + 2)))
    (hL2 : χ ≠ 1 → ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          unitaryHeckeLFunctionC χ hχ ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          250 * Real.log (B₂ * (|t| + 3) ^ (Module.finrank ℚ K + 1)))
    (ρ : ℂ) (hρ_half : 1 / 2 ≤ ρ.re) (hρ_lt1 : ρ.re < 1)
    (hρ0 : unitaryHeckeLFunctionC χ hχ ρ = 0) (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    (-logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (ρ.im : ℂ) * I)).re ≤
      (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2) +
        1500 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|ρ.im| + 3))) -
        (σ - ρ.re)⁻¹ := by
  have hρ_cb : ρ ∈ Metric.closedBall ((2 : ℂ) + (ρ.im : ℂ) * I) (3 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show ρ - ((2 : ℂ) + (ρ.im : ℂ) * I) = ((ρ.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hsub_eq : ((σ : ℂ) + (ρ.im : ℂ) * I) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hL_nn : 0 ≤ (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|ρ.im| + 3)) :=
    mul_nonneg (by positivity) (Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (hB₁.trans hB₁_le) (by linarith [abs_nonneg ρ.im])))
  by_cases h1 : χ = 1
  · subst h1
    have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hρ_lt1
    obtain ⟨Z, hZ_mem, hZ_nn, hZ_bd⟩ := hL1 ρ.im σ hσ1 hσ2
    have hρ_Z : ρ ∈ Z := hZ_mem ρ hρ_cb hρ1 hρ0
    have hord : (1 : ℝ) ≤ (analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℝ) := by
      exact_mod_cast analyticOrderNatAt_ge_one_of_zero_one hρ1 hρ0
    have hterm : (σ - ρ.re)⁻¹ ≤ ((analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
        (((σ : ℂ) + (ρ.im : ℂ) * I) - ρ)).re := by
      rw [hsub_eq, div_eq_mul_inv, ← ofReal_inv, mul_re, natCast_re, natCast_im, ofReal_re,
        zero_mul, sub_zero]
      nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ σ - ρ.re)]
    have hsum_lb : (σ - ρ.re)⁻¹ ≤
        (∑ z ∈ Z, (analyticOrderNatAt (subOneMulDedekindZeta K) z : ℂ) /
          (((σ : ℂ) + (ρ.im : ℂ) * I) - z)).re := by
      rw [re_sum]; exact hterm.trans (Finset.single_le_sum hZ_nn hρ_Z)
    have hlog := landau_log_le_finrank_pow_four K hB₁ hB₁_le le_rfl ρ.im
    have hlog' : 250 * Real.log (B₁ * (|ρ.im| + 3) ^ (Module.finrank ℚ K + 2)) ≤
        1500 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|ρ.im| + 3))) :=
      hlog.trans (by linarith)
    linarith
  · obtain ⟨Z, hZ_mem, hZ_nn, hZ_bd⟩ := hL2 h1 ρ.im σ hσ1 hσ2
    have hρ_Z : ρ ∈ Z := hZ_mem ρ hρ_cb hρ0
    have hord : (1 : ℝ) ≤ (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℝ) := by
      exact_mod_cast analyticOrderNatAt_ge_one_of_zero_entire hχ (hnt_of_ne1 h1) hρ0
    have hterm : (σ - ρ.re)⁻¹ ≤ ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
        (((σ : ℂ) + (ρ.im : ℂ) * I) - ρ)).re := by
      rw [hsub_eq, div_eq_mul_inv, ← ofReal_inv, mul_re, natCast_re, natCast_im, ofReal_re,
        zero_mul, sub_zero]
      nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ σ - ρ.re)]
    have hsum_lb : (σ - ρ.re)⁻¹ ≤
        (∑ z ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z : ℂ) /
          (((σ : ℂ) + (ρ.im : ℂ) * I) - z)).re := by
      rw [re_sum]; exact hterm.trans (Finset.single_le_sum hZ_nn hρ_Z)
    have hlog := landau_log_le_finrank_pow_four K hB₂ hB₂_le (Nat.le_succ _) ρ.im
    have hlog' : 250 * Real.log (B₂ * (|ρ.im| + 3) ^ (Module.finrank ℚ K + 1)) ≤
        1500 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|ρ.im| + 3))) :=
      hlog.trans (by linarith)
    have hp_nn : 0 ≤ (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith

/-- Pair-of-zeros real-axis Landau inequality for a quadratic unitary Hecke character. -/
private lemma zfr_sq_one_pair_bound (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {B₁ B₂ A_χ : ℝ} (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (hB₁_le : B₁ ≤ A_χ) (hB₂_le : B₂ ≤ A_χ)
    (hnt_of_ne1 : χ ≠ 1 → ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ)))
    (hL1 : ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          ρ ≠ 1 → unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one)
            ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) +
            250 * Real.log (B₁ * (|t| + 3) ^ (Module.finrank ℚ K + 2)))
    (hL2 : χ ≠ 1 → ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          unitaryHeckeLFunctionC χ hχ ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          250 * Real.log (B₂ * (|t| + 3) ^ (Module.finrank ℚ K + 1)))
    (z₁ z₂ : ℂ) (hz₁_cb : z₁ ∈ Metric.closedBall (2 : ℂ) (3 / 2))
    (hz₂_cb : z₂ ∈ Metric.closedBall (2 : ℂ) (3 / 2)) (hz_ne : z₁ ≠ z₂)
    (hz₁_ne1 : z₁ ≠ 1) (hz₂_ne1 : z₂ ≠ 1)
    (hz₁0 : unitaryHeckeLFunctionC χ hχ z₁ = 0) (hz₂0 : unitaryHeckeLFunctionC χ hχ z₂ = 0)
    (hz₁_le1 : z₁.re ≤ 1) (hz₂_le1 : z₂.re ≤ 1)
    (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    0 ≤ (σ - 1)⁻¹ + 2 * (1500 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3))) -
      (((σ : ℂ) - z₁)⁻¹).re - (((σ : ℂ) - z₂)⁻¹).re := by
  have h1r (z : ℂ) (hz_le : z.re ≤ 1) : 0 ≤ (((σ : ℂ) - z)⁻¹).re := by
    rw [inv_re]; exact div_nonneg (by simp; linarith) (normSq_nonneg _)
  set L₀ : ℝ := (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3)
  have h0eq : (|(0 : ℝ)| + 3 : ℝ) = 3 := by simp
  have hL₀_nn : 0 ≤ L₀ :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hB₁.trans hB₁_le]))
  by_cases h1 : χ = 1
  · subst h1
    have hpos := positivity_trivial_unitary (K := K) hσ1
    obtain ⟨Z, hZ_mem, hZ_nn, hZ_bd⟩ := hL1 0 σ hσ1 hσ2
    simp only [ofReal_zero, zero_mul, add_zero] at hZ_mem hZ_nn hZ_bd
    have hz₁_Z : z₁ ∈ Z := hZ_mem z₁ hz₁_cb hz₁_ne1 hz₁0
    have hz₂_Z : z₂ ∈ Z := hZ_mem z₂ hz₂_cb hz₂_ne1 hz₂0
    have hsub_fin : ({z₁, z₂} : Finset ℂ) ⊆ Z := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair_le : (((analyticOrderNatAt (subOneMulDedekindZeta K) z₁ : ℂ) /
          ((σ : ℂ) - z₁)).re +
        ((analyticOrderNatAt (subOneMulDedekindZeta K) z₂ : ℂ) /
          ((σ : ℂ) - z₂)).re) ≤
        (∑ z ∈ Z, (analyticOrderNatAt (subOneMulDedekindZeta K) z : ℂ) /
          ((σ : ℂ) - z)).re := by
      rw [re_sum, ← Finset.sum_pair hz_ne
        (f := fun z : ℂ ↦ ((analyticOrderNatAt (subOneMulDedekindZeta K) z : ℂ) /
          ((σ : ℂ) - z)).re)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun z hz _ ↦ hZ_nn z hz
    have hord1 : (1 : ℝ) ≤ (analyticOrderNatAt (subOneMulDedekindZeta K) z₁ : ℝ) := by
      exact_mod_cast analyticOrderNatAt_ge_one_of_zero_one hz₁_ne1 hz₁0
    have hord2 : (1 : ℝ) ≤ (analyticOrderNatAt (subOneMulDedekindZeta K) z₂ : ℝ) := by
      exact_mod_cast analyticOrderNatAt_ge_one_of_zero_one hz₂_ne1 hz₂0
    have ht1 : (((σ : ℂ) - z₁)⁻¹).re ≤
        ((analyticOrderNatAt (subOneMulDedekindZeta K) z₁ : ℂ) / ((σ : ℂ) - z₁)).re := by
      rw [div_eq_mul_inv, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
      nlinarith [h1r z₁ hz₁_le1]
    have ht2 : (((σ : ℂ) - z₂)⁻¹).re ≤
        ((analyticOrderNatAt (subOneMulDedekindZeta K) z₂ : ℂ) / ((σ : ℂ) - z₂)).re := by
      rw [div_eq_mul_inv, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
      nlinarith [h1r z₂ hz₂_le1]
    have hp0 : (σ - 1) / ((σ - 1) ^ 2 + 0 ^ 2) = (σ - 1)⁻¹ := by
      have : σ - 1 ≠ 0 := by linarith
      rw [sq (0 : ℝ), mul_zero, add_zero, sq, div_mul_cancel_left₀ this]
    have hstep := landau_log_le_finrank_pow_four K hB₁ hB₁_le le_rfl 0
    rw [h0eq] at hstep hZ_bd
    have hlog0 : 250 * Real.log (B₁ * 3 ^ (Module.finrank ℚ K + 2)) ≤ 1500 * L₀ :=
      hstep.trans (by linarith)
    rw [hp0] at hZ_bd
    linarith
  · have hpos := positivity_one_add_unitary χ hχ hσ1
    have hζ := zfr_sq_one_zeta_bound hB₁ hB₁_le hL1 0 σ hσ1 hσ2; rw [h0eq] at hζ
    obtain ⟨Z, hZ_mem, hZ_nn, hZ_bd⟩ := hL2 h1 0 σ hσ1 hσ2
    simp only [ofReal_zero, zero_mul, add_zero] at hZ_mem hZ_nn hZ_bd
    have hz₁_Z : z₁ ∈ Z := hZ_mem z₁ hz₁_cb hz₁0
    have hz₂_Z : z₂ ∈ Z := hZ_mem z₂ hz₂_cb hz₂0
    have hsub_fin : ({z₁, z₂} : Finset ℂ) ⊆ Z := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair_le : (((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z₁ : ℂ) /
          ((σ : ℂ) - z₁)).re +
        ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z₂ : ℂ) /
          ((σ : ℂ) - z₂)).re) ≤
        (∑ z ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z : ℂ) /
          ((σ : ℂ) - z)).re := by
      rw [re_sum, ← Finset.sum_pair hz_ne
        (f := fun z : ℂ ↦ ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z : ℂ) /
          ((σ : ℂ) - z)).re)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun z hz _ ↦ hZ_nn z hz
    have hord1 : (1 : ℝ) ≤ (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z₁ : ℝ) := by
      exact_mod_cast analyticOrderNatAt_ge_one_of_zero_entire hχ (hnt_of_ne1 h1) hz₁0
    have hord2 : (1 : ℝ) ≤ (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z₂ : ℝ) := by
      exact_mod_cast analyticOrderNatAt_ge_one_of_zero_entire hχ (hnt_of_ne1 h1) hz₂0
    have ht1 : (((σ : ℂ) - z₁)⁻¹).re ≤
        ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z₁ : ℂ) / ((σ : ℂ) - z₁)).re := by
      rw [div_eq_mul_inv, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
      nlinarith [h1r z₁ hz₁_le1]
    have ht2 : (((σ : ℂ) - z₂)⁻¹).re ≤
        ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z₂ : ℂ) / ((σ : ℂ) - z₂)).re := by
      rw [div_eq_mul_inv, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
      nlinarith [h1r z₂ hz₂_le1]
    have hstep := landau_log_le_finrank_pow_four K hB₂ hB₂_le (Nat.le_succ _) 0
    rw [h0eq] at hstep hZ_bd
    have hlog0 : 250 * Real.log (B₂ * 3 ^ (Module.finrank ℚ K + 1)) ≤ 1500 * L₀ :=
      hstep.trans (by linarith)
    linarith

/-- Double-real-zero Landau inequality for a quadratic unitary Hecke character. -/
private lemma zfr_sq_one_double_bound (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {B₁ B₂ A_χ : ℝ} (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (hB₁_le : B₁ ≤ A_χ) (hB₂_le : B₂ ≤ A_χ)
    (hnt_of_ne1 : χ ≠ 1 → ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ)))
    (hL1 : ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          ρ ≠ 1 → unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one)
            ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) +
            250 * Real.log (B₁ * (|t| + 3) ^ (Module.finrank ℚ K + 2)))
    (hL2 : χ ≠ 1 → ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          unitaryHeckeLFunctionC χ hχ ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          250 * Real.log (B₂ * (|t| + 3) ^ (Module.finrank ℚ K + 1)))
    (β : ℝ) (hβ_half : 1 / 2 ≤ β) (hβ_lt1 : β < 1)
    (hβ0 : unitaryHeckeLFunctionC χ hχ (β : ℂ) = 0)
    (hβd : deriv (unitaryHeckeLFunctionC χ hχ) (β : ℂ) = 0)
    (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    0 ≤ (σ - 1)⁻¹ + 2 * (1500 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3))) -
      2 * (σ - β)⁻¹ := by
  set L₀ : ℝ := (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3)
  have h0eq : (|(0 : ℝ)| + 3 : ℝ) = 3 := by simp
  have hL₀_nn : 0 ≤ L₀ :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hB₁.trans hB₁_le]))
  have hβ_cb : (β : ℂ) ∈ Metric.closedBall (2 : ℂ) (3 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show (β : ℂ) - 2 = ((β - 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hβ_ne1 : (β : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hsub_eq : (σ : ℂ) - (β : ℂ) = ((σ - β : ℝ) : ℂ) := by push_cast; ring
  by_cases h1 : χ = 1
  · subst h1
    have hpos := positivity_trivial_unitary (K := K) hσ1
    obtain ⟨Z, hZ_mem, hZ_nn, hZ_bd⟩ := hL1 0 σ hσ1 hσ2
    simp only [ofReal_zero, zero_mul, add_zero] at hZ_mem hZ_nn hZ_bd
    have hβ_Z : (β : ℂ) ∈ Z := hZ_mem (β : ℂ) hβ_cb hβ_ne1 hβ0
    have hord : (2 : ℝ) ≤ (analyticOrderNatAt (subOneMulDedekindZeta K) (β : ℂ) : ℝ) := by
      exact_mod_cast analyticOrderNatAt_ge_two_of_zero_and_deriv_one hβ_ne1 hβ0 hβd
    have hterm : 2 * (σ - β)⁻¹ ≤
        ((analyticOrderNatAt (subOneMulDedekindZeta K) (β : ℂ) : ℂ) /
          ((σ : ℂ) - (β : ℂ))).re := by
      rw [hsub_eq, div_eq_mul_inv, ← ofReal_inv, mul_re, natCast_re, natCast_im, ofReal_re,
        zero_mul, sub_zero]
      nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ σ - β)]
    have hsum_lb : 2 * (σ - β)⁻¹ ≤
        (∑ z ∈ Z, (analyticOrderNatAt (subOneMulDedekindZeta K) z : ℂ) /
          ((σ : ℂ) - z)).re := by
      rw [re_sum]; exact hterm.trans (Finset.single_le_sum hZ_nn hβ_Z)
    have hp0 : (σ - 1) / ((σ - 1) ^ 2 + 0 ^ 2) = (σ - 1)⁻¹ := by
      have : σ - 1 ≠ 0 := by linarith
      rw [sq (0 : ℝ), mul_zero, add_zero, sq, div_mul_cancel_left₀ this]
    have hstep := landau_log_le_finrank_pow_four K hB₁ hB₁_le le_rfl 0
    rw [h0eq] at hstep hZ_bd
    have hlog0 : 250 * Real.log (B₁ * 3 ^ (Module.finrank ℚ K + 2)) ≤ 1500 * L₀ :=
      hstep.trans (by linarith)
    rw [hp0] at hZ_bd
    linarith
  · have hpos := positivity_one_add_unitary χ hχ hσ1
    have hζ := zfr_sq_one_zeta_bound hB₁ hB₁_le hL1 0 σ hσ1 hσ2; rw [h0eq] at hζ
    obtain ⟨Z, hZ_mem, hZ_nn, hZ_bd⟩ := hL2 h1 0 σ hσ1 hσ2
    simp only [ofReal_zero, zero_mul, add_zero] at hZ_mem hZ_nn hZ_bd
    have hβ_Z : (β : ℂ) ∈ Z := hZ_mem (β : ℂ) hβ_cb hβ0
    have hord : (2 : ℝ) ≤ (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) (β : ℂ) : ℝ) := by
      exact_mod_cast analyticOrderNatAt_ge_two_of_zero_and_deriv_entire hχ (hnt_of_ne1 h1) hβ0 hβd
    have hterm : 2 * (σ - β)⁻¹ ≤
        ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) (β : ℂ) : ℂ) /
          ((σ : ℂ) - (β : ℂ))).re := by
      rw [hsub_eq, div_eq_mul_inv, ← ofReal_inv, mul_re, natCast_re, natCast_im, ofReal_re,
        zero_mul, sub_zero]
      nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ σ - β)]
    have hsum_lb : 2 * (σ - β)⁻¹ ≤
        (∑ z ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) z : ℂ) /
          ((σ : ℂ) - z)).re := by
      rw [re_sum]; exact hterm.trans (Finset.single_le_sum hZ_nn hβ_Z)
    have hstep := landau_log_le_finrank_pow_four K hB₂ hB₂_le (Nat.le_succ _) 0
    rw [h0eq] at hstep hZ_bd
    have hlog0 : 250 * Real.log (B₂ * 3 ^ (Module.finrank ℚ K + 1)) ≤ 1500 * L₀ :=
      hstep.trans (by linarith)
    linarith

/-- Non-real zero-free region for a quadratic unitary Hecke character (`χ ^ 2 = 1`). -/
private lemma zfr_sq_one_nonzero_im (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (hsq : χ ^ 2 = 1) {B₁ B₂ A_χ : ℝ} (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂)
    (h2B₁_le : 2 * B₁ ≤ A_χ) (hB₂_le : B₂ ≤ A_χ)
    (hnt_of_ne1 : χ ≠ 1 → ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ)))
    (hL1 : ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          ρ ≠ 1 → unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one)
            ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) +
            250 * Real.log (B₁ * (|t| + 3) ^ (Module.finrank ℚ K + 2)))
    (hL2 : χ ≠ 1 → ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          unitaryHeckeLFunctionC χ hχ ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          250 * Real.log (B₂ * (|t| + 3) ^ (Module.finrank ℚ K + 1)))
    (ρ : ℂ)
    (hρ_re : 1 - (1 / (19200 * 1500 : ℝ)) /
      ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|ρ.im| + 3))) ≤ ρ.re)
    (hρ_im : ρ.im ≠ 0) :
    unitaryHeckeLFunctionC χ hχ ρ ≠ 0 := by
  intro hρ0
  have hB₁_le : B₁ ≤ A_χ := by linarith
  have hA1 : 1 ≤ A_χ := by linarith
  have hχ_inv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have hconj_zero : unitaryHeckeLFunctionC χ hχ (conj ρ) = 0 := by
    have h := unitaryHeckeLFunctionC_inv_conj χ hχ ρ
    rw [unitaryHeckeLFunctionC_congr_char hχ_inv (by rw [shift_inv, hχ, neg_zero]) hχ] at h
    rw [h, hρ0, map_zero]
  have hsq_eq_one_L : unitaryHeckeLFunctionC (χ ^ 2) (by rw [sq, shift_mul, hχ, add_zero]) =
      unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one :=
    unitaryHeckeLFunctionC_congr_char hsq _ shift_one
  have hρ_lt1 : ρ.re < 1 := by
    by_contra hge; push Not at hge
    by_cases h1 : χ = 1
    · subst h1
      exact unitaryHeckeLFunctionC_one_ne_zero_of_one_le_re hge (fun h ↦ hρ_im (by simp [h])) hρ0
    · exact unitaryHeckeLFunctionC_ne_zero_of_one_le_re hχ (hnt_of_ne1 h1) hge hρ0
  set L : ℝ := (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|ρ.im| + 3))
  have hL_ge1 : 1 ≤ L := by
    have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 :=
      one_le_pow₀ (Nat.one_le_cast.mpr Module.finrank_pos)
    have hlog : 1 ≤ Real.log (A_χ * (|ρ.im| + 3)) := by
      rw [Real.log_mul (by linarith) (by positivity)]
      linarith [Real.log_nonneg hA1, one_le_log_abs_add_three ρ.im]
    exact one_le_mul_of_one_le_of_one_le hd1 hlog
  have hρ_half : 1 / 2 ≤ ρ.re := by
    have hc : (1 / (19200 * 1500 : ℝ)) / L ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hbd_alg : (1 / (9600 * 1500 : ℝ)) / L ≤ 1 - ρ.re := by
    refine zfr_real_nonzero_im_algebra (A_val := 1500) (L := L) (β := ρ.re) (γ := ρ.im)
      (by norm_num) hL_ge1 hρ_lt1 (fun σ hσ1 hσ2 ↦ ?_) (fun σ hσ1 hσ2 ↦ ?_)
    · have hpos := positivity_three_four_one_unitary χ hχ hσ1 ρ.im
      have hb1 := zfr_sq_one_zeta_bound hB₁ hB₁_le hL1 ρ.im σ hσ1 hσ2
      have hb2 := zfr_sq_one_single_zero_bound χ hχ hB₁ hB₂ hB₁_le hB₂_le hnt_of_ne1 hL1 hL2
        ρ hρ_half hρ_lt1 hρ0 σ hσ1 hσ2
      have hb3 : (-logDeriv (unitaryHeckeLFunctionC (χ ^ 2) (by rw [sq, shift_mul, hχ, add_zero]))
          ((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I)).re ≤
          (σ - 1) / ((σ - 1) ^ 2 + (2 * ρ.im) ^ 2) + 1500 * L := by
        rw [hsq_eq_one_L]
        obtain ⟨Z₃, _, hZ₃_nn, hZ₃_bd⟩ := hL1 (2 * ρ.im) σ hσ1 hσ2
        have hZ₃_sum_nn : 0 ≤ (∑ z ∈ Z₃, (analyticOrderNatAt (subOneMulDedekindZeta K) z : ℂ) /
            (((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I) - z)).re := by
          rw [re_sum]; exact Finset.sum_nonneg fun z hz ↦ hZ₃_nn z hz
        have hlog3 := landau_log_two_mul_le_finrank_pow_four K hB₁ h2B₁_le le_rfl ρ.im
        linarith
      linarith
    · by_cases him_small : |ρ.im| < 1 / 2
      · have hρ_cb : ρ ∈ Metric.closedBall (2 : ℂ) (3 / 2) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hρ_910 : 9 / 10 ≤ ρ.re := by
            have hc : (1 / (19200 * 1500 : ℝ)) / L ≤ 1 / 10 := by
              rw [div_le_iff₀ (by linarith)]; linarith
            linarith
          have hsq_le : ‖ρ - 2‖ ^ 2 ≤ (3 / 2) ^ 2 := by
            rw [Complex.sq_norm, normSq_apply]; simp
            have hre2 : (ρ.re - 2) ^ 2 ≤ (11 / 10) ^ 2 := by nlinarith
            have him2 : ρ.im ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ.im]
            nlinarith
          exact le_of_sq_le_sq hsq_le (by norm_num)
        have hcρ_cb : conj ρ ∈ Metric.closedBall (2 : ℂ) (3 / 2) := by
          rw [Metric.mem_closedBall, dist_eq_norm,
            show conj ρ - (2 : ℂ) = conj (ρ - 2) by simp only [map_sub, map_ofNat], norm_conj]
          simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_cb
        have hne_c : ρ ≠ conj ρ := fun h ↦ by
          have := congrArg Complex.im h; simp at this; exact hρ_im (by linarith)
        have hρ1 : ρ ≠ 1 := fun h ↦ hρ_im (by simp [h])
        have hcρ1 : conj ρ ≠ 1 := fun h ↦ hρ_im (by
          have := congrArg Complex.im h; simp at this; linarith)
        have hpair := zfr_sq_one_pair_bound χ hχ hB₁ hB₂ hB₁_le hB₂_le hnt_of_ne1 hL1 hL2
          ρ (conj ρ) hρ_cb hcρ_cb hne_c hρ1 hcρ1 hρ0 hconj_zero
          hρ_lt1.le (by simp; linarith) σ hσ1 hσ2
        have hre_ρ : (((σ : ℂ) - ρ)⁻¹).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
          rw [inv_re, normSq_apply]; simp [sq]
        have hre_cρ : (((σ : ℂ) - conj ρ)⁻¹).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
          rw [inv_re, normSq_apply]; simp [sq]
        have hL0_le : (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3) ≤ L :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg ρ.im]) (by linarith)))
            (by positivity)
        rw [hre_ρ, hre_cρ] at hpair
        have hdiv2 : (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) +
            (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) =
            2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by ring
        linarith
      · push Not at him_small
        have hnum : 2 * (σ - ρ.re) ≤ 4 := by linarith
        have hden : 1 / 4 ≤ (σ - ρ.re) ^ 2 + ρ.im ^ 2 := by
          have h1 : (1 / 2 : ℝ) ^ 2 ≤ |ρ.im| ^ 2 := pow_le_pow_left₀ (by norm_num) him_small 2
          rw [sq_abs] at h1; nlinarith [sq_nonneg (σ - ρ.re)]
        have hfrac : 2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) ≤ 16 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith [inv_nonneg.mpr (by linarith : 0 ≤ σ - 1)]
  have hstrict : (1 / (19200 * 1500 : ℝ)) / L < (1 / (9600 * 1500 : ℝ)) / L :=
    div_lt_div_of_pos_right (by norm_num) (by linarith)
  linarith

/-- Zero-free region for a quadratic unitary Hecke character (`χ ^ 2 = 1`, including `χ = 1`). -/
private lemma zfr_case_sq_eq_one (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (hsq : χ ^ 2 = 1) :
    ∃ A_χ ≥ (1 : ℝ),
      (∀ s : ℂ,
        1 - (1 / (19200 * 1500 : ℝ)) /
          ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|s.im| + 3))) ≤ s.re →
        s.im ≠ 0 → unitaryHeckeLFunctionC χ hχ s ≠ 0) ∧
      (∀ σ₁ σ₂ : ℝ,
        1 - (1 / (19200 * 1500 : ℝ)) /
          ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3)) ≤ σ₁ →
        1 - (1 / (19200 * 1500 : ℝ)) /
          ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3)) ≤ σ₂ →
        (χ = 1 → σ₁ ≠ 1) → (χ = 1 → σ₂ ≠ 1) →
        unitaryHeckeLFunctionC χ hχ (σ₁ : ℂ) = 0 →
        unitaryHeckeLFunctionC χ hχ (σ₂ : ℂ) = 0 →
        σ₁ = σ₂) ∧
      (∀ σ : ℝ,
        1 - (1 / (19200 * 1500 : ℝ)) /
          ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3)) ≤ σ →
        (χ = 1 → σ ≠ 1) →
        unitaryHeckeLFunctionC χ hχ (σ : ℂ) = 0 →
        σ < 1 ∧ deriv (unitaryHeckeLFunctionC χ hχ) (σ : ℂ) ≠ 0) := by
  obtain ⟨B₁, hB₁, hL1⟩ := landau_sum_zeros_bound_one (K := K)
  have hnt_of_ne1 (h1 : χ ≠ 1) : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ)) := fun t ht ↦ by
    have h2 : normPow K (I * ((2 * t : ℝ) : ℂ)) = normPow K (I * ((0 : ℝ) : ℂ)) := by
      rw [ofReal_zero, mul_zero, normPow_zero, ← hsq, ht, sq, ← normPow_add]
      congr 1; push_cast; ring
    have ht0 : t = 0 := by linarith [normPow_I_mul_injective h2]
    subst ht0; simp only [ofReal_zero, mul_zero, normPow_zero] at ht; exact h1 ht
  have hB₂_exists : ∃ B₂ ≥ (1 : ℝ),
      (∀ h1 : χ ≠ 1, ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
        ∃ Z : Finset ℂ,
          (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
            unitaryHeckeLFunctionC χ hχ ρ = 0 → ρ ∈ Z) ∧
          (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
              (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
          (-logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (t : ℂ) * I)).re +
            (∑ ρ ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
              (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
            250 * Real.log (B₂ * (|t| + 3) ^ (Module.finrank ℚ K + 1))) := by
    by_cases h1 : χ = 1
    · exact ⟨B₁, hB₁, fun hne ↦ absurd h1 hne⟩
    · obtain ⟨B₂, hB₂, hL2⟩ := landau_sum_zeros_bound_entire hχ (hnt_of_ne1 h1)
      exact ⟨B₂, hB₂, fun _ ↦ hL2⟩
  obtain ⟨B₂, hB₂, hL2⟩ := hB₂_exists
  set A_χ : ℝ := max (2 * B₁) B₂
  have hA1 : 1 ≤ A_χ := (by linarith : (1 : ℝ) ≤ 2 * B₁).trans (le_max_left _ _)
  have h2B₁_le : 2 * B₁ ≤ A_χ := le_max_left _ _
  have hB₁_le : B₁ ≤ A_χ := (by linarith : B₁ ≤ 2 * B₁).trans h2B₁_le
  have hB₂_le : B₂ ≤ A_χ := le_max_right _ _
  set L₀ : ℝ := (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3)
  have hL₀_ge1 : 1 ≤ L₀ := by
    have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 :=
      one_le_pow₀ (Nat.one_le_cast.mpr Module.finrank_pos)
    have hlog : 1 ≤ Real.log (A_χ * 3) := by
      rw [Real.log_mul (by linarith) (by positivity)]
      have h3 := one_le_log_abs_add_three 0; simp only [abs_zero, zero_add] at h3
      linarith [Real.log_nonneg hA1]
    exact one_le_mul_of_one_le_of_one_le hd1 hlog
  have hlt1_of (σ : ℝ) (hne1 : χ = 1 → σ ≠ 1)
      (h0 : unitaryHeckeLFunctionC χ hχ (σ : ℂ) = 0) : σ < 1 := by
    by_contra hge; push Not at hge
    by_cases h1 : χ = 1
    · subst h1
      exact unitaryHeckeLFunctionC_one_ne_zero_of_one_le_re (by simpa using hge)
        (fun h ↦ hne1 rfl (ofReal_injective (by simpa using h))) h0
    · exact unitaryHeckeLFunctionC_ne_zero_of_one_le_re hχ (hnt_of_ne1 h1) (by simpa using hge) h0
  have hhalf : (1 / (19200 * 1500 : ℝ)) / L₀ ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hc_le : (1 / (19200 * 1500 : ℝ)) / L₀ ≤ (1 / (9600 * 1500 : ℝ)) / L₀ :=
    div_le_div_of_nonneg_right (by norm_num) (by linarith)
  refine ⟨A_χ, hA1, fun ρ hρ_re hρ_im ↦
      zfr_sq_one_nonzero_im χ hχ hsq hB₁ hB₂ h2B₁_le hB₂_le hnt_of_ne1 hL1 hL2 ρ hρ_re hρ_im,
    ?_, ?_⟩
  · intro σ₁ σ₂ hσ₁_lo hσ₂_lo hσ₁_ne1 hσ₂_ne1 hσ₁0 hσ₂0
    by_contra hne
    have hσ₁_lt1 : σ₁ < 1 := hlt1_of σ₁ hσ₁_ne1 hσ₁0
    have hσ₂_lt1 : σ₂ < 1 := hlt1_of σ₂ hσ₂_ne1 hσ₂0
    have hcb (σ : ℝ) (hlo : 1 - (1 / (19200 * 1500 : ℝ)) / L₀ ≤ σ) (hlt : σ < 1) :
        (σ : ℂ) ∈ Metric.closedBall (2 : ℂ) (3 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    refine zfr_no_two_real_algebra (A_val := 1500) (L₀ := L₀) (by norm_num) hL₀_ge1
      fun σ hσ1 hσ2 ↦ ?_
    have hpair := zfr_sq_one_pair_bound χ hχ hB₁ hB₂ hB₁_le hB₂_le hnt_of_ne1 hL1 hL2
      (σ₁ : ℂ) (σ₂ : ℂ) (hcb σ₁ hσ₁_lo hσ₁_lt1) (hcb σ₂ hσ₂_lo hσ₂_lt1)
      (fun h ↦ hne (ofReal_injective h))
      (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
      (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
      hσ₁0 hσ₂0 (by simp; linarith) (by simp; linarith) σ hσ1 hσ2
    have hre_of (x : ℝ) : (((σ : ℂ) - (x : ℂ))⁻¹).re = (σ - x)⁻¹ := by
      rw [← ofReal_sub, ← ofReal_inv, ofReal_re]
    rw [hre_of σ₁, hre_of σ₂] at hpair
    have hi1 : ((σ - 1) + (1 / (9600 * 1500 : ℝ)) / L₀)⁻¹ ≤ (σ - σ₁)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    have hi2 : ((σ - 1) + (1 / (9600 * 1500 : ℝ)) / L₀)⁻¹ ≤ (σ - σ₂)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    linarith
  · intro σ hσ_lo hσ_ne1 hσ0
    have hσ_lt1 : σ < 1 := hlt1_of σ hσ_ne1 hσ0
    refine ⟨hσ_lt1, fun hd0 ↦ ?_⟩
    refine zfr_no_two_real_algebra (A_val := 1500) (L₀ := L₀) (by norm_num) hL₀_ge1
      fun s hs1 hs2 ↦ ?_
    have hdbl := zfr_sq_one_double_bound χ hχ hB₁ hB₂ hB₁_le hB₂_le hnt_of_ne1 hL1 hL2
      σ (by linarith) hσ_lt1 hσ0 hd0 s hs1 hs2
    have hi : ((s - 1) + (1 / (9600 * 1500 : ℝ)) / L₀)⁻¹ ≤ (s - σ)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    linarith

/-- Zero-free region when `χ ^ 2 = normPow K (I * t₂)` with `t₂ ≠ 0`. Writing `t₀ = t₂ / 2 ≠ 0`
and `χ₀ = χ * normPow K (I * (-t₀))`, we have `χ₀ ^ 2 = 1` and `L_f(s, χ) = L_f(s + I * t₀, χ₀)`.
Enlarging `A_χ` excludes the shifted location `β₁ - I * t₀` of any real zero `β₁ < 1` of
`L_f(·, χ₀)`. -/
private lemma zfr_case_sq_eq_normPow_nonzero (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {t₂ : ℝ} (ht₂ : t₂ ≠ 0) (hsq : χ ^ 2 = normPow K (I * (t₂ : ℂ))) :
    ∃ A_χ ≥ (1 : ℝ), ∀ s : ℂ,
      1 - (1 / (19200 * 1500 : ℝ)) /
        ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|s.im| + 3))) ≤ s.re →
      (∀ t : ℝ, χ = normPow K (I * (t : ℂ)) → s ≠ 1 - I * (t : ℂ)) →
      unitaryHeckeLFunctionC χ hχ s ≠ 0 := by
  set t₀ : ℝ := t₂ / 2
  have ht₀_ne : t₀ ≠ 0 := div_ne_zero ht₂ two_ne_zero
  set χ₀ : HeckeCharacter K := χ * normPow K (I * (-t₀ : ℝ))
  have hχ₀ : χ₀.shift = 0 := shift_mul_normPow_I_mul hχ (-t₀)
  have hχ₀_sq : χ₀ ^ 2 = 1 := by
    dsimp only [χ₀]
    rw [sq, mul_mul_mul_comm, ← sq, hsq, ← normPow_add, ← normPow_add,
      show I * (t₂ : ℂ) + (I * ((-t₀ : ℝ) : ℂ) + I * ((-t₀ : ℝ) : ℂ)) = 0 by
        dsimp only [t₀]; push_cast; ring, normPow_zero]
  have hχ_eq : χ = χ₀ * normPow K (I * (t₀ : ℂ)) := by
    dsimp only [χ₀]
    rw [mul_assoc, ← normPow_add,
      show I * ((-t₀ : ℝ) : ℂ) + I * (t₀ : ℂ) = 0 by push_cast; ring, normPow_zero, mul_one]
  have hL_shift (s : ℂ) :
      unitaryHeckeLFunctionC χ hχ s = unitaryHeckeLFunctionC χ₀ hχ₀ (s + I * (t₀ : ℂ)) := by
    rw [unitaryHeckeLFunctionC_congr_char hχ_eq hχ (shift_mul_normPow_I_mul hχ₀ t₀),
      unitaryHeckeLFunctionC_mul_normPow χ₀ hχ₀ t₀ s]
  obtain ⟨A₀, hA₀1, hno_im, huniq, hsimple⟩ := zfr_case_sq_eq_one χ₀ hχ₀ hχ₀_sq
  set c₀ : ℝ := 1 / (19200 * 1500 : ℝ)
  set L₀_base : ℝ := (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A₀ * 3)
  have hL₀_base_pos : 0 < L₀_base := by
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) ^ 4 :=
      pow_pos (Nat.cast_pos.mpr Module.finrank_pos) 4
    have hl : 0 < Real.log (A₀ * 3) := Real.log_pos (by linarith)
    exact mul_pos hd hl
  set P_exc : Prop := ∃ β₁ : ℝ, 1 - c₀ / L₀_base ≤ β₁ ∧ β₁ < 1 ∧
    unitaryHeckeLFunctionC χ₀ hχ₀ (β₁ : ℂ) = 0
  set gap : ℝ := if h : P_exc then 1 - h.choose else 1
  have hgap_pos : 0 < gap := by
    dsimp only [gap]; split_ifs with h
    · linarith [h.choose_spec.2.1]
    · exact zero_lt_one
  set A_χ : ℝ := max (A₀ * (1 + |t₀|)) (Real.exp (c₀ / gap + 1))
  have hA1 : 1 ≤ A_χ := by
    have h1 : (1 : ℝ) ≤ A₀ * (1 + |t₀|) :=
      one_le_mul_of_one_le_of_one_le hA₀1 (by linarith [abs_nonneg t₀])
    exact h1.trans (le_max_left _ _)
  refine ⟨A_χ, hA1, fun s hs_re hs_ne_pole hs0 ↦ ?_⟩
  rw [hL_shift s] at hs0
  set w : ℂ := s + I * (t₀ : ℂ)
  have hw_re : w.re = s.re := by simp [w]
  have hw_im : w.im = s.im + t₀ := by simp [w]
  have hlog_cmp : Real.log (A₀ * (|w.im| + 3)) ≤ Real.log (A_χ * (|s.im| + 3)) := by
    refine Real.log_le_log (by positivity) ?_
    have htri : |w.im| + 3 ≤ (1 + |t₀|) * (|s.im| + 3) := by
      rw [hw_im]; nlinarith [abs_add_le s.im t₀, abs_nonneg s.im, abs_nonneg t₀]
    calc A₀ * (|w.im| + 3) ≤ A₀ * ((1 + |t₀|) * (|s.im| + 3)) :=
          mul_le_mul_of_nonneg_left htri (by linarith)
      _ = (A₀ * (1 + |t₀|)) * (|s.im| + 3) := by ring
      _ ≤ A_χ * (|s.im| + 3) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hL_cmp : (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A₀ * (|w.im| + 3)) ≤
      (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|s.im| + 3)) :=
    mul_le_mul_of_nonneg_left hlog_cmp (by positivity)
  have hL₀_w_pos : 0 < (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A₀ * (|w.im| + 3)) := by
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) ^ 4 :=
      pow_pos (Nat.cast_pos.mpr Module.finrank_pos) 4
    have h1lt : 1 < A₀ * (|w.im| + 3) := by nlinarith [abs_nonneg w.im]
    exact mul_pos hd (Real.log_pos h1lt)
  have hw_in_reg :
      1 - c₀ / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A₀ * (|w.im| + 3))) ≤ w.re := by
    rw [hw_re]
    have hdiv : c₀ / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|s.im| + 3))) ≤
        c₀ / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A₀ * (|w.im| + 3))) :=
      div_le_div_of_nonneg_left (by positivity) hL₀_w_pos hL_cmp
    linarith
  by_cases hw_im0 : w.im = 0
  · have hw_eq : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw_im0]
    rw [hw_eq] at hs0
    have hw_ne1 : χ₀ = 1 → w.re ≠ 1 := fun h1 hre1 ↦ by
      have hs_eq : s = 1 - I * (t₀ : ℂ) := by
        have hw1 : w = 1 := by rw [hw_eq, hre1, ofReal_one]
        linear_combination hw1
      exact hs_ne_pole t₀ (by rw [hχ_eq, h1, one_mul]) hs_eq
    have hw_in_base : 1 - c₀ / L₀_base ≤ w.re := by
      simpa [L₀_base, hw_im0] using hw_in_reg
    have hw_lt1 : w.re < 1 := (hsimple w.re hw_in_base hw_ne1 hs0).1
    have hP : P_exc := ⟨w.re, hw_in_base, hw_lt1, hs0⟩
    have hβ_eq : w.re = hP.choose :=
      huniq w.re hP.choose hw_in_base hP.choose_spec.1
        (fun _ h ↦ hw_lt1.ne h) (fun _ h ↦ hP.choose_spec.2.1.ne h) hs0 hP.choose_spec.2.2
    have hgap_eq : gap = 1 - w.re := by dsimp only [gap]; rw [dite_eq_left hP, hβ_eq]
    have hlog_big : c₀ / gap < Real.log (A_χ * (|s.im| + 3)) := by
      have hA_nn : 0 ≤ A_χ := by linarith
      have h1 : Real.exp (c₀ / gap + 1) ≤ A_χ * (|s.im| + 3) :=
        (le_max_right _ _).trans
          (le_mul_of_one_le_right hA_nn (by linarith [abs_nonneg s.im]))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2; linarith
    have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 :=
      one_le_pow₀ (Nat.one_le_cast.mpr Module.finrank_pos)
    have hL_big : c₀ / gap < (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|s.im| + 3)) :=
      lt_of_lt_of_le hlog_big (le_mul_of_one_le_left
        ((div_pos (by positivity) hgap_pos).le.trans hlog_big.le) hd1)
    have hdiv_lt : c₀ / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|s.im| + 3))) < gap := by
      rw [div_lt_iff₀ (lt_trans (div_pos (by positivity) hgap_pos) hL_big)]
      have := (div_lt_iff₀ hgap_pos).mp hL_big
      linarith
    rw [hgap_eq] at hdiv_lt
    linarith [hw_re]
  · exact hno_im w hw_in_reg hw_im0 hs0

/-! ### 3. Main classical zero-free region theorems -/

/-- **Classical zero-free region for unitary Hecke L-functions**: there exists an absolute constant
`A > 0` such that for every number field `K` and every unitary Hecke character
`χ : HeckeCharacter K` (`χ.shift = 0`), there exists a positive constant `A_{K,χ} ≥ 1` such that:
1. `unitaryHeckeLFunctionC χ hχ s ≠ 0` for all `s` in the region
   `Re s ≥ 1 - A / ([K : ℚ] ^ 4 * log (A_{K,χ} * (|Im s| + 3)))` away from any pole
   (`∀ t : ℝ, χ = normPow K (I * t) → s ≠ 1 - I * t`), except possibly real points
   `s = σ ∈ [1 - A / ([K : ℚ] ^ 4 * log (A_{K,χ} * 3)), 1)` when `χ` is quadratic (`χ ^ 2 = 1`);
2. On the real ray `σ ≥ 1 - A / ([K : ℚ] ^ 4 * log (A_{K,χ} * 3))` (away from `σ = 1` when
   `χ = 1`), there is at most one real zero, and any such zero forces `χ ^ 2 = 1`, satisfies
   `σ < 1`, and is simple (`deriv ≠ 0`). -/
theorem classical_zero_free_region_unitaryHeckeLFunctionC :
    ∃ A > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K]
      (χ : HeckeCharacter K) (hχ : χ.shift = 0),
      ∃ A_χ ≥ (1 : ℝ),
        (∀ s : ℂ,
          1 - A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * (|s.im| + 3))) ≤ s.re →
          (∀ t : ℝ, χ = normPow K (I * (t : ℂ)) → s ≠ 1 - I * (t : ℂ)) →
          (χ ^ 2 ≠ 1 ∨ s.im ≠ 0 ∨ 1 ≤ s.re) →
          unitaryHeckeLFunctionC χ hχ s ≠ 0) ∧
        (∀ σ₁ σ₂ : ℝ,
          1 - A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3)) ≤ σ₁ →
          1 - A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3)) ≤ σ₂ →
          (χ = 1 → σ₁ ≠ 1) → (χ = 1 → σ₂ ≠ 1) →
          unitaryHeckeLFunctionC χ hχ (σ₁ : ℂ) = 0 →
          unitaryHeckeLFunctionC χ hχ (σ₂ : ℂ) = 0 →
          σ₁ = σ₂) ∧
        (∀ σ : ℝ,
          1 - A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (A_χ * 3)) ≤ σ →
          (χ = 1 → σ ≠ 1) →
          unitaryHeckeLFunctionC χ hχ (σ : ℂ) = 0 →
          χ ^ 2 = 1 ∧ σ < 1 ∧ deriv (unitaryHeckeLFunctionC χ hχ) (σ : ℂ) ≠ 0) := by
  refine ⟨1 / (19200 * 1500 : ℝ), by norm_num, fun K _ _ χ hχ ↦ ?_⟩
  by_cases hsq_nt : ∀ t : ℝ, χ ^ 2 ≠ normPow K (I * (t : ℂ))
  · obtain ⟨A_χ, hA1, hno⟩ := zfr_case_sq_not_normPow χ hχ hsq_nt
    refine ⟨A_χ, hA1, fun s hs _ _ ↦ hno s hs,
      fun σ₁ _ hσ₁ _ _ _ h0 _ ↦ absurd h0 (hno (σ₁ : ℂ) (by simpa using hσ₁)),
      fun σ hσ _ h0 ↦ absurd h0 (hno (σ : ℂ) (by simpa using hσ))⟩
  · push Not at hsq_nt; obtain ⟨t₂, ht₂_eq⟩ := hsq_nt
    by_cases ht₂ : t₂ = 0
    · subst ht₂
      have hsq1 : χ ^ 2 = 1 := by simpa [normPow_zero] using ht₂_eq
      obtain ⟨A_χ, hA1, hno_im, huniq, hsimple⟩ := zfr_case_sq_eq_one χ hχ hsq1
      refine ⟨A_χ, hA1, fun s hs hne hdisj ↦ ?_, huniq,
        fun σ hσ hne1 h0 ↦ ⟨hsq1, hsimple σ hσ hne1 h0⟩⟩
      rcases hdisj.resolve_left (not_not.mpr hsq1) with him | hge
      · exact hno_im s hs him
      · by_cases h1 : χ = 1
        · subst h1
          have hs1 : s ≠ 1 := by simpa using hne 0 (by simp [normPow_zero])
          exact unitaryHeckeLFunctionC_one_ne_zero_of_one_le_re hge hs1
        · refine unitaryHeckeLFunctionC_ne_zero_of_one_le_re hχ (fun t ht ↦ ?_) hge
          have h2 : normPow K (I * ((2 * t : ℝ) : ℂ)) = normPow K (I * ((0 : ℝ) : ℂ)) := by
            rw [ofReal_zero, mul_zero, normPow_zero, ← hsq1, ht, sq, ← normPow_add]
            congr 1; push_cast; ring
          have ht0 : t = 0 := by linarith [normPow_I_mul_injective h2]
          subst ht0; simp only [ofReal_zero, mul_zero, normPow_zero] at ht; exact h1 ht
    · obtain ⟨A_χ, hA1, hno⟩ := zfr_case_sq_eq_normPow_nonzero χ hχ ht₂ ht₂_eq
      have hne_pole_real (σ : ℝ) : ∀ t : ℝ, χ = normPow K (I * (t : ℂ)) →
          (σ : ℂ) ≠ 1 - I * (t : ℂ) := fun t ht heq ↦ by
        have ht0 : t = 0 := by
          have := congrArg Complex.im heq; simp at this; linarith
        subst ht0
        have ht' : χ = 1 := by simpa [normPow_zero] using ht
        have h1 : (1 : HeckeCharacter K) = normPow K (I * (t₂ : ℂ)) := by
          simpa [ht'] using ht₂_eq
        exact ht₂ (normPow_I_mul_injective
          (show normPow K (I * (t₂ : ℂ)) = normPow K (I * ((0 : ℝ) : ℂ)) by
            rw [ofReal_zero, mul_zero, normPow_zero]; exact h1.symm))
      exact ⟨A_χ, hA1, fun s hs hne _ ↦ hno s hs hne,
        fun σ₁ _ hσ₁ _ _ _ h0 _ ↦
          absurd h0 (hno (σ₁ : ℂ) (by simpa using hσ₁) (hne_pole_real σ₁)),
        fun σ hσ _ h0 ↦ absurd h0 (hno (σ : ℂ) (by simpa using hσ) (hne_pole_real σ))⟩

/-- Nonvanishing on `Re s ≥ 1` (away from `s = 1` when `χ = 1`) for the Hecke L-function of a
finite-order ray class character. -/
private lemma unitaryHeckeLFunctionC_ofRayClassCharacter_ne_zero_of_one_le_re
    {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 ≤ s.re)
    (hne1 : ofRayClassCharacter 𝔪 η = 1 → s ≠ 1) :
    unitaryHeckeLFunctionC (ofRayClassCharacter 𝔪 η) (shift_ofRayClassCharacter η) s ≠ 0 := by
  set χ := ofRayClassCharacter 𝔪 η
  by_cases h1 : χ = 1
  · rw [unitaryHeckeLFunctionC_congr_char h1 (shift_ofRayClassCharacter η) shift_one]
    exact unitaryHeckeLFunctionC_one_ne_zero_of_one_le_re hs (hne1 h1)
  · refine unitaryHeckeLFunctionC_ne_zero_of_one_le_re (shift_ofRayClassCharacter η)
      (fun t ht ↦ ?_) hs
    obtain ⟨n, hn_pos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isFiniteOrder_ofRayClassCharacter η)
    have hpow_norm (k : ℕ) (z : ℂ) : (normPow K z) ^ k = normPow K ((k : ℂ) * z) := by
      induction k with
      | zero => simp [normPow_zero]
      | succ m ih => rw [pow_succ, ih, ← normPow_add]; congr 1; push_cast; ring
    have hnt : normPow K (I * (((n : ℝ) * t : ℝ) : ℂ)) = normPow K (I * ((0 : ℝ) : ℂ)) := by
      rw [ofReal_zero, mul_zero, normPow_zero, ← hpow, ht, hpow_norm]
      congr 1; push_cast; ring
    have ht0 : t = 0 := (mul_eq_zero.mp (normPow_I_mul_injective hnt)).resolve_left
      (Nat.cast_ne_zero.mpr hn_pos.ne')
    subst ht0
    simp only [ofReal_zero, mul_zero, normPow_zero] at ht
    exact h1 ht

section RayClassTransport

variable {K₁ K₂ : Type*} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]

omit [NumberField K₁] [NumberField K₂] in
private lemma comap_mapRingEquiv_symm_eq_map (e : K₁ ≃+* K₂) (I : Ideal (𝓞 K₁)) :
    Ideal.comap (RingOfIntegers.mapRingEquiv e.symm : 𝓞 K₂ →+* 𝓞 K₁) I =
      Ideal.map (RingOfIntegers.mapRingEquiv e : 𝓞 K₁ →+* 𝓞 K₂) I := by
  rw [← RingOfIntegers.mapRingEquiv_symm, Ideal.comap_symm]

private def mapModulus (e : K₁ ≃+* K₂) (𝔪 : Modulus K₁) : Modulus K₂ where
  finitePart := Ideal.comap (RingOfIntegers.mapRingEquiv e.symm) 𝔪.finitePart
  finitePart_ne_bot :=
    (Ideal.comap_mapRingEquiv_eq_bot_iff 𝔪.finitePart e.symm).not.mpr 𝔪.finitePart_ne_bot
  infinitePart := 𝔪.infinitePart.map (InfinitePlace.realEquivOfRingEquiv e).toEmbedding

private lemma mapModulus_symm_mapModulus (e : K₁ ≃+* K₂) (𝔪 : Modulus K₁) :
    mapModulus e.symm (mapModulus e 𝔪) = 𝔪 := by
  refine Modulus.ext ?_ ?_
  · change Ideal.comap (RingOfIntegers.mapRingEquiv e : 𝓞 K₁ →+* 𝓞 K₂)
        (Ideal.comap (RingOfIntegers.mapRingEquiv e.symm : 𝓞 K₂ →+* 𝓞 K₁) 𝔪.finitePart) =
      𝔪.finitePart
    rw [Ideal.comap_mapRingEquiv_trans, RingEquiv.self_trans_symm, Ideal.comap_mapRingEquiv_refl]
  · ext w
    simp [mapModulus]

private lemma mapModulus_dvd_mapModulus (e : K₁ ≃+* K₂) {𝔪 𝔫 : Modulus K₁} (h : 𝔪 ∣ 𝔫) :
    mapModulus e 𝔪 ∣ mapModulus e 𝔫 := by
  rw [Modulus.dvd_iff] at h ⊢
  exact ⟨Ideal.dvd_iff_le.mpr (Ideal.comap_mono (Ideal.dvd_iff_le.mp h.1)),
    Finset.map_subset_map.mpr h.2⟩

private lemma mem_integralIdealsPrimeTo_mapModulus_iff (e : K₁ ≃+* K₂) (𝔪 : Modulus K₁)
    (I : Ideal (𝓞 K₁)) :
    Ideal.comap (RingOfIntegers.mapRingEquiv e.symm) I ∈
        integralIdealsPrimeTo (mapModulus e 𝔪) ↔
      I ∈ integralIdealsPrimeTo 𝔪 := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.mem_integralIdealsPrimeTo,
    Modulus.isCoprimeTo_iff_sup_eq_top, Modulus.isCoprimeTo_iff_sup_eq_top]
  dsimp only [mapModulus]
  rw [ne_eq, ne_eq, Ideal.comap_mapRingEquiv_eq_bot_iff, comap_mapRingEquiv_symm_eq_map,
    comap_mapRingEquiv_symm_eq_map, ← Ideal.map_sup, ← comap_mapRingEquiv_symm_eq_map,
    Ideal.eq_top_iff_one, Ideal.eq_top_iff_one, Ideal.mem_comap, map_one]

private def mapIntegralIdealsPrimeTo (e : K₁ ≃+* K₂) (𝔪 : Modulus K₁) :
    integralIdealsPrimeTo 𝔪 ≃* integralIdealsPrimeTo (mapModulus e 𝔪) where
  toFun I := ⟨Ideal.comap (RingOfIntegers.mapRingEquiv e.symm) I.val,
    (mem_integralIdealsPrimeTo_mapModulus_iff e 𝔪 I.val).mpr I.property⟩
  invFun J := ⟨Ideal.comap (RingOfIntegers.mapRingEquiv e) J.val, by
    rw [← mem_integralIdealsPrimeTo_mapModulus_iff e 𝔪, Ideal.comap_mapRingEquiv_trans,
      RingEquiv.symm_trans_self, Ideal.comap_mapRingEquiv_refl]
    exact J.property⟩
  left_inv I := Subtype.ext <| by
    change Ideal.comap (RingOfIntegers.mapRingEquiv e : 𝓞 K₁ →+* 𝓞 K₂)
        (Ideal.comap (RingOfIntegers.mapRingEquiv e.symm : 𝓞 K₂ →+* 𝓞 K₁) I.val) = I.val
    rw [Ideal.comap_mapRingEquiv_trans, RingEquiv.self_trans_symm, Ideal.comap_mapRingEquiv_refl]
  right_inv J := Subtype.ext <| by
    change Ideal.comap (RingOfIntegers.mapRingEquiv e.symm : 𝓞 K₂ →+* 𝓞 K₁)
        (Ideal.comap (RingOfIntegers.mapRingEquiv e : 𝓞 K₁ →+* 𝓞 K₂) J.val) = J.val
    rw [Ideal.comap_mapRingEquiv_trans, RingEquiv.symm_trans_self, Ideal.comap_mapRingEquiv_refl]
  map_mul' I J := Subtype.ext <| by
    change Ideal.comap (RingOfIntegers.mapRingEquiv e.symm : 𝓞 K₂ →+* 𝓞 K₁) (I.val * J.val) =
      Ideal.comap (RingOfIntegers.mapRingEquiv e.symm : 𝓞 K₂ →+* 𝓞 K₁) I.val *
        Ideal.comap (RingOfIntegers.mapRingEquiv e.symm : 𝓞 K₂ →+* 𝓞 K₁) J.val
    simp only [comap_mapRingEquiv_symm_eq_map, Ideal.map_mul]

omit [NumberField K₁] [NumberField K₂] in
private lemma embedding_of_isReal_realEquivOfRingEquiv (e : K₁ ≃+* K₂)
    (w₁ : {w : InfinitePlace K₁ // w.IsReal}) (x : K₂) :
    InfinitePlace.embedding_of_isReal (InfinitePlace.realEquivOfRingEquiv e w₁).property x =
      InfinitePlace.embedding_of_isReal w₁.property (e.symm x) := by
  have hcoe : (InfinitePlace.realEquivOfRingEquiv e w₁ : InfinitePlace K₂) =
      InfinitePlace.equivOfRingEquiv e w₁.val := InfinitePlace.coe_realEquivOfRingEquiv e w₁
  have h : ∀ {v : InfinitePlace K₂} (hv : v.IsReal), v = InfinitePlace.equivOfRingEquiv e w₁.val →
      InfinitePlace.embedding_of_isReal hv x =
        InfinitePlace.embedding_of_isReal w₁.property (e.symm x) := by
    rintro _ hv rfl
    rw [InfinitePlace.embedding_of_isReal_equivOfRingEquiv, RingHom.comp_apply, RingHom.coe_coe]
  exact h _ hcoe

private lemma idealClass_mapIntegralIdealsPrimeTo_eq_one_of (e : K₁ ≃+* K₂) (𝔪 : Modulus K₁)
    {I : integralIdealsPrimeTo 𝔪} (hI : idealClass 𝔪 I = 1) :
    idealClass (mapModulus e 𝔪) (mapIntegralIdealsPrimeTo e 𝔪 I) = 1 := by
  rw [idealClass_eq_one_iff_exists_generator] at hI ⊢
  obtain ⟨α, hα1, hαpos, hspan⟩ := hI
  refine ⟨RingOfIntegers.mapRingEquiv e α, ?_, ?_, ?_⟩
  · change RingOfIntegers.mapRingEquiv e.symm (RingOfIntegers.mapRingEquiv e α - 1) ∈ 𝔪.finitePart
    simpa [map_sub, map_one] using hα1
  · intro w hw
    simp only [mapModulus, Finset.mem_map, Equiv.coe_toEmbedding] at hw
    obtain ⟨w₁, hw₁, rfl⟩ := hw
    have hcoe : algebraMap (𝓞 K₂) K₂ (RingOfIntegers.mapRingEquiv e α) =
        e (algebraMap (𝓞 K₁) K₁ α) := rfl
    rw [embedding_of_isReal_realEquivOfRingEquiv, hcoe, e.symm_apply_apply]
    exact hαpos w₁ hw₁
  · change Ideal.comap (RingOfIntegers.mapRingEquiv e.symm) I.val =
      Ideal.span {RingOfIntegers.mapRingEquiv e α}
    rw [comap_mapRingEquiv_symm_eq_map, hspan, Ideal.map_span, Set.image_singleton,
      RingHom.coe_coe]

private lemma idealClass_mapIntegralIdealsPrimeTo_symm_eq_one_of (e : K₁ ≃+* K₂) (𝔪 : Modulus K₁)
    {J : integralIdealsPrimeTo (mapModulus e 𝔪)} (hJ : idealClass (mapModulus e 𝔪) J = 1) :
    idealClass 𝔪 ((mapIntegralIdealsPrimeTo e 𝔪).symm J) = 1 := by
  rw [idealClass_eq_one_iff_exists_generator] at hJ ⊢
  obtain ⟨β, hβ1, hβpos, hspan⟩ := hJ
  refine ⟨RingOfIntegers.mapRingEquiv e.symm β, ?_, ?_, ?_⟩
  · dsimp only [mapModulus] at hβ1
    rw [Ideal.mem_comap, RingHom.coe_coe, map_sub, map_one] at hβ1
    exact hβ1
  · intro w₁ hw₁
    have hw₂ : InfinitePlace.realEquivOfRingEquiv e w₁ ∈ (mapModulus e 𝔪).infinitePart :=
      Finset.mem_map.mpr ⟨w₁, hw₁, rfl⟩
    have hpos := hβpos _ hw₂
    have hcoe : algebraMap (𝓞 K₁) K₁ (RingOfIntegers.mapRingEquiv e.symm β) =
        e.symm (algebraMap (𝓞 K₂) K₂ β) := rfl
    rw [embedding_of_isReal_realEquivOfRingEquiv] at hpos
    rwa [hcoe]
  · change Ideal.comap (RingOfIntegers.mapRingEquiv e) J.val =
      Ideal.span {RingOfIntegers.mapRingEquiv e.symm β}
    have h1 := comap_mapRingEquiv_symm_eq_map e.symm J.val
    simp only [RingEquiv.symm_symm] at h1
    rw [h1, hspan, Ideal.map_span, Set.image_singleton, RingHom.coe_coe]

private def mapRayClassGroup (e : K₁ ≃+* K₂) (𝔪 : Modulus K₁) :
    RayClassGroup 𝔪 ≃* RayClassGroup (mapModulus e 𝔪) where
  toFun := idealClassLift ((idealClass (mapModulus e 𝔪)).comp (mapIntegralIdealsPrimeTo e 𝔪))
    (fun _ hI ↦ idealClass_mapIntegralIdealsPrimeTo_eq_one_of e 𝔪 hI)
  invFun := idealClassLift ((idealClass 𝔪).comp (mapIntegralIdealsPrimeTo e 𝔪).symm)
    (fun _ hJ ↦ idealClass_mapIntegralIdealsPrimeTo_symm_eq_one_of e 𝔪 hJ)
  left_inv c := by
    obtain ⟨I, rfl⟩ := idealClass_surjective 𝔪 c
    simp [idealClassLift_idealClass]
  right_inv c := by
    obtain ⟨J, rfl⟩ := idealClass_surjective (mapModulus e 𝔪) c
    simp [idealClassLift_idealClass]
  map_mul' := map_mul _

private lemma mapRayClassGroup_idealClass (e : K₁ ≃+* K₂) (𝔪 : Modulus K₁)
    (I : integralIdealsPrimeTo 𝔪) :
    mapRayClassGroup e 𝔪 (idealClass 𝔪 I) =
      idealClass (mapModulus e 𝔪) (mapIntegralIdealsPrimeTo e 𝔪 I) :=
  idealClassLift_idealClass _ _ I

private lemma mapRayClassGroup_symm_idealClass (e : K₁ ≃+* K₂) (𝔪 : Modulus K₁)
    (J : integralIdealsPrimeTo (mapModulus e 𝔪)) :
    (mapRayClassGroup e 𝔪).symm (idealClass (mapModulus e 𝔪) J) =
      idealClass 𝔪 ((mapIntegralIdealsPrimeTo e 𝔪).symm J) :=
  idealClassLift_idealClass _ _ J

private def mapRayClassCharacter (e : K₁ ≃+* K₂) {𝔪 : Modulus K₁} (χ : RayClassCharacter 𝔪) :
    RayClassCharacter (mapModulus e 𝔪) :=
  χ.comp (mapRayClassGroup e 𝔪).symm.toMonoidHom

private lemma isPrimitive_mapRayClassCharacter (e : K₁ ≃+* K₂) {𝔪 : Modulus K₁}
    {χ : RayClassCharacter 𝔪} (hχ : χ.IsPrimitive) :
    (mapRayClassCharacter e χ).IsPrimitive := by
  rw [RayClassCharacter.isPrimitive_iff] at hχ ⊢
  intro 𝔫₂ h₂ ψ₂ hψ₂
  set 𝔫₁ := mapModulus e.symm 𝔫₂
  have h₁ : 𝔫₁ ∣ 𝔪 := by
    rw [← mapModulus_symm_mapModulus e 𝔪]
    exact mapModulus_dvd_mapModulus e.symm h₂
  set ψ₁ : RayClassCharacter 𝔫₁ := mapRayClassCharacter e.symm ψ₂
  have hind : ψ₁.induced h₁ = χ := by
    refine RayClassCharacter.ext fun I ↦ ?_
    simp only [RayClassCharacter.onIdeals_apply, RayClassCharacter.induced_apply,
      classMap_idealClass]
    have h2I : ψ₂ (classMap h₂ (mapRayClassGroup e 𝔪 (idealClass 𝔪 I))) = χ (idealClass 𝔪 I) := by
      have := DFunLike.congr_fun hψ₂ (mapRayClassGroup e 𝔪 (idealClass 𝔪 I))
      simpa [mapRayClassCharacter] using this
    rw [← h2I, mapRayClassGroup_idealClass, classMap_idealClass]
    dsimp only [ψ₁, mapRayClassCharacter]
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, mapRayClassGroup_symm_idealClass]
    congr 2
    exact Subtype.ext (by simp [mapIntegralIdealsPrimeTo, coe_integralIdealsPrimeToInclusion])
  have h_eq := hχ 𝔫₁ h₁ ψ₁ hind
  have h_map := congrArg (mapModulus e) h_eq
  rwa [show mapModulus e 𝔫₁ = 𝔫₂ from mapModulus_symm_mapModulus e.symm 𝔫₂] at h_map

private lemma heckeLFunctionC_mapRayClassCharacter (e : K₁ ≃+* K₂) {𝔪 : Modulus K₁}
    (χ : RayClassCharacter 𝔪) :
    heckeLFunctionC (mapRayClassCharacter e χ) = heckeLFunctionC χ := by
  rw [heckeLFunctionC_def, heckeLFunctionC_def]
  congr 1; congr 1
  ext n
  rw [← TauCeti.normCoeff_map K₁ e]
  refine congrArg (fun f ↦ TauCeti.normCoeff K₂ f n) ?_
  ext J
  have hJ_ne : Ideal.comap (RingOfIntegers.mapRingEquiv e : 𝓞 K₁ →+* 𝓞 K₂) J.val ≠ ⊥ :=
    (Ideal.comap_mapRingEquiv_eq_bot_iff J.val e).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp J.property)
  rw [IdealArithmeticFunction.map_apply, IdealArithmeticFunction.zeroExtend_of_ne _ hJ_ne,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    RayClassCharacter.val_toUnitaryIdealWeight, RayClassCharacter.val_toUnitaryIdealWeight,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
  have hprime_iff : Ideal.IsPrimeTo J.val (mapModulus e 𝔪).support ↔
      Ideal.IsPrimeTo (Ideal.comap (RingOfIntegers.mapRingEquiv e : 𝓞 K₁ →+* 𝓞 K₂) J.val)
        𝔪.support := by
    have h1 := mem_integralIdealsPrimeTo_mapModulus_iff e 𝔪
      (Ideal.comap (RingOfIntegers.mapRingEquiv e : 𝓞 K₁ →+* 𝓞 K₂) J.val)
    rw [Ideal.comap_mapRingEquiv_trans, RingEquiv.symm_trans_self,
      Ideal.comap_mapRingEquiv_refl] at h1
    simpa only [NumberFieldArithmetic.mem_integralIdealsAway_iff, Ideal.isPrimeTo_iff,
      Finset.mem_coe] using h1
  by_cases hJ : Ideal.IsPrimeTo J.val (mapModulus e 𝔪).support
  · have hJ' := hprime_iff.mp hJ
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hJ,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hJ',
      RayClassCharacter.onIdeals_apply, RayClassCharacter.onIdeals_apply]
    change (χ ((mapRayClassGroup e 𝔪).symm (idealClass (mapModulus e 𝔪) _)) : ℂ) = _
    congr 2
    exact mapRayClassGroup_symm_idealClass e 𝔪 _
  · have hJ' := mt hprime_iff.mpr hJ
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hJ,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hJ']

end RayClassTransport

/-- **Explicit-conductor classical zero-free region for finite-order Hecke characters**: for a ray
class character `η` of modulus `𝔪` on any number field `K`, the analytic conductor constant
can be taken explicitly as `Q_χ = |d_K| * N(f_χ)` (with `[K : ℚ]` absorbed into the `[K : ℚ] ^ 4`
denominator), obtained by bridging `HeckeMaster.heckeTate_master_proof` via
`unitaryHeckeLFunctionC_ofRayClassCharacter`. Nonvanishing holds on the full closed zero-free
region `Re s ≥ 1 - A / ([K : ℚ] ^ 4 * log (Q_χ * (|Im s| + 3)))` away from `s = 1` when `χ = 1`,
except for at most one simple real zero `σ ∈ [1 - A / ([K : ℚ] ^ 4 * log (Q_χ * 3)), 1)` when
`χ ^ 2 = 1`. -/
theorem classical_zero_free_region_rayClassCharacter :
    ∃ A > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K]
      (𝔪 : Modulus K) (η : RayClassCharacter 𝔪),
      let χ := ofRayClassCharacter 𝔪 η
      let ψ := PrimitiveRayClassCharacter.of η
      let Q_χ : ℝ := ((NumberField.discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart : ℕ)
      (∀ s : ℂ,
        1 - A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * (|s.im| + 3))) ≤ s.re →
        (χ = 1 → s ≠ 1) →
        (χ ^ 2 ≠ 1 ∨ s.im ≠ 0 ∨ 1 ≤ s.re) →
        unitaryHeckeLFunctionC χ (shift_ofRayClassCharacter η) s ≠ 0) ∧
      (∀ σ₁ σ₂ : ℝ,
        1 - A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * 3)) ≤ σ₁ →
        1 - A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * 3)) ≤ σ₂ →
        (χ = 1 → σ₁ ≠ 1) → (χ = 1 → σ₂ ≠ 1) →
        unitaryHeckeLFunctionC χ (shift_ofRayClassCharacter η) (σ₁ : ℂ) = 0 →
        unitaryHeckeLFunctionC χ (shift_ofRayClassCharacter η) (σ₂ : ℂ) = 0 →
        σ₁ = σ₂) ∧
      (∀ σ : ℝ,
        1 - A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * 3)) ≤ σ →
        (χ = 1 → σ ≠ 1) →
        unitaryHeckeLFunctionC χ (shift_ofRayClassCharacter η) (σ : ℂ) = 0 →
        χ ^ 2 = 1 ∧ σ < 1 ∧
          deriv (unitaryHeckeLFunctionC χ (shift_ofRayClassCharacter η)) (σ : ℂ) ≠ 0) := by
  obtain ⟨_, _, ⟨c_ZFR, hc_ZFR, _, _, hZFR⟩, _, _, _, _⟩ := heckeTate_master_proof.{0, 0}
  set A : ℝ := min (c_ZFR / 4) (1 / 2)
  have hA_pos : 0 < A := lt_min (by linarith) (by norm_num)
  refine ⟨A, hA_pos, fun K _ _ 𝔪 η ↦ ?_⟩
  intro χ ψ Q_χ
  -- Descend `(K, ψ)` to `K₀ = Shrink.{0} K : Type` along the canonical field isomorphism.
  let _ : Small.{0} K := small_of_injective (Module.finBasis ℚ K).equivFun.injective
  let e : K ≃+* Shrink.{0} K := (Shrink.ringEquiv K).symm
  let e_alg : K ≃ₐ[ℚ] Shrink.{0} K := AlgEquiv.ofCommutes e fun q ↦ by simp
  have _ : CharZero (Shrink.{0} K) := charZero_of_inj_zero fun n hn ↦
    Nat.cast_eq_zero.mp (by rw [← map_natCast e.symm, hn, map_zero])
  have _ : FiniteDimensional ℚ (Shrink.{0} K) := Module.Finite.equiv e_alg.toLinearEquiv
  have _ : NumberField (Shrink.{0} K) := {}
  let ψ₀ : PrimitiveRayClassCharacter (Shrink.{0} K) :=
    ⟨mapModulus e ψ.conductor, mapRayClassCharacter e ψ.character,
      isPrimitive_mapRayClassCharacter e ψ.isPrimitive⟩
  have hL_eq : unitaryHeckeLFunctionC χ (shift_ofRayClassCharacter η) =
      heckeLFunctionC ψ₀.character :=
    (unitaryHeckeLFunctionC_ofRayClassCharacter η).trans
      (heckeLFunctionC_mapRayClassCharacter e ψ.character).symm
  have hdiscr : NumberField.discr (Shrink.{0} K) = NumberField.discr K :=
    (NumberField.discr_eq_discr_of_ringEquiv K e).symm
  have hdeg : Module.finrank ℚ (Shrink.{0} K) = Module.finrank ℚ K :=
    e_alg.toLinearEquiv.finrank_eq.symm
  have habsNorm : Ideal.absNorm ψ₀.conductor.finitePart = Ideal.absNorm ψ.conductor.finitePart :=
    Ideal.absNorm_comap_of_ringEquiv (RingOfIntegers.mapRingEquiv e.symm) ψ.conductor.finitePart
  have hQ_ge1 : (1 : ℝ) ≤ Q_χ := by
    dsimp only [Q_χ]
    exact_mod_cast Nat.mul_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ψ.conductor.finitePart_ne_zero))
  have hL_ge1 (t : ℝ) : 1 ≤ (Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * (|t| + 3)) := by
    have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ 4 :=
      one_le_pow₀ (Nat.one_le_cast.mpr Module.finrank_pos)
    have hlog : 1 ≤ Real.log (Q_χ * (|t| + 3)) := by
      rw [Real.log_mul (by linarith) (by positivity)]
      linarith [Real.log_nonneg hQ_ge1, one_le_log_abs_add_three t]
    exact one_le_mul_of_one_le_of_one_le hd1 hlog
  have hpos_of_reg {x t : ℝ}
      (hx : 1 - A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * (|t| + 3))) ≤ x) : 0 < x := by
    have hA_half : A ≤ 1 / 2 := min_le_right _ _
    have hdiv : A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * (|t| + 3))) ≤ 1 / 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hL_ge1 t))]; nlinarith [hL_ge1 t]
    linarith
  have hlog_cmp (t : ℝ) :
      Real.log ((((NumberField.discr (Shrink.{0} K)).natAbs *
          Ideal.absNorm ψ₀.conductor.finitePart *
          (Module.finrank ℚ (Shrink.{0} K)) ^ (Module.finrank ℚ (Shrink.{0} K)) : ℕ) : ℝ) *
        (|t| + 3) ^ Module.finrank ℚ (Shrink.{0} K)) ≤
      2 * ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * (|t| + 3))) := by
    rw [hdiscr, habsNorm, hdeg]
    set d : ℕ := Module.finrank ℚ K
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
    have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlog3 : (1 : ℝ) ≤ Real.log (|t| + 3) := one_le_log_abs_add_three t
    have hlogQ_nn : 0 ≤ Real.log Q_χ := Real.log_nonneg hQ_ge1
    have hcast : (((NumberField.discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart *
          d ^ d : ℕ) : ℝ) = Q_χ * (d : ℝ) ^ d := by dsimp only [Q_χ]; push_cast; ring
    rw [hcast, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity)]
    have hd2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
    have hd_le_d4 : (d : ℝ) ≤ (d : ℝ) ^ 4 := le_self_pow₀ hd1 (by norm_num)
    have h1_le_d4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd1
    have hdd : (d : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hterm1 : Real.log Q_χ ≤ (d : ℝ) ^ 4 * Real.log Q_χ :=
      le_mul_of_one_le_left hlogQ_nn h1_le_d4
    have hterm2 : (d : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) ^ 4 * Real.log (|t| + 3) := by nlinarith
    have hterm3 : (d : ℝ) * Real.log (|t| + 3) ≤ (d : ℝ) ^ 4 * Real.log (|t| + 3) :=
      mul_le_mul_of_nonneg_right hd_le_d4 (by linarith)
    linarith
  have hden_pos (t : ℝ) :
      0 < Real.log ((((NumberField.discr (Shrink.{0} K)).natAbs *
          Ideal.absNorm ψ₀.conductor.finitePart *
          (Module.finrank ℚ (Shrink.{0} K)) ^ (Module.finrank ℚ (Shrink.{0} K)) : ℕ) : ℝ) *
        (|t| + 3) ^ Module.finrank ℚ (Shrink.{0} K)) := by
    rw [hdiscr, habsNorm, hdeg]
    have h1 : (1 : ℝ) ≤ (((NumberField.discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
        (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ψ.conductor.finitePart_ne_zero)))
        (Nat.pow_pos Module.finrank_pos)
    have h2 : (1 : ℝ) < (|t| + 3) ^ Module.finrank ℚ K :=
      one_lt_pow₀ (by linarith [abs_nonneg t]) Module.finrank_pos.ne'
    exact Real.log_pos (by nlinarith)
  have hbound_lt (t : ℝ) :
      A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * (|t| + 3))) <
        c_ZFR / Real.log ((((NumberField.discr (Shrink.{0} K)).natAbs *
          Ideal.absNorm ψ₀.conductor.finitePart *
          (Module.finrank ℚ (Shrink.{0} K)) ^ (Module.finrank ℚ (Shrink.{0} K)) : ℕ) : ℝ) *
        (|t| + 3) ^ Module.finrank ℚ (Shrink.{0} K)) := by
    have hle : (c_ZFR / 2) / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * (|t| + 3))) ≤
        c_ZFR / Real.log ((((NumberField.discr (Shrink.{0} K)).natAbs *
          Ideal.absNorm ψ₀.conductor.finitePart *
          (Module.finrank ℚ (Shrink.{0} K)) ^ (Module.finrank ℚ (Shrink.{0} K)) : ℕ) : ℝ) *
        (|t| + 3) ^ Module.finrank ℚ (Shrink.{0} K)) := by
      rw [div_div, mul_comm 2]
      exact div_le_div_of_nonneg_left hc_ZFR.le (hden_pos t)
        (by rw [mul_comm _ 2]; exact hlog_cmp t)
    exact (div_lt_div_of_pos_right (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      (lt_of_lt_of_le zero_lt_one (hL_ge1 t))).trans_le hle
  obtain ⟨_, _, exc, hexc_spec, hexc_other⟩ := hZFR (Shrink.{0} K) ψ₀.conductor
  have hprim_self : PrimitiveRayClassCharacter.of ψ₀.character = ψ₀ :=
    PrimitiveRayClassCharacter.of_character ψ₀
  have hreal_iff : ClassFieldTheory.IsRealGaloisChar ψ₀.character → χ ^ 2 = 1 := by
    intro hr
    have hψ_sq : ψ.character ^ 2 = 1 := by
      apply MonoidHom.ext; intro c
      have h1 := DFunLike.congr_fun ((ClassFieldTheory.isRealGaloisChar_iff _).mp hr)
        (mapRayClassGroup e ψ.conductor c)
      simpa [ψ₀, mapRayClassCharacter, sq] using h1
    have hχ_eq : χ = ofRayClassCharacter ψ.conductor ψ.character := by
      dsimp only [χ, ψ]; conv_lhs => rw [← PrimitiveRayClassCharacter.induced_character_of η]
      exact ofRayClassCharacter_induced _ _
    rw [hχ_eq, sq, ← map_mul, ← sq, hψ_sq, map_one]
  have hreal_exc {σ : ℝ}
      (hreg : 1 - A / ((Module.finrank ℚ K : ℝ) ^ 4 * Real.log (Q_χ * 3)) ≤ σ)
      (hne1 : χ = 1 → σ ≠ 1)
      (hz : unitaryHeckeLFunctionC χ (shift_ofRayClassCharacter η) (σ : ℂ) = 0) :
      σ < 1 ∧ exc = some (ψ₀.character, σ) := by
    have hlt1 : σ < 1 := by
      by_contra hge; push Not at hge
      exact unitaryHeckeLFunctionC_ofRayClassCharacter_ne_zero_of_one_le_re η (by simpa using hge)
        (fun h1 heq ↦ hne1 h1 (ofReal_injective (by simpa using heq))) hz
    have hpos : 0 < σ := hpos_of_reg (t := 0) (by simpa using hreg)
    rw [hL_eq] at hz
    refine ⟨hlt1, ?_⟩
    by_contra hne
    have hlow := hexc_other ψ₀.character (σ : ℂ)
      ((mem_criticalStrip_iff _).mpr ⟨by simpa, by simpa⟩)
      (by rwa [hprim_self]) (Or.inl (by simpa using hne))
    have hb := hbound_lt 0; simp only [abs_zero, zero_add] at hb
    simp only [ofReal_re, ofReal_im] at hlow
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro s hs_reg hs_ne1 hdisj hzero
    by_cases hs1 : s.re < 1
    · have hs0 : 0 < s.re := hpos_of_reg hs_reg
      rw [hL_eq] at hzero
      have hnot : exc ≠ some (ψ₀.character, s.re) ∨ s.im ≠ 0 := by
        rcases hdisj with hnsq | him | hge
        · exact Or.inl fun h ↦ hnsq (hreal_iff (hexc_spec ψ₀.character s.re h).1)
        · exact Or.inr him
        · linarith
      have hlow := hexc_other ψ₀.character s ((mem_criticalStrip_iff s).mpr ⟨hs0, hs1⟩)
        (by rwa [hprim_self]) hnot
      linarith [hbound_lt s.im]
    · push Not at hs1
      exact unitaryHeckeLFunctionC_ofRayClassCharacter_ne_zero_of_one_le_re η hs1 hs_ne1 hzero
  · intro σ₁ σ₂ h1reg h2reg h1ne1 h2ne1 h1z h2z
    have he1 := (hreal_exc h1reg h1ne1 h1z).2
    have he2 := (hreal_exc h2reg h2ne1 h2z).2
    exact (Prod.mk.inj (Option.some.inj (he1.symm.trans he2))).2
  · intro σ hreg hne1 hz
    obtain ⟨hlt1, he⟩ := hreal_exc hreg hne1 hz
    obtain ⟨hreal, _, _, _, hder⟩ := hexc_spec ψ₀.character σ he
    rw [hprim_self] at hder
    exact ⟨hreal_iff hreal, hlt1, by rwa [hL_eq]⟩

end ZeroFreeMain

end HeckeAnalytic
