/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskCoefficient.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity

import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

/-!
# Hardy Space Coefficient Multiplier Inequality

This module establishes the $\ell^2 \to H^p(\mathbb{D})$ coefficient multiplier inequality for
$2 \le p < \infty$: the diagonal multiplier $k^{1/p - 1/2}$ maps $\ell^2$ boundedly into
`Complex.DiskHardySpace p`. At $p = 2$ this follows from Parseval's identity in $H^2(\mathbb{D})$
(`Complex.DiskHardySpace.parseval_diskHardySpace_two`); for $p > 2$ it follows by combining the
Abel-summation kernel estimate (`Complex.norm_sum_rpow_mul_exp_le`) with the one-dimensional
Hardy--Littlewood--Sobolev inequality (`TauCeti.exists_eLpNorm_rieszPotential_le`).

## Main declarations

* `Complex.DiskHardySpace.exists_pos_norm_sum_rpow_mul_monomial_le`: existence of a positive
  constant $C_p > 0$ depending only on $p \ge 2$ such that
  $\|\sum_{k=1}^n c_k k^{1/p - 1/2} z^k\|_{H^p} \le C_p (\sum_{k=1}^n |c_k|^2)^{1/2}$.
* `Complex.DiskHardySpace.hardyCoeffMultiplierConst`: canonical choice of the multiplier constant
  $C_p > 0$ (`Complex.DiskHardySpace.hardyCoeffMultiplierConst_pos`).
* `Complex.DiskHardySpace.norm_sum_rpow_mul_monomial_le`: explicit bound using
  `Complex.DiskHardySpace.hardyCoeffMultiplierConst`.
* `Complex.DiskHardySpace.norm_mkOfDifferentiableOn_sum_rpow_mul_pow_le`: pointwise polynomial
  `mkOfDifferentiableOn` variant.
* `Complex.DiskHardySpace.norm_sum_rpow_mul_monomial_fin_le`: `Fin n → ℂ` indexed variant.

## References

* Mostafa Hassanlou, Hamid Vaezi, *Weighted composition operators on weak vector-valued weighted
  Bergman spaces and Hardy spaces*, arXiv:1211.6399 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex.DiskHardySpace

private lemma sum_smul_monomial_apply_of_mem {p : ℝ} [Fact (1 ≤ p)] (s : Finset ℕ)
    (a : ℕ → ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑ k ∈ s, a k • monomial p k) z = ∑ k ∈ s, a k * z ^ k := by
  rw [← evalCLM_apply p z hz, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, evalCLM_apply, smul_eq_mul, monomial_apply_of_mem k hz]

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ φ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [two_mul]
  · have hmI : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun φ ↦
      ((m : ℂ) * Complex.I)⁻¹ * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)
    have hderiv : ∀ φ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)) φ := fun φ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (m : ℂ) * (x : ℂ) * Complex.I)
          ((m : ℂ) * Complex.I) φ := by
        have h0 := (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul ((m : ℂ) * Complex.I)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h0
      have h2 := h1.cexp.const_mul (((m : ℂ) * Complex.I)⁻¹)
      convert h2 using 1
      rw [mul_left_comm (((m : ℂ) * Complex.I)⁻¹) (Complex.exp _) ((m : ℂ) * Complex.I),
        mul_assoc, inv_mul_cancel₀ hmI, mul_one]
    have hcont : Continuous (fun φ : ℝ ↦ Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hexp : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [show (m : ℂ) * (Real.pi : ℂ) * Complex.I =
          (m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hexp]

private lemma trigSum_conv_eq (n : ℕ) (α : ℝ) (c : ℕ → ℂ) (θ : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ φ in (-Real.pi)..Real.pi,
      (∑ k ∈ Finset.Icc 1 n, c k * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)) *
      (∑ j ∈ Finset.Icc 1 n, (((j : ℝ) ^ (-α) : ℝ) : ℂ) *
        Complex.exp ((j : ℂ) * ((θ - φ : ℝ) : ℂ) * Complex.I)) =
      ∑ k ∈ Finset.Icc 1 n, c k * (((k : ℝ) ^ (-α) : ℝ) : ℂ) *
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
  let term : ℕ → ℕ → ℝ → ℂ := fun k j φ ↦
    (c k * (((j : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (φ : ℂ) * Complex.I)
  have hprod : ∀ φ : ℝ,
      (∑ k ∈ Finset.Icc 1 n, c k * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)) *
        (∑ j ∈ Finset.Icc 1 n, (((j : ℝ) ^ (-α) : ℝ) : ℂ) *
          Complex.exp ((j : ℂ) * ((θ - φ : ℝ) : ℂ) * Complex.I)) =
        ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, term k j φ := fun φ ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term]
    rw [show c k * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) *
        ((((j : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((j : ℂ) * ((θ - φ : ℝ) : ℂ) * Complex.I)) =
        c k * (((j : ℝ) ^ (-α) : ℝ) : ℂ) *
          (Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) *
            Complex.exp ((j : ℂ) * ((θ - φ : ℝ) : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add, mul_assoc (c k * (((j : ℝ) ^ (-α) : ℝ) : ℂ)), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hcont_term : ∀ k j : ℕ, Continuous (term k j) := fun k j ↦ by
    dsimp only [term]
    fun_prop
  have hint_eq : ∫ φ in (-Real.pi)..Real.pi,
      (∑ k ∈ Finset.Icc 1 n, c k * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)) *
      (∑ j ∈ Finset.Icc 1 n, (((j : ℝ) ^ (-α) : ℝ) : ℂ) *
        Complex.exp ((j : ℂ) * ((θ - φ : ℝ) : ℂ) * Complex.I)) =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∫ φ in (-Real.pi)..Real.pi, term k j φ := by
    simp_rw [hprod]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact intervalIntegral.integral_finsetSum fun j _ ↦ (hcont_term k j).intervalIntegrable _ _
  have hterm_int : ∀ k j : ℕ, ∫ φ in (-Real.pi)..Real.pi, term k j φ =
      if k = j then ((2 * Real.pi : ℝ) : ℂ) *
        (c k * (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
      else 0 := fun k j ↦ by
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I ((k : ℤ) - (j : ℤ))]
    by_cases hkj : k = j
    · subst hkj
      simp [mul_comm]
    · have hsub : (k : ℤ) - (j : ℤ) ≠ 0 := by omega
      simp [hkj, hsub]
  rw [hint_eq]
  simp_rw [hterm_int]
  have hinner : ∀ k ∈ Finset.Icc 1 n,
      ∑ j ∈ Finset.Icc 1 n, (if k = j then ((2 * Real.pi : ℝ) : ℂ) *
        (c k * (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
      else 0) = ((2 * Real.pi : ℝ) : ℂ) *
        (c k * (((k : ℝ) ^ (-α) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) :=
    fun k hk ↦ by simp [Finset.sum_ite_eq, hk]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'), one_mul]

private lemma periodic_trigSum_mul_conj (n : ℕ) (α : ℝ) (c : ℕ → ℂ) (θ : ℝ) :
    Function.Periodic (fun φ : ℝ ↦
      (∑ k ∈ Finset.Icc 1 n, c k * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)) *
      (∑ j ∈ Finset.Icc 1 n, (((j : ℝ) ^ (-α) : ℝ) : ℂ) *
        Complex.exp ((j : ℂ) * ((θ - φ : ℝ) : ℂ) * Complex.I))) (2 * Real.pi) := by
  intro φ
  have h1 : ∀ k : ℕ, Complex.exp ((k : ℂ) * ((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) := fun k ↦ by
    rw [show (k : ℂ) * ((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (φ : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; ring,
      Complex.exp_add, exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have h2 : ∀ j : ℕ, Complex.exp ((j : ℂ) * ((θ - (φ + 2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((j : ℂ) * ((θ - φ : ℝ) : ℂ) * Complex.I) := fun j ↦ by
    rw [show (j : ℂ) * ((θ - (φ + 2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (j : ℂ) * ((θ - φ : ℝ) : ℂ) * Complex.I +
          ((-(j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [h1, h2]

private lemma integral_norm_sq_trigSum (n : ℕ) (c : ℕ → ℂ) :
    ∫ φ in (-2 * Real.pi)..(2 * Real.pi),
      ‖∑ k ∈ Finset.Icc 1 n, c k * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.pi * ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2 := by
  let f : ℝ → ℂ := fun φ ↦
    ∑ k ∈ Finset.Icc 1 n, c k * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)
  have hper : Function.Periodic (fun φ : ℝ ↦ ‖f φ‖ ^ 2) (2 * Real.pi) := by
    intro φ
    have h1 : ∀ k : ℕ, Complex.exp ((k : ℂ) * ((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) := fun k ↦ by
      rw [show (k : ℂ) * ((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (φ : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
            push_cast; ring,
        Complex.exp_add, exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    simp only [f, h1]
  have hpi : ∫ φ in (-Real.pi)..Real.pi, ‖f φ‖ ^ 2 =
      2 * Real.pi * ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2 := by
    let term : ℕ → ℕ → ℝ → ℂ := fun k j φ ↦
      (c k * star (c j)) *
        Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (φ : ℂ) * Complex.I)
    have hsq_eq : ∀ φ : ℝ, ((‖f φ‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, term k j φ := fun φ ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      dsimp only [f]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconj : starRingEnd ℂ (Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)) =
          Complex.exp (-((j : ℂ) * (φ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj]
        simp [mul_assoc]
      rw [map_mul, hconj]
      dsimp only [term]
      rw [show c k * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) *
          (starRingEnd ℂ (c j) * Complex.exp (-((j : ℂ) * (φ : ℂ) * Complex.I))) =
          (c k * star (c j)) *
            (Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) *
              Complex.exp (-((j : ℂ) * (φ : ℂ) * Complex.I))) by
          rw [Complex.star_def]; ring,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hint_c : ((∫ φ in (-Real.pi)..Real.pi, ‖f φ‖ ^ 2 : ℝ) : ℂ) =
        ∫ φ in (-Real.pi)..Real.pi, ((‖f φ‖ ^ 2 : ℝ) : ℂ) :=
      (intervalIntegral.integral_ofReal).symm
    have hterm_int : ∀ k j : ℕ, ∫ φ in (-Real.pi)..Real.pi, term k j φ =
        if k = j then (2 * Real.pi : ℂ) * (c k * star (c k)) else 0 := fun k j ↦ by
      dsimp only [term]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I ((k : ℤ) - (j : ℤ))]
      by_cases hkj : k = j
      · subst hkj
        simp [mul_comm]
      · have hsub : (k : ℤ) - (j : ℤ) ≠ 0 := by omega
        simp [hkj, hsub]
    have hsum_c : ((∫ φ in (-Real.pi)..Real.pi, ‖f φ‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      rw [hint_c]
      simp_rw [hsq_eq]
      rw [intervalIntegral.integral_finsetSum fun k _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
      have hrow : ∀ k ∈ Finset.Icc 1 n,
          (∫ φ in (-Real.pi)..Real.pi, ∑ j ∈ Finset.Icc 1 n, term k j φ) =
            (2 * Real.pi : ℂ) * (c k * star (c k)) := fun k hk ↦ by
        rw [intervalIntegral.integral_finsetSum fun j _ ↦
          Continuous.intervalIntegrable (by dsimp only [term]; fun_prop) _ _]
        simp_rw [hterm_int]
        simp [Finset.sum_ite_eq, hk]
      rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj']
    exact Complex.ofReal_inj.mp hsum_c
  have hcont : Continuous (fun φ : ℝ ↦ ‖f φ‖ ^ 2) := by fun_prop
  have hleft : ∫ φ in (-2 * Real.pi)..0, ‖f φ‖ ^ 2 =
      ∫ φ in (-Real.pi)..Real.pi, ‖f φ‖ ^ 2 := by
    have h := hper.intervalIntegral_add_eq (-2 * Real.pi) (-Real.pi)
    rwa [show -2 * Real.pi + 2 * Real.pi = 0 by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  have hright : ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖f φ‖ ^ 2 =
      ∫ φ in (-Real.pi)..Real.pi, ‖f φ‖ ^ 2 := by
    have h := hper.intervalIntegral_add_eq 0 (-Real.pi)
    rwa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    hleft, hright, hpi]
  ring

private lemma exists_pos_norm_sum_rpow_mul_monomial_le_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (c : ℕ → ℂ),
      let _ : Fact (1 ≤ p) := ⟨by linarith⟩
      ‖∑ k ∈ Finset.Icc 1 n,
          (c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
        C * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  set α : ℝ := 1 / 2 - 1 / p
  have hα0 : 0 < α := by
    dsimp only [α]
    have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hp
    linarith
  have hα1 : α < 1 := by
    dsimp only [α]
    have : 0 < 1 / p := one_div_pos.mpr hp0
    linarith
  have hα_neg : 1 / p - 1 / 2 = -α := by dsimp only [α]; ring
  have hpq : ((p.toNNReal : ℝ≥0) : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - α / Module.finrank ℝ ℝ := by
    rw [Real.coe_toNNReal p hp0.le, Module.finrank_self, Nat.cast_one, div_one]
    dsimp only [α]
    norm_num
  obtain ⟨C_hls, hC_hls⟩ := TauCeti.exists_eLpNorm_rieszPotential_le
    (E := ℝ) (F := ℝ) volume hα0 (p := 2) (q := p.toNNReal) one_lt_two hpq
  set A : ℝ := 1 / (1 - α) + 2 * Real.pi
  have hA_pos : 0 < A := by
    dsimp only [A]
    have : 0 < 1 - α := sub_pos.mpr hα1
    positivity
  set c₁ : ℝ := (2 * Real.pi)⁻¹ * A
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  set C : ℝ := (2 * Real.pi) ^ (-(1 / p)) * c₁ * ((C_hls : ℝ) + 1) * √(4 * Real.pi)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun n c ↦ ?_⟩
  let P : DiskHardySpace p := ∑ k ∈ Finset.Icc 1 n,
    (c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k
  let Pfun : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.Icc 1 n,
    c k * (((k : ℝ) ^ (-α) : ℝ) : ℂ) * z ^ k
  have hPfun_diff : DifferentiableOn ℂ Pfun (Metric.ball (0 : ℂ) 1) :=
    (by fun_prop : Differentiable ℂ Pfun).differentiableOn
  have hPfun_cont : ContinuousOn Pfun (Metric.closedBall (0 : ℂ) 1) :=
    (by fun_prop : Continuous Pfun).continuousOn
  have hP_eq : P = mkOfDifferentiableOn Pfun hPfun_diff
      (satisfiesHardyBound_of_continuousOn hPfun_diff hPfun_cont) := by
    ext z hz
    rw [mkOfDifferentiableOn_apply_of_mem hPfun_diff _ hz]
    dsimp only [P, Pfun]
    rw [sum_smul_monomial_apply_of_mem _ _ hz]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hα_neg]
  have hP_rpow_le : ‖P‖ ^ p ≤ radialMean p Pfun 1 := by
    rw [hP_eq]
    exact norm_rpow_le_radialMean_one_of_continuousOn hPfun_diff hPfun_cont
  let f : ℝ → ℂ := fun φ ↦
    ∑ k ∈ Finset.Icc 1 n, c k * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)
  let K : ℝ → ℂ := fun t ↦
    ∑ k ∈ Finset.Icc 1 n, (((k : ℝ) ^ (-α) : ℝ) : ℂ) *
      Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)
  let g : ℝ → ℂ := fun θ ↦
    ∑ k ∈ Finset.Icc 1 n, c k * (((k : ℝ) ^ (-α) : ℝ) : ℂ) *
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
  have hPfun_circle : ∀ θ : ℝ,
      Pfun ((1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = g θ := fun θ ↦ by
    dsimp only [Pfun, g]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_mul, ← exp_natCast_mul]
    congr 2
    ring
  have hper_g : Function.Periodic (fun θ : ℝ ↦ ‖g θ‖ ^ p) (2 * Real.pi) := by
    intro θ
    have h1 : ∀ k : ℕ, Complex.exp ((k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := fun k ↦ by
      rw [show (k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (θ : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
            push_cast; ring,
        Complex.exp_add, exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    simp only [g, h1]
  have hradial_eq : radialMean p Pfun 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖g θ‖ ^ p ∂volume := by
    rw [radialMean_eq_intervalIntegral]
    have hcongr_p : ∀ θ : ℝ, ‖Pfun (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p =
        ‖g θ‖ ^ p := fun θ ↦ by
      rw [Complex.ofReal_one, hPfun_circle]
    rw [intervalIntegral.integral_congr fun θ _ ↦ hcongr_p θ]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ p =
        ∫ θ in (-Real.pi)..Real.pi, ‖g θ‖ ^ p := by
      have h := hper_g.intervalIntegral_add_eq 0 (-Real.pi)
      rwa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    rw [hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  let F : ℝ → ℝ := Set.indicator (Set.Icc (-2 * Real.pi) (2 * Real.pi)) (fun φ ↦ ‖f φ‖)
  let g_ind : ℝ → ℂ := Set.indicator (Set.Ioc (-Real.pi) Real.pi) g
  have hg_enorm_le : ∀ θ : ℝ,
      ‖g_ind θ‖ₑ ≤ ENNReal.ofReal c₁ * TauCeti.rieszPotential volume α F θ := fun θ ↦ by
    by_cases hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi
    · have hg_ind_eq : g_ind θ = g θ := Set.indicator_of_mem hθ g
      rw [hg_ind_eq]
      have hθ_icc : θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨hθ.1.le, hθ.2⟩
      have hg_conv : g θ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ φ in (θ - Real.pi)..(θ + Real.pi), f φ * K (θ - φ) := by
        change (∑ k ∈ Finset.Icc 1 n, c k * (((k : ℝ) ^ (-α) : ℝ) : ℂ) *
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) = _
        rw [← trigSum_conv_eq n α c θ]
        congr 1
        have hshift := (periodic_trigSum_mul_conj n α c θ).intervalIntegral_add_eq
          (-Real.pi) (θ - Real.pi)
        rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring,
          show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring] at hshift
      have hle_int : ‖g θ‖ ≤ (2 * Real.pi)⁻¹ *
          ∫ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi), ‖f φ * K (θ - φ)‖ ∂volume := by
        rw [hg_conv, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg Real.two_pi_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
        have hle_ab : θ - Real.pi ≤ θ + Real.pi := by linarith [Real.pi_pos]
        rw [← intervalIntegral.integral_of_le hle_ab]
        exact intervalIntegral.norm_integral_le_integral_norm hle_ab
      have hcont_fk : Continuous (fun φ : ℝ ↦ ‖f φ * K (θ - φ)‖) := by
        dsimp only [f, K]
        fun_prop
      have hofReal_int : ENNReal.ofReal
          (∫ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi), ‖f φ * K (θ - φ)‖ ∂volume) =
          ∫⁻ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi), ‖f φ * K (θ - φ)‖ₑ ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hcont_fk.integrableOn_Ioc
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        refine lintegral_congr fun φ ↦ ?_
        rw [ofReal_norm]
      have hae_bound : ∀ᵐ φ ∂volume.restrict (Set.Ioc (θ - Real.pi) (θ + Real.pi)),
          ‖f φ * K (θ - φ)‖ₑ ≤
            ENNReal.ofReal A * (‖θ - φ‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * ‖F φ‖ₑ) := by
        have hne_θ : ∀ᵐ φ ∂volume.restrict (Set.Ioc (θ - Real.pi) (θ + Real.pi)), φ ≠ θ :=
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton θ))
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_θ] with φ hφ hφθ
        have hsub_ne : θ - φ ≠ 0 := sub_ne_zero.mpr hφθ.symm
        have hsub_abs : |θ - φ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
        have hφ_icc : φ ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) :=
          ⟨by linarith [hθ_icc.1, hφ.1], by linarith [hθ_icc.2, hφ.2]⟩
        have hK_le : ‖K (θ - φ)‖ ≤ A * |θ - φ| ^ (α - 1) :=
          Complex.norm_sum_rpow_mul_exp_le hα0 hα1 n hsub_ne hsub_abs
        have hF_eq : F φ = ‖f φ‖ := Set.indicator_of_mem hφ_icc _
        have hreal_le : ‖f φ * K (θ - φ)‖ ≤ A * (|θ - φ| ^ (α - 1) * F φ) := by
          rw [norm_mul, hF_eq]
          calc ‖f φ‖ * ‖K (θ - φ)‖ ≤ ‖f φ‖ * (A * |θ - φ| ^ (α - 1)) :=
                mul_le_mul_of_nonneg_left hK_le (norm_nonneg _)
            _ = A * (|θ - φ| ^ (α - 1) * ‖f φ‖) := by ring
        have hsub_pos : 0 < |θ - φ| := abs_pos.mpr hsub_ne
        have hF_nn : 0 ≤ F φ := hF_eq ▸ norm_nonneg _
        calc ‖f φ * K (θ - φ)‖ₑ = ENNReal.ofReal ‖f φ * K (θ - φ)‖ := (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (A * (|θ - φ| ^ (α - 1) * F φ)) := ENNReal.ofReal_le_ofReal hreal_le
          _ = ENNReal.ofReal A * (ENNReal.ofReal (|θ - φ| ^ (α - 1)) * ENNReal.ofReal (F φ)) := by
              rw [ENNReal.ofReal_mul hA_pos.le,
                ENNReal.ofReal_mul (Real.rpow_nonneg hsub_pos.le _)]
          _ = ENNReal.ofReal A * (‖θ - φ‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * ‖F φ‖ₑ) := by
              rw [← ENNReal.ofReal_rpow_of_pos hsub_pos, ← Real.norm_eq_abs, ofReal_norm,
                Real.eNorm_eq_ofReal hF_nn, Module.finrank_self, Nat.cast_one]
      have hlint_le : ∫⁻ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi), ‖f φ * K (θ - φ)‖ₑ ∂volume ≤
          ENNReal.ofReal A * TauCeti.rieszPotential volume α F θ := by
        calc ∫⁻ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi), ‖f φ * K (θ - φ)‖ₑ ∂volume
            ≤ ∫⁻ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi),
                ENNReal.ofReal A * (‖θ - φ‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * ‖F φ‖ₑ)
                ∂volume := lintegral_mono_ae hae_bound
          _ ≤ ∫⁻ φ, ENNReal.ofReal A *
                (‖θ - φ‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * ‖F φ‖ₑ) ∂volume :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal A * ∫⁻ φ, ‖θ - φ‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * ‖F φ‖ₑ
                ∂volume := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal A * TauCeti.rieszPotential volume α F θ := by
              rw [TauCeti.rieszPotential_def]
      calc ‖g θ‖ₑ = ENNReal.ofReal ‖g θ‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ *
              ∫ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi), ‖f φ * K (θ - φ)‖ ∂volume) :=
            ENNReal.ofReal_le_ofReal hle_int
        _ = ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ENNReal.ofReal (∫ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi),
                ‖f φ * K (θ - φ)‖ ∂volume) :=
            ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)
        _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
              (ENNReal.ofReal A * TauCeti.rieszPotential volume α F θ) :=
            mul_le_mul_of_nonneg_left (hofReal_int.trans_le hlint_le) bot_le
        _ = ENNReal.ofReal c₁ * TauCeti.rieszPotential volume α F θ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
    · have hg_ind_eq : g_ind θ = 0 := Set.indicator_of_notMem hθ g
      rw [hg_ind_eq, eNorm_zero]
      exact bot_le
  have hg_ind_aesm : AEStronglyMeasurable g_ind volume :=
    ((by dsimp only [g]; fun_prop : Continuous g).aestronglyMeasurable).indicator measurableSet_Ioc
  have hF_aesm : AEStronglyMeasurable F volume :=
    ((by dsimp only [f]; fun_prop : Continuous (fun φ ↦ ‖f φ‖)).aestronglyMeasurable).indicator
      measurableSet_Icc
  have hq_ne : p.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hp0).ne'
  have hq_coe : (p.toNNReal : ℝ) = p := Real.coe_toNNReal p hp0.le
  have hq_pos : (0 : ℝ≥0∞) < (p.toNNReal : ℝ≥0∞) := by exact_mod_cast Real.toNNReal_pos.mpr hp0
  have heLp_g_eq : eLpNorm g_ind p.toNNReal volume =
      ENNReal.ofReal ((∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖g θ‖ ^ p ∂volume) ^ (1 / p)) := by
    rw [eLpNorm_nnreal_eq_lintegral hq_ne hg_ind_aesm, hq_coe]
    have hcont_gp : Continuous (fun θ : ℝ ↦ ‖g θ‖ ^ p) :=
      ((by dsimp only [g]; fun_prop : Continuous g).norm).rpow_const fun _ ↦ Or.inr hp0.le
    have hlint_eq : ∫⁻ θ, ‖g_ind θ‖ₑ ^ p ∂volume =
        ENNReal.ofReal (∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖g θ‖ ^ p ∂volume) := by
      have hind_eq : (fun θ : ℝ ↦ ‖g_ind θ‖ₑ ^ p) =
          Set.indicator (Set.Ioc (-Real.pi) Real.pi) (fun θ ↦ ‖g θ‖ₑ ^ p) := by
        funext θ
        by_cases hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi
        · simp [g_ind, hθ]
        · simp [g_ind, hθ, ENNReal.zero_rpow_of_pos hp0]
      rw [hind_eq, lintegral_indicator measurableSet_Ioc,
        ofReal_integral_eq_lintegral_ofReal hcont_gp.integrableOn_Ioc
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      refine lintegral_congr fun θ ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hlint_eq, ENNReal.ofReal_rpow_of_nonneg
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (by positivity)]
  have heLp_F_eq : eLpNorm F (2 : ℝ≥0) volume =
      ENNReal.ofReal (√(4 * Real.pi) * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)) := by
    rw [eLpNorm_nnreal_eq_lintegral two_ne_zero hF_aesm]
    have hcont_f2 : Continuous (fun φ : ℝ ↦ ‖f φ‖ ^ 2) := by
      dsimp only [f]
      fun_prop
    have hlint_eq : ∫⁻ φ, ‖F φ‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂volume =
        ENNReal.ofReal (4 * Real.pi * ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
      have hind_eq : (fun φ : ℝ ↦ ‖F φ‖ₑ ^ ((2 : ℝ≥0) : ℝ)) =
          Set.indicator (Set.Icc (-2 * Real.pi) (2 * Real.pi))
            (fun φ ↦ ‖f φ‖ₑ ^ (2 : ℝ)) := by
        funext φ
        by_cases hφ : φ ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi)
        · have hF_mem : F φ = ‖f φ‖ := Set.indicator_of_mem hφ _
          rw [Set.indicator_of_mem hφ, hF_mem, Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm,
            NNReal.coe_ofNat]
        · have hF_nmem : F φ = 0 := Set.indicator_of_notMem hφ _
          rw [Set.indicator_of_notMem hφ, hF_nmem, eNorm_zero, NNReal.coe_ofNat,
            ENNReal.zero_rpow_of_pos two_pos]
      rw [hind_eq, lintegral_indicator measurableSet_Icc,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      have hcongr : ∫⁻ φ in Set.Ioc (-2 * Real.pi) (2 * Real.pi), ‖f φ‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ φ in Set.Ioc (-2 * Real.pi) (2 * Real.pi), ENNReal.ofReal (‖f φ‖ ^ 2) ∂volume := by
        refine lintegral_congr fun φ ↦ ?_
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hcont_f2.integrableOn_Ioc
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -2 * Real.pi ≤ 2 * Real.pi),
        integral_norm_sq_trigSum n c]
    rw [hlint_eq, NNReal.coe_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity)]
  have heLp_le : eLpNorm g_ind p.toNNReal volume ≤
      ENNReal.ofReal (c₁ * ((C_hls : ℝ) + 1) * √(4 * Real.pi) *
        √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)) := by
    calc eLpNorm g_ind p.toNNReal volume
        ≤ eLpNorm (fun θ ↦ ENNReal.ofReal c₁ * TauCeti.rieszPotential volume α F θ)
            p.toNNReal volume := by
          refine eLpNorm_mono_eNorm hg_ind_aesm fun θ ↦ ?_
          rw [eNorm_eq_self]
          exact hg_enorm_le θ
      _ = ENNReal.ofReal c₁ * eLpNorm (TauCeti.rieszPotential volume α F) p.toNNReal volume :=
          eLpNorm_const_mul_ennreal_of_pos hq_pos
      _ ≤ ENNReal.ofReal c₁ * ((C_hls : ℝ≥0∞) * eLpNorm F (2 : ℝ≥0) volume) :=
          mul_le_mul_of_nonneg_left (hC_hls F) bot_le
      _ ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal ((C_hls : ℝ) + 1) * eLpNorm F (2 : ℝ≥0) volume) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ bot_le) bot_le
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal
            (c₁ * ((C_hls : ℝ) + 1) * √(4 * Real.pi) * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)) := by
          rw [heLp_F_eq, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul hc₁_pos.le]
          congr 1
          ring
  rw [heLp_g_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at heLp_le
  have hint_g_nn : 0 ≤ ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖g θ‖ ^ p ∂volume :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  calc ‖P‖ = (‖P‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg P), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (radialMean p Pfun 1) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg P) p) hP_rpow_le (by positivity)
    _ = (2 * Real.pi) ^ (-(1 / p)) *
          (∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖g θ‖ ^ p ∂volume) ^ (1 / p) := by
        rw [hradial_eq, Real.mul_rpow (inv_nonneg.mpr Real.two_pi_pos.le) hint_g_nn,
          Real.inv_rpow Real.two_pi_pos.le, Real.rpow_neg Real.two_pi_pos.le]
    _ ≤ (2 * Real.pi) ^ (-(1 / p)) *
          (c₁ * ((C_hls : ℝ) + 1) * √(4 * Real.pi) * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left heLp_le (Real.rpow_nonneg Real.two_pi_pos.le _)
    _ = C * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
        dsimp only [C]
        ring

private lemma exists_pos_norm_sum_rpow_mul_monomial_le_of_eq_two :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (c : ℕ → ℂ),
      ‖∑ k ∈ Finset.Icc 1 n,
          (c k * (((k : ℝ) ^ (1 / (2 : ℝ) - 1 / 2) : ℝ) : ℂ)) • monomial 2 k‖ ≤
        C * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  refine ⟨1, one_pos, fun n c ↦ ?_⟩
  let P : DiskHardySpace 2 := ∑ k ∈ Finset.Icc 1 n,
    (c k * (((k : ℝ) ^ (1 / (2 : ℝ) - 1 / 2) : ℝ) : ℂ)) • monomial 2 k
  have hP_eq : P = ∑ k ∈ Finset.Icc 1 n, c k • monomial 2 k := by
    dsimp only [P]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (1 / (2 : ℝ) - 1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, Complex.ofReal_one,
      mul_one]
  have hcoeff : ∀ m : ℕ,
      ‖taylorCoeffCLM 2 m P‖ ^ 2 = if m ∈ Finset.Icc 1 n then ‖c m‖ ^ 2 else 0 := fun m ↦ by
    rw [hP_eq, map_sum]
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        taylorCoeffCLM 2 m (c k • monomial 2 k) = if m = k then c k else 0 := fun k _ ↦ by
      rw [map_smul, taylorCoeffCLM_monomial, smul_eq_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : m ∈ Finset.Icc 1 n
    · simp [Finset.sum_ite_eq, hm]
    · have hzero : ∑ k ∈ Finset.Icc 1 n, (if m = k then c k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hmk : m ≠ k := fun h ↦ hm (h ▸ hk)
        simp [hmk]
      simp [hm, hzero]
  have hhasSum := parseval_diskHardySpace_two P
  simp_rw [hcoeff] at hhasSum
  have hfin : HasSum (fun m : ℕ ↦ if m ∈ Finset.Icc 1 n then ‖c m‖ ^ 2 else 0)
      (∑ m ∈ Finset.Icc 1 n, if m ∈ Finset.Icc 1 n then ‖c m‖ ^ 2 else 0) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.Icc 1 n)
      (f := fun m : ℕ ↦ if m ∈ Finset.Icc 1 n then ‖c m‖ ^ 2 else 0) fun m hm ↦ ite_eq_right hm
  have hfin' : HasSum (fun m : ℕ ↦ if m ∈ Finset.Icc 1 n then ‖c m‖ ^ 2 else 0)
      (∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk] at hfin
    exact hfin
  have hsq : ‖P‖ ^ 2 = ∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2 := hhasSum.unique hfin'
  rw [one_mul, ← Real.sqrt_sq (norm_nonneg P), hsq]

/-- **Hardy coefficient multiplier inequality** (existential form): for every real `p ≥ 2`, there
exists a constant `C > 0` depending only on `p` such that for every `n : ℕ` and every sequence
`c : ℕ → ℂ`,
`‖∑ k ∈ Finset.Icc 1 n, (c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
  C * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)`. -/
theorem exists_pos_norm_sum_rpow_mul_monomial_le {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (c : ℕ → ℂ),
      let _ : Fact (1 ≤ p) := ⟨by linarith⟩
      ‖∑ k ∈ Finset.Icc 1 n,
          (c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
        C * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · exact exists_pos_norm_sum_rpow_mul_monomial_le_of_eq_two
  · exact exists_pos_norm_sum_rpow_mul_monomial_le_of_two_lt hp2

/-- Canonical positive constant `C_p` in the $\ell^2 \to H^p(\mathbb{D})$ coefficient multiplier
inequality for `2 ≤ p` (defaulting to `1` for `p < 2`). -/
noncomputable def hardyCoeffMultiplierConst (p : ℝ) : ℝ :=
  @dite ℝ (2 ≤ p) (Classical.propDecidable _)
    (fun hp ↦ (exists_pos_norm_sum_rpow_mul_monomial_le hp).choose) (fun _ ↦ 1)

/-- Positivity of `hardyCoeffMultiplierConst p` for `2 ≤ p`. -/
theorem hardyCoeffMultiplierConst_pos {p : ℝ} (hp : 2 ≤ p) :
    0 < hardyCoeffMultiplierConst p := by
  unfold hardyCoeffMultiplierConst
  rw [dite_eq_left hp]
  exact (exists_pos_norm_sum_rpow_mul_monomial_le hp).choose_spec.1

/-- **Hardy coefficient multiplier inequality**: for every `2 ≤ p`, `n : ℕ`, and `c : ℕ → ℂ`,
`‖∑ k ∈ Finset.Icc 1 n, (c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
  hardyCoeffMultiplierConst p * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)`. -/
theorem norm_sum_rpow_mul_monomial_le {p : ℝ} (hp : 2 ≤ p) (n : ℕ) (c : ℕ → ℂ) :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    ‖∑ k ∈ Finset.Icc 1 n,
        (c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k‖ ≤
      hardyCoeffMultiplierConst p * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  unfold hardyCoeffMultiplierConst
  rw [dite_eq_left hp]
  exact (exists_pos_norm_sum_rpow_mul_monomial_le hp).choose_spec.2 n c

/-- Pointwise polynomial `mkOfDifferentiableOn` variant of `norm_sum_rpow_mul_monomial_le`:
for `2 ≤ p`, `n : ℕ`, and `c : ℕ → ℂ`, the `DiskHardySpace p` norm of the polynomial
`z ↦ ∑ k ∈ Finset.Icc 1 n, c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ k` is at most
`hardyCoeffMultiplierConst p * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2)`. -/
theorem norm_mkOfDifferentiableOn_sum_rpow_mul_pow_le {p : ℝ} (hp : 2 ≤ p) (n : ℕ)
    (c : ℕ → ℂ)
    (hf : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 n,
        c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ k)
      (Metric.ball (0 : ℂ) 1))
    (hb : SatisfiesHardyBound p
      (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 n,
        c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ k)) :
    ‖mkOfDifferentiableOn
        (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 n,
          c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ k)
        hf hb‖ ≤
      hardyCoeffMultiplierConst p * √(∑ k ∈ Finset.Icc 1 n, ‖c k‖ ^ 2) := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  have h_eq :
      mkOfDifferentiableOn
        (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 n,
          c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * z ^ k)
        hf hb =
      ∑ k ∈ Finset.Icc 1 n,
        (c k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k := by
    ext z hz
    rw [mkOfDifferentiableOn_apply_of_mem hf hb hz, sum_smul_monomial_apply_of_mem _ _ hz]
  rw [h_eq]
  exact norm_sum_rpow_mul_monomial_le hp n c

/-- Finite-tuple (`Fin n → ℂ`) variant of `norm_sum_rpow_mul_monomial_le`: for `2 ≤ p`,
`n : ℕ`, and `c : Fin n → ℂ`,
`‖∑ j : Fin n, (c j * ((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) •
  monomial p (j.1 + 1)‖ ≤ hardyCoeffMultiplierConst p * √(∑ j : Fin n, ‖c j‖ ^ 2)`. -/
theorem norm_sum_rpow_mul_monomial_fin_le {p : ℝ} (hp : 2 ≤ p) (n : ℕ) (c : Fin n → ℂ) :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    ‖∑ j : Fin n,
        (c j * ((((j.val + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) •
          monomial p (j.val + 1)‖ ≤
      hardyCoeffMultiplierConst p * √(∑ j : Fin n, ‖c j‖ ^ 2) := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  let c' : ℕ → ℂ := fun k ↦ if h : 1 ≤ k ∧ k ≤ n then c ⟨k - 1, by omega⟩ else 0
  have hc'_apply : ∀ j : Fin n, c' (j.val + 1) = c j := fun j ↦ by
    have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n := ⟨by omega, j.isLt⟩
    change (if h : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n then c ⟨j.val + 1 - 1, _⟩ else 0) = c j
    rw [dite_eq_left hj]
    congr 1
  have hsum_eq :
      (∑ j : Fin n,
          (c j * ((((j.val + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) •
            monomial p (j.val + 1)) =
        ∑ k ∈ Finset.Icc 1 n,
          (c' k * (((k : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) • monomial p k := by
    refine Finset.sum_bij (fun j _ ↦ j.val + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by have h := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by have h := Finset.mem_Icc.mp hk; dsimp; omega⟩)
      fun j _ ↦ by rw [hc'_apply j]
  have hnorm_eq : ∑ j : Fin n, ‖c j‖ ^ 2 = ∑ k ∈ Finset.Icc 1 n, ‖c' k‖ ^ 2 := by
    refine Finset.sum_bij (fun j _ ↦ j.val + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by have h := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by have h := Finset.mem_Icc.mp hk; dsimp; omega⟩)
      fun j _ ↦ by rw [hc'_apply j]
  change ‖∑ j : Fin n,
      (c j * ((((j.val + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ)) •
        monomial p (j.val + 1)‖ ≤
    hardyCoeffMultiplierConst p * √(∑ j : Fin n, ‖c j‖ ^ 2)
  rw [hsum_eq, hnorm_eq]
  exact norm_sum_rpow_mul_monomial_le hp n c'

end Complex.DiskHardySpace
