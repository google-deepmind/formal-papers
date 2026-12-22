/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.LaguerreBasis

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Hankel Eigenfunction Identities for Laguerre–Bessel Functions

Establishes that the normalized Laguerre–Bessel functions `laguerreBesselFun α n` (1D) and
`laguerreBesselFunPi α n` (`N`-D) are exact eigenfunctions of the canonical unitary integral Hankel
transforms `hankelIntegral1D` and `hankelIntegral` with eigenvalues `(-1)^n` and `(-1)^{∑_j n_j}`:

* `hankelIntegral1D α (fun x ↦ (laguerreBesselFun α n x : ℂ)) ξ =`
  `(-1)^n * (laguerreBesselFun α n ξ : ℂ)`
* `hankelIntegral α (fun x ↦ (laguerreBesselFunPi α n x : ℂ)) ξ =`
  `(-1)^{∑ j, n j} * (laguerreBesselFunPi α n ξ : ℂ)`

The proof uses termwise dominated convergence on the global Bessel power series
`hasSum_hankelKernel1D` together with a purely algebraic Pascal-rule induction
(`laguerre_hankel_coeff_eq`) and the shifted exponential series (`hasSum_nat_add_iff'`).

## Main declarations

* `MeasureTheory.integrableOn_laguerreBesselFun_mul_hankelKernel1D`
* `MeasureTheory.integral_laguerreBesselFun_mul_hankelKernel1D`
* `MeasureTheory.hankelIntegral1D_laguerreBesselFun`
* `MeasureTheory.integrable_laguerreBesselFunPi_mul_hankelKernel`
* `MeasureTheory.hankelIntegral_laguerreBesselFunPi`
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace MeasureTheory

/-! ### 1. Algebraic Pascal Identity -/

private lemma gamma_add_nat_eq_choose {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.Gamma (s + k) = (k ! : ℝ) * Ring.choose (s + k - 1) k * Real.Gamma s := by
  have hne : ∀ m : ℕ, s ≠ -(m : ℝ) := fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 : (k ! : ℝ) * Ring.choose (s + k - 1) k = (ascPochhammer ℝ k).eval s := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer s k
    simp only [nsmul_eq_mul, Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval] at h
    exact h
  have h2 := Real.Gamma_add_nat_div_Gamma_eq s hne (n := k)
  rw [← h1] at h2
  exact (div_eq_iff (Real.Gamma_pos_of_pos hs).ne').mp h2

private lemma laguerre_hankel_coeff_eq :
    ∀ (m : ℕ) (r : ℝ) (n : ℕ),
      ∑ k ∈ Finset.range (n + 1),
          (-2 : ℝ) ^ k * Ring.choose ((n : ℝ) + r - 1) (n - k) *
            Ring.choose ((m : ℝ) + r + (k : ℝ) - 1) k =
        (-1 : ℝ) ^ n * ∑ p ∈ Finset.range (n + 1),
          (m.choose p : ℝ) * (2 : ℝ) ^ p * Ring.choose ((n : ℝ) + r - 1) (n - p) := by
  intro m
  induction m with
  | zero =>
    intro r n
    have hlhs : ∑ k ∈ Finset.range (n + 1),
        (-2 : ℝ) ^ k * Ring.choose ((n : ℝ) + r - 1) (n - k) *
          Ring.choose ((0 : ℝ) + r + (k : ℝ) - 1) k =
        ((-2 : ℝ) + 1) ^ n * Ring.choose ((n : ℝ) + r - 1) n := by
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsm := Ring.choose_smul_choose ((n : ℝ) + r - 1) (Nat.sub_le n k)
      simp only [nsmul_eq_mul, Nat.sub_sub_self hkn] at hsm
      have harg : (n : ℝ) + r - 1 - ((n - k : ℕ) : ℝ) = (0 : ℝ) + r + (k : ℝ) - 1 := by
        rw [Nat.cast_sub hkn]; ring
      rw [harg] at hsm
      rw [one_pow, mul_one, mul_assoc, ← hsm, Nat.choose_symm hkn]
      ring
    have hrhs : ∑ p ∈ Finset.range (n + 1),
        ((0 : ℕ).choose p : ℝ) * (2 : ℝ) ^ p * Ring.choose ((n : ℝ) + r - 1) (n - p) =
        Ring.choose ((n : ℝ) + r - 1) n := by
      rw [Finset.sum_range_succ']
      have hrest : ∑ p ∈ Finset.range n,
          ((0 : ℕ).choose (p + 1) : ℝ) * (2 : ℝ) ^ (p + 1) *
            Ring.choose ((n : ℝ) + r - 1) (n - (p + 1)) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [Nat.choose_zero_succ]
      rw [hrest, zero_add]; simp
    simp only [Nat.cast_zero]
    rw [hlhs, hrhs]; norm_num
  | succ m ih =>
    intro r n
    cases n with
    | zero => simp
    | succ n =>
      have hlhs_diff :
          (∑ k ∈ Finset.range (n + 2),
              (-2 : ℝ) ^ k * Ring.choose (((n + 1 : ℕ) : ℝ) + r - 1) (n + 1 - k) *
                Ring.choose (((m + 1 : ℕ) : ℝ) + r + (k : ℝ) - 1) k) -
            (∑ k ∈ Finset.range (n + 2),
              (-2 : ℝ) ^ k * Ring.choose (((n + 1 : ℕ) : ℝ) + r - 1) (n + 1 - k) *
                Ring.choose ((m : ℝ) + r + (k : ℝ) - 1) k) =
          (-2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
              (-2 : ℝ) ^ j * Ring.choose ((n : ℝ) + (r + 1) - 1) (n - j) *
                Ring.choose ((m : ℝ) + (r + 1) + (j : ℝ) - 1) j := by
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.cast_zero, add_zero, Ring.choose_zero_right,
          mul_one, sub_self, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpas := Ring.choose_succ_succ ((m : ℝ) + r + (j : ℝ)) j
        have ha1 : ((m + 1 : ℕ) : ℝ) + r + ((j + 1 : ℕ) : ℝ) - 1 =
            ((m : ℝ) + r + (j : ℝ)) + 1 := by push_cast; ring
        have ha2 : (m : ℝ) + r + ((j + 1 : ℕ) : ℝ) - 1 = (m : ℝ) + r + (j : ℝ) := by
          push_cast; ring
        have ha3 : (m : ℝ) + (r + 1) + (j : ℝ) - 1 = (m : ℝ) + r + (j : ℝ) := by ring
        have ha4 : ((n + 1 : ℕ) : ℝ) + r - 1 = (n : ℝ) + (r + 1) - 1 := by push_cast; ring
        rw [Nat.succ_sub_succ, ha1, ha2, ha3, ha4, hpas, pow_succ]
        ring
      have hrhs_diff :
          ((-1 : ℝ) ^ (n + 1) * ∑ p ∈ Finset.range (n + 2),
              ((m + 1).choose p : ℝ) * (2 : ℝ) ^ p *
                Ring.choose (((n + 1 : ℕ) : ℝ) + r - 1) (n + 1 - p)) -
            ((-1 : ℝ) ^ (n + 1) * ∑ p ∈ Finset.range (n + 2),
              (m.choose p : ℝ) * (2 : ℝ) ^ p *
                Ring.choose (((n + 1 : ℕ) : ℝ) + r - 1) (n + 1 - p)) =
          (-2 : ℝ) * ((-1 : ℝ) ^ n * ∑ q ∈ Finset.range (n + 1),
              (m.choose q : ℝ) * (2 : ℝ) ^ q *
                Ring.choose ((n : ℝ) + (r + 1) - 1) (n - q)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, sub_self,
          add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have ha4 : ((n + 1 : ℕ) : ℝ) + r - 1 = (n : ℝ) + (r + 1) - 1 := by push_cast; ring
        rw [Nat.succ_sub_succ, ha4, Nat.choose_succ_succ, Nat.cast_add, pow_succ (-1 : ℝ),
          pow_succ (2 : ℝ)]
        ring
      have hprev := ih r (n + 1)
      have hshift := ih (r + 1) n
      linarith

/-! ### 2. Per-Monomial Series Integration -/

private lemma pow_two_mul_exp_neg_half_le (k : ℕ) (x : ℝ) :
    x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) ≤
      (4 : ℝ) ^ k * (k ! : ℝ) * Real.exp (-4⁻¹ * x ^ 2) := by
  have hu : 0 ≤ x ^ 2 / 4 := by positivity
  have hterm : (x ^ 2 / 4) ^ k / (k ! : ℝ) ≤ Real.exp (x ^ 2 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg hu (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum
  have hkpos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (x ^ 2 / 4) ^ k ≤ (k ! : ℝ) * Real.exp (x ^ 2 / 4) :=
    ((div_le_iff₀ hkpos).mp hterm).trans_eq (mul_comm _ _)
  have hpow : x ^ (2 * k) = (4 : ℝ) ^ k * (x ^ 2 / 4) ^ k := by
    rw [pow_mul, ← mul_pow]; congr 1; ring
  have hexp : Real.exp (x ^ 2 / 4) * Real.exp (-2⁻¹ * x ^ 2) = Real.exp (-4⁻¹ * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2)
      = (4 : ℝ) ^ k * ((x ^ 2 / 4) ^ k * Real.exp (-2⁻¹ * x ^ 2)) := by rw [hpow]; ring
    _ ≤ (4 : ℝ) ^ k * (((k ! : ℝ) * Real.exp (x ^ 2 / 4)) * Real.exp (-2⁻¹ * x ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)
    _ = (4 : ℝ) ^ k * (k ! : ℝ) * Real.exp (-4⁻¹ * x ^ 2) := by rw [mul_assoc, hexp]; ring

private theorem integrableOn_pow_mul_exp_neg_half_hankelKernel1D {α : ℝ} (hα : -1 < α) (k : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α)
      (Set.Ioi 0) volume := by
  set r : ℝ := (α + 1) / 2
  set δ : ℝ := min r 1
  have hr : 0 < r := by dsimp [r]; linarith
  have hδ : 0 < δ := lt_min hr zero_lt_one
  set C : ℝ := (2 : ℝ) ^ (-((α - 1) / 2)) / Real.Gamma r
  set c : ℝ := ξ / Real.sqrt δ
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α)
      (volume.restrict (Set.Ioi 0)) := by
    have hm1 : Measurable fun x : ℝ ↦ hankelKernel1D α (x * ξ) :=
      (measurable_hankelKernel1D α).comp (measurable_id.mul_const ξ)
    have hm : Measurable fun x : ℝ ↦
        x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α :=
      ((((measurable_id.pow_const (2 * k)).mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2)))).mul
        hm1).mul (measurable_id.pow_const α))
    exact hm.aestronglyMeasurable
  set M : ℝ := (4 : ℝ) ^ k * (k ! : ℝ) * C * Real.exp (2 * c ^ 2)
  have hdom : IntegrableOn (fun x : ℝ ↦ M * (x ^ α * Real.exp (-8⁻¹ * x ^ 2)))
      (Set.Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 8⁻¹) hα).const_mul M
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hker := abs_hankelKernel1D_le_exp hα (mul_nonneg hx0.le hξ)
  rw [show x * ξ / Real.sqrt δ = c * x by dsimp [c]; ring] at hker
  have hexp_le : Real.exp (-4⁻¹ * x ^ 2) * Real.exp (c * x) ≤
      Real.exp (2 * c ^ 2) * Real.exp (-8⁻¹ * x ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 4 * c)])
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ x ^ (2 * k)),
    abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg (Real.rpow_nonneg hx0.le α)]
  have hCnn : 0 ≤ C := div_nonneg (Real.rpow_nonneg two_pos.le _) (Real.Gamma_pos_of_pos hr).le
  calc x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * |hankelKernel1D α (x * ξ)| * x ^ α
      ≤ ((4 : ℝ) ^ k * (k ! : ℝ) * Real.exp (-4⁻¹ * x ^ 2)) * (C * Real.exp (c * x)) * x ^ α := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le α)
        exact mul_le_mul (pow_two_mul_exp_neg_half_le k x) hker (abs_nonneg _) (by positivity)
    _ = (4 : ℝ) ^ k * (k ! : ℝ) * C * (Real.exp (-4⁻¹ * x ^ 2) * Real.exp (c * x)) * x ^ α := by
        ring
    _ ≤ (4 : ℝ) ^ k * (k ! : ℝ) * C * (Real.exp (2 * c ^ 2) * Real.exp (-8⁻¹ * x ^ 2)) * x ^ α := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (Real.rpow_nonneg hx0.le α)
    _ = M * (x ^ α * Real.exp (-8⁻¹ * x ^ 2)) := by dsimp [M]; ring

private theorem hasSum_integral_pow_mul_exp_neg_half_hankelKernel1D {α : ℝ} (hα : -1 < α) (k : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasSum
      (fun m : ℕ ↦
        ((-ξ ^ 2 / 2) ^ m / (m ! : ℝ)) *
          ((2 : ℝ) ^ k * (k ! : ℝ) * Ring.choose ((m : ℝ) + (α + 1) / 2 + (k : ℝ) - 1) k))
      (∫ x in Set.Ioi (0 : ℝ),
        x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α) := by
  set β : ℝ := (α - 1) / 2
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let F (m : ℕ) (x : ℝ) : ℝ :=
    (-1 : ℝ) ^ m * (2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (r + m)) *
      (x ^ (2 * (m : ℝ) + 2 * (k : ℝ) + α) * Real.exp (-2⁻¹ * x ^ 2))
  let bound (m : ℕ) (x : ℝ) : ℝ :=
    (2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (r + m)) *
      (x ^ (2 * (m : ℝ) + 2 * (k : ℝ) + α) * Real.exp (-2⁻¹ * x ^ 2))
  let bound0 (m : ℕ) (x : ℝ) : ℝ :=
    (4 : ℝ) ^ k * (k ! : ℝ) *
      ((2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (r + m)) *
        (x ^ (2 * (m : ℝ) + α) * Real.exp (-4⁻¹ * x ^ 2)))
  have hF_meas (m : ℕ) : AEStronglyMeasurable (F m) (volume.restrict (Set.Ioi 0)) :=
    (by dsimp [F]; fun_prop : Measurable (F m)).aestronglyMeasurable
  have hbound_nn (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ bound m x := by
    have hGm := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < r + m)
    dsimp [bound]; positivity
  have hbound0_nn (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ bound0 m x := by
    have hGm := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < r + m)
    dsimp [bound0]; positivity
  have hbound_le_bound0 (m : ℕ) {x : ℝ} (hx : 0 < x) : bound m x ≤ bound0 m x := by
    have hxp : x ^ (2 * (m : ℝ) + 2 * (k : ℝ) + α) = x ^ (2 * k) * x ^ (2 * (m : ℝ) + α) := by
      rw [show 2 * (m : ℝ) + 2 * (k : ℝ) + α = (2 * (k : ℝ)) + (2 * (m : ℝ) + α) by ring,
        Real.rpow_add hx, show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hcoeff_nn : 0 ≤ (2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (r + m)) := by
      have hGm := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < r + m)
      positivity
    dsimp [bound, bound0]
    rw [hxp]
    have hl : x ^ (2 * k) * x ^ (2 * (m : ℝ) + α) * Real.exp (-2⁻¹ * x ^ 2) =
        x ^ (2 * (m : ℝ) + α) * (x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2)) := by ring
    rw [hl]
    calc (2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (r + m)) *
          (x ^ (2 * (m : ℝ) + α) * (x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2)))
        ≤ (2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (r + m)) *
            (x ^ (2 * (m : ℝ) + α) * ((4 : ℝ) ^ k * (k ! : ℝ) * Real.exp (-4⁻¹ * x ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_two_mul_exp_neg_half_le k x) (by positivity)) hcoeff_nn
      _ = _ := by ring
  have hF_le (m : ℕ) : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ‖F m x‖ ≤ bound m x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    rw [Real.norm_eq_abs, show F m x = (-1 : ℝ) ^ m * bound m x by dsimp [F, bound]; ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hbound_nn m hx0)]
  have hbound_summable : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), Summable fun m ↦ bound m x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hs := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re r
      ((x * ξ / 2) ^ 2)).summable.mul_left
      ((2 : ℝ) ^ (-β) * (x ^ (2 * (k : ℝ) + α) * Real.exp (-2⁻¹ * x ^ 2)))
    refine hs.congr fun m ↦ ?_
    dsimp [bound]
    have hxp : x ^ (2 * (m : ℝ) + 2 * (k : ℝ) + α) = x ^ (2 * m) * x ^ (2 * (k : ℝ) + α) := by
      rw [show 2 * (m : ℝ) + 2 * (k : ℝ) + α = 2 * (m : ℝ) + (2 * (k : ℝ) + α) by ring,
        Real.rpow_add hx0, show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hxp, ← pow_mul, show (x * ξ / 2) ^ (2 * m) = x ^ (2 * m) * (ξ / 2) ^ (2 * m) by
      rw [← mul_pow]; congr 1; ring]
    ring
  have hbound0_int_val (m : ℕ) : ∫ x in Set.Ioi (0 : ℝ), bound0 m x =
      (4 : ℝ) ^ k * (k ! : ℝ) * ((2 * 4⁻¹ : ℝ) ^ (-r) * ((ξ ^ 2) ^ m / (m ! : ℝ))) := by
    have hγ : -1 < 2 * (m : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) m]
    dsimp [bound0]
    rw [show (fun x : ℝ ↦ (4 : ℝ) ^ k * (k ! : ℝ) * ((2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) /
        ((m ! : ℝ) * Real.Gamma (r + m)) * (x ^ (2 * (m : ℝ) + α) * Real.exp (-4⁻¹ * x ^ 2)))) =
        fun x ↦ ((4 : ℝ) ^ k * (k ! : ℝ) * ((2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) /
          ((m ! : ℝ) * Real.Gamma (r + m)))) * (x ^ (2 * (m : ℝ) + α) * Real.exp (-4⁻¹ * x ^ 2))
        by ext x; ring]
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_sq_Ioi hγ (by norm_num : (0 : ℝ) < 4⁻¹),
      show (2 * (m : ℝ) + α + 1) / 2 = r + m by dsimp [r]; ring,
      show -(2 * (m : ℝ) + α + 1) / 2 = -(r + m) by dsimp [r]; ring]
    have hΓ : Real.Gamma (r + m) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have h2r : (2 : ℝ) ^ (-β) * 2⁻¹ = (2 : ℝ) ^ (-r) := by
      rw [show -r = -β + (-1) by dsimp [r, β]; ring, Real.rpow_add two_pos, Real.rpow_neg_one]
    have h4r : (4⁻¹ : ℝ) ^ (-(r + (m : ℝ))) = (4⁻¹ : ℝ) ^ (-r) * (4 : ℝ) ^ m := by
      rw [show -(r + (m : ℝ)) = -r + (-(m : ℝ)) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4⁻¹),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4⁻¹) (m : ℝ), Real.rpow_natCast, inv_pow, inv_inv]
    have h24 : (2 * 4⁻¹ : ℝ) ^ (-r) = (2 : ℝ) ^ (-r) * (4⁻¹ : ℝ) ^ (-r) :=
      Real.mul_rpow two_pos.le (by norm_num)
    have hξp : (ξ / 2) ^ (2 * m) = (ξ ^ 2) ^ m / (4 : ℝ) ^ m := by
      rw [div_pow, pow_mul ξ 2 m, pow_mul (2 : ℝ) 2 m]; norm_num
    rw [h24, ← h2r, h4r, hξp]
    field_simp [hΓ]
  have hbound_int : Integrable (fun x ↦ ∑' m, bound m x) (volume.restrict (Set.Ioi 0)) := by
    refine ⟨(Measurable.tsum fun m ↦ (by dsimp [bound]; fun_prop : Measurable (bound m)))
      |>.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ x in Set.Ioi (0 : ℝ), ‖∑' m, bound m x‖ₑ ≤
        ∫⁻ x in Set.Ioi (0 : ℝ), ∑' m, ENNReal.ofReal (bound0 m x) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hbound_summable] with x hx hxs
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [Real.eNorm_eq_ofReal (tsum_nonneg fun m ↦ hbound_nn m hx0),
        ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hbound_nn m hx0) hxs]
      exact tsum_le_tsum (fun m ↦ ENNReal.ofReal_le_ofReal (hbound_le_bound0 m hx0))
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_tsum]
    · have hli (m : ℕ) : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (bound0 m x) =
          ENNReal.ofReal ((4 : ℝ) ^ k * (k ! : ℝ) *
            ((2 * 4⁻¹ : ℝ) ^ (-r) * ((ξ ^ 2) ^ m / (m ! : ℝ)))) := by
        have hint : IntegrableOn (bound0 m) (Set.Ioi 0) volume := by
          have : bound0 m = fun x ↦ ((4 : ℝ) ^ k * (k ! : ℝ) *
              ((2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (r + m)))) *
              (x ^ (2 * (m : ℝ) + α) * Real.exp (-4⁻¹ * x ^ 2)) := by
            ext x; dsimp [bound0]; ring
          rw [this]
          exact (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 4⁻¹)
            (by linarith [Nat.cast_nonneg (α := ℝ) m])).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hbound0_nn m (mem_Ioi.mp hx)),
          hbound0_int_val m]
      simp_rw [hli]
      have hexp0 : HasSum (fun m : ℕ ↦ (ξ ^ 2) ^ m / (m ! : ℝ)) (Real.exp (ξ ^ 2)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (ξ ^ 2)
      have hexp := (hexp0.mul_left ((2 * 4⁻¹ : ℝ) ^ (-r))).mul_left ((4 : ℝ) ^ k * (k ! : ℝ))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hexp.summable, hexp.tsum_eq]
      exact ENNReal.ofReal_lt_top
    · intro m
      exact (ENNReal.measurable_ofReal.comp (by dsimp [bound0]; fun_prop)).aemeasurable
  have hlim : ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
      HasSum (fun m ↦ F m x)
        (x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hs := ((hasSum_hankelKernel1D α (mul_nonneg hx0.le hξ)).mul_left
      (x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2))).mul_right (x ^ α)
    refine hs.congr_fun fun m ↦ ?_
    dsimp [F]
    have hxp : x ^ (2 * (m : ℝ) + 2 * (k : ℝ) + α) = x ^ (2 * m) * x ^ (2 * k) * x ^ α := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0,
        show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
        show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast]
    rw [hxp, show (x * ξ / 2) ^ (2 * m) = x ^ (2 * m) * (ξ / 2) ^ (2 * m) by
      rw [← mul_pow]; congr 1; ring]
    ring
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le hbound_summable
    hbound_int hlim
  refine hdom.congr_fun fun m ↦ ?_
  have hγ : -1 < 2 * (m : ℝ) + 2 * (k : ℝ) + α := by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have hrm : 0 < r + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓm : Real.Gamma (r + m) ≠ 0 := (Real.Gamma_pos_of_pos hrm).ne'
  dsimp [F]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_sq_Ioi hγ (by norm_num : (0 : ℝ) < 2⁻¹),
    show (2 * (m : ℝ) + 2 * (k : ℝ) + α + 1) / 2 = (r + (m : ℝ)) + (k : ℝ) by dsimp [r]; ring,
    show -(2 * (m : ℝ) + 2 * (k : ℝ) + α + 1) / 2 = -((r + (m : ℝ)) + (k : ℝ)) by dsimp [r]; ring,
    gamma_add_nat_eq_choose hrm k]
  have h2pow : (2⁻¹ : ℝ) ^ (-((r + (m : ℝ)) + (k : ℝ))) =
      (2 : ℝ) ^ r * (2 : ℝ) ^ m * (2 : ℝ) ^ k := by
    rw [Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_neg,
      Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast]
  have h2β : (2 : ℝ) ^ (-β) * 2⁻¹ * (2 : ℝ) ^ r = 1 := by
    have : (2 : ℝ) ^ (-β) * 2⁻¹ * (2 : ℝ) ^ r = (2 : ℝ) ^ (-β + (-1) + r) := by
      rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_neg_one]
    rw [this, show -β + -1 + r = 0 by dsimp [r, β]; ring, Real.rpow_zero]
  have hξp : (ξ / 2) ^ (2 * m) = (ξ ^ 2) ^ m / ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by
    rw [div_pow, pow_mul ξ 2 m, two_mul, pow_add]
  have hneg : (-ξ ^ 2 / 2) ^ m = (-1 : ℝ) ^ m * (ξ ^ 2) ^ m / (2 : ℝ) ^ m := by
    rw [show -ξ ^ 2 / 2 = (-1 : ℝ) * (ξ ^ 2 / 2) by ring, mul_pow, div_pow]; ring
  have harg : r + (m : ℝ) + (k : ℝ) - 1 = (m : ℝ) + r + (k : ℝ) - 1 := by ring
  rw [h2pow, hξp, hneg, harg]
  symm
  calc (-1 : ℝ) ^ m * (2 : ℝ) ^ (-β) * ((ξ ^ 2) ^ m / ((2 : ℝ) ^ m * (2 : ℝ) ^ m)) /
        ((m ! : ℝ) * Real.Gamma (r + m)) *
        (2⁻¹ * ((2 : ℝ) ^ r * (2 : ℝ) ^ m * (2 : ℝ) ^ k) *
          ((k ! : ℝ) * Ring.choose ((m : ℝ) + r + (k : ℝ) - 1) k * Real.Gamma (r + m)))
      = ((2 : ℝ) ^ (-β) * 2⁻¹ * (2 : ℝ) ^ r) * (Real.Gamma (r + m) / Real.Gamma (r + m)) *
          ((2 : ℝ) ^ m / (2 : ℝ) ^ m) *
          ((-1 : ℝ) ^ m * (ξ ^ 2) ^ m / (2 : ℝ) ^ m / (m ! : ℝ) *
            ((2 : ℝ) ^ k * (k ! : ℝ) * Ring.choose ((m : ℝ) + r + (k : ℝ) - 1) k)) := by ring
    _ = (-1 : ℝ) ^ m * (ξ ^ 2) ^ m / (2 : ℝ) ^ m / (m ! : ℝ) *
          ((2 : ℝ) ^ k * (k ! : ℝ) * Ring.choose ((m : ℝ) + r + (k : ℝ) - 1) k) := by
        rw [h2β, div_self hΓm, div_self (pow_ne_zero m two_ne_zero)]; ring

/-! ### 3. 1D and `N`-Dimensional Hankel Eigenfunction Identities -/

/-- Integrability of `laguerreBesselFun α n x * hankelKernel1D α (x * ξ) * x^α` on `(0, ∞)` for
`-1 < α` and `0 ≤ ξ`. -/
theorem integrableOn_laguerreBesselFun_mul_hankelKernel1D {α : ℝ} (hα : -1 < α) (n : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    IntegrableOn
      (fun x : ℝ ↦ laguerreBesselFun α n x * hankelKernel1D α (x * ξ) * x ^ α)
      (Set.Ioi 0) volume := by
  set r : ℝ := (α + 1) / 2
  set c : ℝ := Real.sqrt (2 / Real.Gamma r) *
    ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n))
  have heq : (fun x : ℝ ↦ laguerreBesselFun α n x * hankelKernel1D α (x * ξ) * x ^ α) =
      fun x ↦ c * ∑ k ∈ Finset.range (n + 1),
        (Polynomial.genLaguerre ℝ (r - 1) n).coeff k *
          (x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α) := by
    ext x
    rw [laguerreBesselFun_def, Polynomial.orthonormalLaguerrePoly_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
      one_mul]
    have hdeg : (Polynomial.genLaguerre ℝ (r - 1) n).natDegree < n + 1 := by
      rw [Polynomial.natDegree_genLaguerre]; exact Nat.lt_succ_self n
    rw [Polynomial.eval_eq_sum_range' hdeg]
    simp only [← pow_mul, show -x ^ 2 / 2 = -2⁻¹ * x ^ 2 by ring, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; ring
  rw [heq]
  exact (integrable_finsetSum _ fun k _ ↦
    (integrableOn_pow_mul_exp_neg_half_hankelKernel1D hα k hξ).const_mul _).const_mul c

/-- Real-valued **Hankel eigenfunction identity**: for `-1 < α`, `n : ℕ`, and `0 ≤ ξ`,
`∫ x in Ioi 0, laguerreBesselFun α n x * hankelKernel1D α (x * ξ) * x^α =
(-1)^n * laguerreBesselFun α n ξ`. -/
theorem integral_laguerreBesselFun_mul_hankelKernel1D {α : ℝ} (hα : -1 < α) (n : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫ x in Set.Ioi (0 : ℝ), laguerreBesselFun α n x * hankelKernel1D α (x * ξ) * x ^ α =
      (-1 : ℝ) ^ n * laguerreBesselFun α n ξ := by
  set r : ℝ := (α + 1) / 2
  let L : Polynomial ℝ := Polynomial.genLaguerre ℝ (r - 1) n
  have hdeg : L.natDegree < n + 1 := by
    dsimp [L]; rw [Polynomial.natDegree_genLaguerre]; exact Nat.lt_succ_self n
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      L.coeff k = (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + r - 1) (n - k) / (k ! : ℝ) := by
    dsimp [L]
    rw [Polynomial.coeff_genLaguerre_of_le ℝ (r - 1) hk,
      show r - 1 + (n : ℝ) = (n : ℝ) + r - 1 by ring]
  have hterm_sum (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      HasSum
        (fun m : ℕ ↦
          ((-ξ ^ 2 / 2) ^ m / (m ! : ℝ)) *
            ((-2 : ℝ) ^ k * Ring.choose ((n : ℝ) + r - 1) (n - k) *
              Ring.choose ((m : ℝ) + r + (k : ℝ) - 1) k))
        (L.coeff k * ∫ x in Set.Ioi (0 : ℝ),
          x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α) := by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ((hasSum_integral_pow_mul_exp_neg_half_hankelKernel1D hα k hξ).mul_left
      (L.coeff k)).congr_fun fun m ↦ ?_
    rw [hcoeff k hkn]
    have hkfac : (k ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
    have hneg2 : (-2 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by norm_num, mul_pow]
    have hch_eq : (m : ℝ) + (α + 1) / 2 + (k : ℝ) - 1 = (m : ℝ) + r + (k : ℝ) - 1 := rfl
    rw [hneg2, hch_eq]
    field_simp [hkfac]
  have hsum_lhs :
      HasSum
        (fun m : ℕ ↦
          ((-ξ ^ 2 / 2) ^ m / (m ! : ℝ)) *
            ∑ k ∈ Finset.range (n + 1),
              (-2 : ℝ) ^ k * Ring.choose ((n : ℝ) + r - 1) (n - k) *
                Ring.choose ((m : ℝ) + r + (k : ℝ) - 1) k)
        (∑ k ∈ Finset.range (n + 1), L.coeff k *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α) := by
    refine (hasSum_sum fun k hk ↦ hterm_sum k hk).congr_fun fun m ↦ ?_
    rw [Finset.mul_sum]
  have hchoose_sum (p : ℕ) :
      HasSum
        (fun m : ℕ ↦ ((-ξ ^ 2 / 2) ^ m / (m ! : ℝ)) * (m.choose p : ℝ))
        (((-ξ ^ 2 / 2) ^ p / (p ! : ℝ)) * Real.exp (-ξ ^ 2 / 2)) := by
    rw [← hasSum_nat_add_iff' p]
    have hinit : ∑ m ∈ Finset.range p, ((-ξ ^ 2 / 2) ^ m / (m ! : ℝ)) * (m.choose p : ℝ) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hm), Nat.cast_zero, mul_zero]
    rw [hinit, sub_zero]
    have hexp0 : HasSum (fun q : ℕ ↦ (-ξ ^ 2 / 2) ^ q / (q ! : ℝ)) (Real.exp (-ξ ^ 2 / 2)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-ξ ^ 2 / 2)
    refine (hexp0.mul_left ((-ξ ^ 2 / 2) ^ p / (p ! : ℝ))).congr_fun fun q ↦ ?_
    have hch : ((q + p).choose p : ℝ) * ((p ! : ℝ) * (q ! : ℝ)) = ((q + p)! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left p q)
      rw [Nat.add_sub_cancel, mul_assoc] at h
      exact_mod_cast h
    have hfac1 : ((q + p)! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos (q + p))).ne'
    have hfac2 : (p ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos p)).ne'
    have hfac3 : (q ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos q)).ne'
    have hch' : ((q + p).choose p : ℝ) = ((q + p)! : ℝ) / ((p ! : ℝ) * (q ! : ℝ)) :=
      eq_div_of_mul_eq (mul_ne_zero hfac2 hfac3) hch
    rw [pow_add, hch']
    field_simp [hfac1, hfac2, hfac3]
  have hsum_rhs :
      HasSum
        (fun m : ℕ ↦
          ((-ξ ^ 2 / 2) ^ m / (m ! : ℝ)) *
            ((-1 : ℝ) ^ n * ∑ p ∈ Finset.range (n + 1),
              (m.choose p : ℝ) * (2 : ℝ) ^ p * Ring.choose ((n : ℝ) + r - 1) (n - p)))
        ((-1 : ℝ) ^ n * (L.eval (ξ ^ 2) * Real.exp (-ξ ^ 2 / 2))) := by
    have hp (p : ℕ) (hp_mem : p ∈ Finset.range (n + 1)) :
        HasSum
          (fun m : ℕ ↦
            ((-ξ ^ 2 / 2) ^ m / (m ! : ℝ)) * (m.choose p : ℝ) *
              ((2 : ℝ) ^ p * Ring.choose ((n : ℝ) + r - 1) (n - p)))
          ((L.coeff p * (ξ ^ 2) ^ p) * Real.exp (-ξ ^ 2 / 2)) := by
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem)
      have h := (hchoose_sum p).mul_right ((2 : ℝ) ^ p * Ring.choose ((n : ℝ) + r - 1) (n - p))
      have heq : (((-ξ ^ 2 / 2) ^ p / (p ! : ℝ)) * Real.exp (-ξ ^ 2 / 2)) *
            ((2 : ℝ) ^ p * Ring.choose ((n : ℝ) + r - 1) (n - p)) =
          (L.coeff p * (ξ ^ 2) ^ p) * Real.exp (-ξ ^ 2 / 2) := by
        rw [hcoeff p hpn, show -ξ ^ 2 / 2 = (-1 : ℝ) * (ξ ^ 2) / 2 by ring, div_pow, mul_pow]
        have hp2 : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero p two_ne_zero
        field_simp [hp2]
      exact heq ▸ h
    have htot := (hasSum_sum fun p hp_mem ↦ hp p hp_mem).mul_left ((-1 : ℝ) ^ n)
    have htot_val : (-1 : ℝ) ^ n * ∑ p ∈ Finset.range (n + 1),
        (L.coeff p * (ξ ^ 2) ^ p) * Real.exp (-ξ ^ 2 / 2) =
        (-1 : ℝ) ^ n * (L.eval (ξ ^ 2) * Real.exp (-ξ ^ 2 / 2)) := by
      rw [← Finset.sum_mul, ← Polynomial.eval_eq_sum_range' hdeg]
    rw [htot_val] at htot
    refine htot.congr_fun fun m ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hsum_eq : ∑ k ∈ Finset.range (n + 1), L.coeff k *
        ∫ x in Set.Ioi (0 : ℝ),
          x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α =
      (-1 : ℝ) ^ n * (L.eval (ξ ^ 2) * Real.exp (-ξ ^ 2 / 2)) := by
    have hcongr : (fun m : ℕ ↦
        ((-ξ ^ 2 / 2) ^ m / (m ! : ℝ)) *
          ∑ k ∈ Finset.range (n + 1),
            (-2 : ℝ) ^ k * Ring.choose ((n : ℝ) + r - 1) (n - k) *
              Ring.choose ((m : ℝ) + r + (k : ℝ) - 1) k) =
        fun m : ℕ ↦
        ((-ξ ^ 2 / 2) ^ m / (m ! : ℝ)) *
          ((-1 : ℝ) ^ n * ∑ p ∈ Finset.range (n + 1),
            (m.choose p : ℝ) * (2 : ℝ) ^ p * Ring.choose ((n : ℝ) + r - 1) (n - p)) :=
      funext fun m ↦ by rw [laguerre_hankel_coeff_eq m r n]
    exact hsum_lhs.unique (hcongr ▸ hsum_rhs)
  set c : ℝ := Real.sqrt (2 / Real.Gamma r) *
    ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n))
  have hlhs_expand : ∫ x in Set.Ioi (0 : ℝ),
      laguerreBesselFun α n x * hankelKernel1D α (x * ξ) * x ^ α =
      c * ∑ k ∈ Finset.range (n + 1), L.coeff k *
        ∫ x in Set.Ioi (0 : ℝ),
          x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α := by
    have hfun : (fun x : ℝ ↦ laguerreBesselFun α n x * hankelKernel1D α (x * ξ) * x ^ α) =
        fun x ↦ c * ∑ k ∈ Finset.range (n + 1), L.coeff k *
          (x ^ (2 * k) * Real.exp (-2⁻¹ * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α) := by
      ext x
      rw [laguerreBesselFun_def, Polynomial.orthonormalLaguerrePoly_def]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
        one_mul]
      rw [show Polynomial.genLaguerre ℝ (r - 1) n = L from rfl,
        Polynomial.eval_eq_sum_range' hdeg]
      simp only [← pow_mul, show -x ^ 2 / 2 = -2⁻¹ * x ^ 2 by ring, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; ring
    rw [hfun, integral_const_mul, integral_finsetSum _ fun k _ ↦
      (integrableOn_pow_mul_exp_neg_half_hankelKernel1D hα k hξ).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [hlhs_expand, hsum_eq, laguerreBesselFun_def, Polynomial.orthonormalLaguerrePoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    one_mul]
  dsimp [c, L]; ring

/-- Complex-valued 1D **Hankel eigenfunction identity**: for `-1 < α`, `n : ℕ`, and `0 ≤ ξ`,
`hankelIntegral1D α (fun x ↦ (laguerreBesselFun α n x : ℂ)) ξ =
(-1 : ℂ)^n * (laguerreBesselFun α n ξ : ℂ)`. -/
theorem hankelIntegral1D_laguerreBesselFun {α : ℝ} (hα : -1 < α) (n : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    hankelIntegral1D α (fun x ↦ (laguerreBesselFun α n x : ℂ)) ξ =
      (-1 : ℂ) ^ n * (laguerreBesselFun α n ξ : ℂ) := by
  rw [hankelIntegral1D_def]
  have hcast : (fun x : ℝ ↦ (laguerreBesselFun α n x : ℂ) * (hankelKernel1D α (x * ξ) : ℂ) *
      ((x ^ α : ℝ) : ℂ)) =
      fun x : ℝ ↦ ((laguerreBesselFun α n x * hankelKernel1D α (x * ξ) * x ^ α : ℝ) : ℂ) := by
    ext x; simp [Complex.ofReal_mul]
  rw [hcast, integral_complex_ofReal,
    integral_laguerreBesselFun_mul_hankelKernel1D hα n hξ]
  simp [Complex.ofReal_mul]

/-- Integrability of `laguerreBesselFunPi α n x * hankelKernel α x ξ` under `besselMeasure α`. -/
theorem integrable_laguerreBesselFunPi_mul_hankelKernel {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) (n : Fin N → ℕ) (ξ : PosOrthant N) :
    Integrable
      (fun x : PosOrthant N ↦ (laguerreBesselFunPi α n x : ℂ) * (hankelKernel α x ξ : ℂ))
      (besselMeasure α) := by
  have hsf : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  rw [besselMeasure_def, (posOrthantMeasurableEquiv N).measurableEmbedding.integrable_map_iff]
  have hfun : (fun y : Fin N → PosHalfLine ↦
      (laguerreBesselFunPi α n (posOrthantMeasurableEquiv N y) : ℂ) *
        (hankelKernel α (posOrthantMeasurableEquiv N y) ξ : ℂ)) =
      fun y : Fin N → PosHalfLine ↦
        ∏ j : Fin N, ((laguerreBesselFun (α j) (n j) (y j).val : ℂ) *
          (hankelKernel1D (α j) ((y j).val * ξ.val j) : ℂ)) := by
    ext y
    simp only [laguerreBesselFunPi_def, hankelKernel_def, posOrthantMeasurableEquiv_apply_val,
      Complex.ofReal_prod, Finset.prod_mul_distrib]
  change Integrable (fun y : Fin N → PosHalfLine ↦
    (laguerreBesselFunPi α n (posOrthantMeasurableEquiv N y) : ℂ) *
      (hankelKernel α (posOrthantMeasurableEquiv N y) ξ : ℂ)) _
  rw [hfun]
  refine Integrable.fin_nat_prod (E := fun _ : Fin N ↦ PosHalfLine)
    (μ := fun j : Fin N ↦ besselMeasure1DSub (α j))
    (f := fun j yj ↦ (laguerreBesselFun (α j) (n j) yj.val : ℂ) *
      (hankelKernel1D (α j) (yj.val * ξ.val j) : ℂ)) fun j ↦ ?_
  have hξj : 0 ≤ ξ.val j := (ξ.prop j).le
  have h1 := integrableOn_laguerreBesselFun_mul_hankelKernel1D (hα j) (n j) hξj
  have hm : Measurable fun x : ℝ ↦
      (laguerreBesselFun (α j) (n j) x : ℂ) * (hankelKernel1D (α j) (x * ξ.val j) : ℂ) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_laguerreBesselFun (α j) (n j))).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_hankelKernel1D (α j)).comp (measurable_id.mul_const (ξ.val j))))
  refine ⟨(hm.comp continuous_subtypeVal.measurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_besselMeasure1DSub_eq_setLIntegral (α j) hm.eNorm]
  have heq : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ α j) *
      ‖(laguerreBesselFun (α j) (n j) x : ℂ) * (hankelKernel1D (α j) (x * ξ.val j) : ℂ)‖ₑ =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ‖laguerreBesselFun (α j) (n j) x * hankelKernel1D (α j) (x * ξ.val j) * x ^ α j‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hnorm : ‖(laguerreBesselFun (α j) (n j) x : ℂ) *
        (hankelKernel1D (α j) (x * ξ.val j) : ℂ)‖ₑ =
        ENNReal.ofReal |laguerreBesselFun (α j) (n j) x * hankelKernel1D (α j) (x * ξ.val j)| := by
      rw [← Complex.ofReal_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _)]
    congr 1
    rw [abs_mul (laguerreBesselFun (α j) (n j) x * hankelKernel1D (α j) (x * ξ.val j)),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), mul_comm]
  rw [heq]
  exact h1.2

/-- Multidimensional **Hankel eigenfunction identity**: for `∀ j, -1 < α j`, `n : Fin N → ℕ`,
and `ξ : PosOrthant N`,
`hankelIntegral α (fun x ↦ (laguerreBesselFunPi α n x : ℂ)) ξ =
(-1 : ℂ)^{∑ j, n j} * (laguerreBesselFunPi α n ξ : ℂ)`. -/
theorem hankelIntegral_laguerreBesselFunPi {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (n : Fin N → ℕ) (ξ : PosOrthant N) :
    hankelIntegral α (fun x ↦ (laguerreBesselFunPi α n x : ℂ)) ξ =
      (-1 : ℂ) ^ (∑ j : Fin N, n j) * (laguerreBesselFunPi α n ξ : ℂ) := by
  have hsf : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  rw [hankelIntegral_def, besselMeasure_def,
    (posOrthantMeasurableEquiv N).measurableEmbedding.integral_map]
  have hfun : (fun y : Fin N → PosHalfLine ↦
      (laguerreBesselFunPi α n (posOrthantMeasurableEquiv N y) : ℂ) *
        (hankelKernel α (posOrthantMeasurableEquiv N y) ξ : ℂ)) =
      fun y : Fin N → PosHalfLine ↦
        ∏ j : Fin N, ((laguerreBesselFun (α j) (n j) (y j).val : ℂ) *
          (hankelKernel1D (α j) ((y j).val * ξ.val j) : ℂ)) := by
    ext y
    simp only [laguerreBesselFunPi_def, hankelKernel_def, posOrthantMeasurableEquiv_apply_val,
      Complex.ofReal_prod, Finset.prod_mul_distrib]
  rw [hfun, integral_fin_nat_prod_eq_prod (E := fun _ : Fin N ↦ PosHalfLine)
    (μ := fun j : Fin N ↦ besselMeasure1DSub (α j))
    (fun j yj ↦ (laguerreBesselFun (α j) (n j) yj.val : ℂ) *
      (hankelKernel1D (α j) (yj.val * ξ.val j) : ℂ))]
  have hcoord (j : Fin N) :
      ∫ yj : PosHalfLine, (laguerreBesselFun (α j) (n j) yj.val : ℂ) *
          (hankelKernel1D (α j) (yj.val * ξ.val j) : ℂ) ∂(besselMeasure1DSub (α j)) =
        (-1 : ℂ) ^ (n j) * (laguerreBesselFun (α j) (n j) (ξ.val j) : ℂ) := by
    rw [integral_besselMeasure1DSub_eq_setIntegral (α j)
      (fun x : ℝ ↦ (laguerreBesselFun (α j) (n j) x : ℂ) *
        (hankelKernel1D (α j) (x * ξ.val j) : ℂ))]
    have hre : (fun x : ℝ ↦ (x ^ α j) • ((laguerreBesselFun (α j) (n j) x : ℂ) *
        (hankelKernel1D (α j) (x * ξ.val j) : ℂ))) =
        fun x : ℝ ↦ (laguerreBesselFun (α j) (n j) x : ℂ) *
          (hankelKernel1D (α j) (x * ξ.val j) : ℂ) * ((x ^ α j : ℝ) : ℂ) := by
      ext x; rw [Complex.real_smul]; ring
    rw [hre, ← hankelIntegral1D_def,
      hankelIntegral1D_laguerreBesselFun (hα j) (n j) (ξ.prop j).le]
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    laguerreBesselFunPi_def, Complex.ofReal_prod]

end MeasureTheory
