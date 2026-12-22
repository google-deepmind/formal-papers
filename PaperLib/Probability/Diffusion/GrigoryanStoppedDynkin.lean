/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.GrigoryanResolventPDE
public import PaperLib.Probability.Diffusion.RiemannianBrownian

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Progressive

/-!
# Stopped Dynkin Formula and Poisson Resolvent Comparison

Bounds the finite-time cemetery probability `(P {om | X T om = OnePoint.infty}).toReal` of an
exploding Riemannian Brownian motion by `2 * (1 - w K y)` for any smooth Dirichlet resolvent chain
`(1 - (h / 2) Δ_M) w_j = w_{j - 1}` with step size `h = 2 * T / K` (`K ≥ 32`).

## Main declarations

* `PaperLib.ProbabilityTheory.prob_infty_le_two_mul_one_sub_resolvent`: stopped Dynkin and Poisson
  telescoping upper bound `(P {om | X ⟨T, hT.le⟩ om = OnePoint.infty}).toReal ≤ 2 * (1 - w K y)`.

## References

* Karen Habermann, Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*,
  arXiv:2510.24593 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Poisson Weights, Tail Bound, and 1D Fubini Integration by Parts -/

section PoissonCalculus

private def poissonWeight (m : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u) * (u ^ m / (m.factorial : ℝ))

private lemma poissonWeight_zero (u : ℝ) : poissonWeight 0 u = Real.exp (-u) := by
  simp [poissonWeight]

private lemma poissonWeight_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ poissonWeight m u :=
  mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg hu _) (Nat.cast_nonneg _))

private lemma hasDerivAt_poissonWeight_zero (u : ℝ) :
    HasDerivAt (poissonWeight 0) (-poissonWeight 0 u) u := by
  have h : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * -1) u :=
    (hasDerivAt_id u).neg.exp
  have heq : poissonWeight 0 = fun x : ℝ ↦ Real.exp (-x) := funext poissonWeight_zero
  rw [heq]
  exact h.congr_deriv (by dsimp only; ring)

private lemma hasDerivAt_poissonWeight_succ (m : ℕ) (u : ℝ) :
    HasDerivAt (poissonWeight (m + 1)) (-poissonWeight (m + 1) u + poissonWeight m u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * -1) u :=
    (hasDerivAt_id u).neg.exp
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (m + 1) / ((m + 1).factorial : ℝ))
      ((((m + 1 : ℕ) : ℝ) * u ^ m) / ((m + 1).factorial : ℝ)) u := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 1) u).div_const ((m + 1).factorial : ℝ)
  refine (h1.mul h2).congr_deriv ?_
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [poissonWeight, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hm1, hmf]

private lemma continuous_poissonWeight (m : ℕ) : Continuous (poissonWeight m) :=
  (Real.continuous_exp.comp continuous_neg).mul ((continuous_pow m).div_const _)

private lemma hasDerivAt_sum_poissonWeight (k : ℕ) (u : ℝ) :
    HasDerivAt (fun x ↦ ∑ i ∈ Finset.range (k + 1), poissonWeight i x)
      (-poissonWeight k u) u := by
  induction k with
  | zero => simpa [Finset.sum_range_one] using hasDerivAt_poissonWeight_zero u
  | succ m ih =>
    have h1 : HasDerivAt
        (fun x ↦ (∑ i ∈ Finset.range (m + 1), poissonWeight i x) + poissonWeight (m + 1) x)
        (-poissonWeight (m + 1) u) u :=
      (ih.add (hasDerivAt_poissonWeight_succ m u)).congr_deriv (by ring)
    exact h1.congr_of_eventuallyEq
      (.of_forall fun x ↦ Finset.sum_range_succ (poissonWeight · x) (m + 1))

private lemma pow_div_factorial_le_exp (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ n / (n.factorial : ℝ) ≤ Real.exp y := by
  induction n generalizing y with
  | zero => simpa using Real.one_le_exp hy
  | succ m ih =>
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ (m + 1) / ((m + 1).factorial : ℝ))
      (f' := fun t : ℝ ↦ t ^ m / (m.factorial : ℝ))
      (fun t _ ↦ by
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        refine ((hasDerivAt_pow (m + 1) t).div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        field_simp [hm1, hmf])
      (((continuous_pow m).div_const _).intervalIntegrable 0 y)
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.exp) (f' := Real.exp) (fun t _ ↦ Real.hasDerivAt_exp t)
      (Real.continuous_exp.intervalIntegrable 0 y)
    have hmono : ∫ t in (0 : ℝ)..y, t ^ m / (m.factorial : ℝ) ≤ ∫ t in (0 : ℝ)..y, Real.exp t :=
      intervalIntegral.integral_mono_on hy (((continuous_pow m).div_const _).intervalIntegrable 0 y)
        (Real.continuous_exp.intervalIntegrable 0 y) fun t ht ↦ ih ht.1
    rw [hftc1, hftc2, zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero, Real.exp_zero] at hmono
    linarith

private lemma mul_six_sevenths_pow_le_half {K : ℕ} (hK : 32 ≤ K) :
    (K : ℝ) * (6 / 7 : ℝ) ^ K ≤ 1 / 2 := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : ((n + 1 : ℕ) : ℝ) * (6 / 7 : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith [show (6 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 6 ≤ n)]
    calc ((n + 1 : ℕ) : ℝ) * (6 / 7 : ℝ) ^ (n + 1)
        = (((n + 1 : ℕ) : ℝ) * (6 / 7 : ℝ)) * (6 / 7 : ℝ) ^ n := by rw [pow_succ]; ring
      _ ≤ (n : ℝ) * (6 / 7 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hstep (pow_nonneg (by norm_num) n)
      _ ≤ 1 / 2 := ih

private lemma sum_poissonWeight_ge_half {K : ℕ} (hK : 32 ≤ K) :
    1 / 2 ≤ ∑ m ∈ Finset.range K, poissonWeight m ((K : ℝ) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  obtain ⟨m0, rfl⟩ : ∃ m0, k = m0 + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let x : ℝ := ((m0 + 1 + 1 : ℕ) : ℝ) / 2
  have hx_pos : 0 < x := by positivity
  have hx_le_k : x ≤ ((m0 + 1 : ℕ) : ℝ) := by
    dsimp only [x]; push_cast
    linarith [show (1 : ℝ) ≤ (m0 : ℝ) by exact_mod_cast (by omega : 1 ≤ m0)]
  have hmono_k : ∀ u ∈ Icc 0 x, poissonWeight (m0 + 1) u ≤ poissonWeight (m0 + 1) x := by
    intro u hu
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := poissonWeight (m0 + 1))
      (f' := fun v ↦ -poissonWeight (m0 + 1) v + poissonWeight m0 v)
      (fun v _ ↦ hasDerivAt_poissonWeight_succ m0 v)
      (((continuous_poissonWeight (m0 + 1)).neg.add
        (continuous_poissonWeight m0)).intervalIntegrable u x)
    have hnn : 0 ≤ ∫ v in u..x, (-poissonWeight (m0 + 1) v + poissonWeight m0 v) := by
      refine intervalIntegral.integral_nonneg hu.2 fun v hv ↦ ?_
      have hv_nn : 0 ≤ v := hu.1.trans hv.1
      have hv_le : v ≤ ((m0 + 1 : ℕ) : ℝ) := hv.2.trans hx_le_k
      have hrel : poissonWeight (m0 + 1) v =
          (v / ((m0 + 1 : ℕ) : ℝ)) * poissonWeight m0 v := by
        have hm1 : ((m0 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m0)
        have hmf : (m0.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m0)
        simp only [poissonWeight, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        field_simp [hm1, hmf]
      rw [hrel]
      have hdiv_le : v / ((m0 + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr hv_le
      nlinarith [poissonWeight_nonneg m0 hv_nn]
    linarith [hftc]
  have hS_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u ↦ ∑ m ∈ Finset.range (m0 + 1 + 1), poissonWeight m u)
    (f' := fun u ↦ -poissonWeight (m0 + 1) u)
    (fun u _ ↦ hasDerivAt_sum_poissonWeight (m0 + 1) u)
    ((continuous_poissonWeight (m0 + 1)).neg.intervalIntegrable 0 x)
  have hS0 : ∑ m ∈ Finset.range (m0 + 1 + 1), poissonWeight m 0 = 1 := by
    rw [Finset.sum_range_succ']
    simp [poissonWeight]
  have hint_le : ∫ u in (0 : ℝ)..x, poissonWeight (m0 + 1) u ≤ x * poissonWeight (m0 + 1) x := by
    calc ∫ u in (0 : ℝ)..x, poissonWeight (m0 + 1) u
        ≤ ∫ _ in (0 : ℝ)..x, poissonWeight (m0 + 1) x :=
          intervalIntegral.integral_mono_on hx_pos.le
            ((continuous_poissonWeight (m0 + 1)).intervalIntegrable 0 x)
            intervalIntegrable_const hmono_k
      _ = x * poissonWeight (m0 + 1) x := by simp [smul_eq_mul]
  let k1 : ℕ := m0 + 1
  let N : ℕ := k1 + 1
  have hN_ge : 32 ≤ N := hK
  have hexp_half : Real.exp (1 / 2 : ℝ) / 2 ≤ 6 / 7 := by
    have h1 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
    have h2 : (2401 / 4096 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have hsq : (7 / 8 : ℝ) ^ 4 ≤ Real.exp (-1 / 8 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) h1 4
      rw [← Real.exp_natCast_mul] at hsq
      have hrew : ((4 : ℕ) : ℝ) * (-1 / 8 : ℝ) = -1 / 2 := by norm_num
      rw [hrew] at hsq
      linarith [show (7 / 8 : ℝ) ^ 4 = 2401 / 4096 by norm_num]
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have htail_bound : x * poissonWeight (m0 + 1) x ≤ 1 / 2 := by
    have hpow := pow_div_factorial_le_exp N (by positivity : (0 : ℝ) ≤ (N : ℝ))
    have hident : x * poissonWeight k1 x =
        (N : ℝ) * Real.exp (-x) * ((N : ℝ) ^ N / (N.factorial : ℝ)) / (2 : ℝ) ^ N := by
      have hNf : (k1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k1)
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hxN : x = (N : ℝ) / 2 := rfl
      rw [poissonWeight, hxN, div_pow, show N.factorial = (k1 + 1) * k1.factorial from
        Nat.factorial_succ k1, Nat.cast_mul, show ((k1 + 1 : ℕ) : ℝ) = (N : ℝ) from rfl,
        show (N : ℝ) ^ N = (N : ℝ) ^ k1 * (N : ℝ) from pow_succ (N : ℝ) k1,
        show (2 : ℝ) ^ N = (2 : ℝ) ^ k1 * 2 from pow_succ (2 : ℝ) k1]
      field_simp [hNf, hN0]
    have hexp_N : Real.exp (-x) * Real.exp (N : ℝ) / (2 : ℝ) ^ N =
        (Real.exp (1 / 2 : ℝ) / 2) ^ N := by
      have hsub : -(x : ℝ) + (N : ℝ) = (N : ℝ) * (1 / 2 : ℝ) := by dsimp only [x, N, k1]; ring
      rw [← Real.exp_add, hsub, Real.exp_natCast_mul, div_pow]
    calc x * poissonWeight k1 x
        ≤ (N : ℝ) * Real.exp (-x) * Real.exp (N : ℝ) / (2 : ℝ) ^ N := by
          rw [hident]
          gcongr
      _ = (N : ℝ) * (Real.exp (1 / 2 : ℝ) / 2) ^ N := by rw [← hexp_N]; ring
      _ ≤ (N : ℝ) * (6 / 7 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hexp_half N)
            (Nat.cast_nonneg N)
      _ ≤ 1 / 2 := mul_six_sevenths_pow_le_half hN_ge
  rw [intervalIntegral.integral_neg] at hS_ftc
  linarith [hS_ftc, hS0, hint_le, htail_bound]

private lemma ibp_primitive_intervalIntegral {T : ℝ} (hT : 0 < T) (G₀ : ℝ) {H c c' : ℝ → ℝ}
    (hc_deriv : ∀ s ∈ Icc 0 T, HasDerivAt c (c' s) s) (hc'_cont : Continuous c')
    (hH_meas : Measurable H) {B : ℝ} (hB : 0 ≤ B) (hH_bdd : ∀ u, |H u| ≤ B) :
    let G := fun s ↦ G₀ + ∫ u in (0 : ℝ)..s, H u
    c T * G T - c 0 * G 0 = ∫ s in (0 : ℝ)..T, (c' s * G s + c s * H s) := by
  intro G
  have hc_cont : ContinuousOn c (Icc 0 T) := fun s hs ↦
    (hc_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'_cont.continuousOn
  have hH_int : ∀ a b : ℝ, IntervalIntegrable H volume a b := fun a b ↦ by
    have : Fact (volume (uIoc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
    rw [intervalIntegrable_iff]
    exact Integrable.of_bound hH_meas.aestronglyMeasurable.restrict B
      (.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hH_bdd u)
  let F : ℝ → ℝ → ℝ := fun s u ↦ if u < s then c' s * H u else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hc'_cont.measurable.comp measurable_fst).mul (hH_meas.comp measurable_snd))
      measurable_const
  have hF_int : IntegrableOn (Function.uncurry F) (uIoc 0 T ×ˢ uIoc 0 T) volume := by
    rw [uIoc_of_le hT.le]
    have : Fact ((volume : Measure (ℝ × ℝ)) (Ioc (0 : ℝ) T ×ˢ Ioc (0 : ℝ) T) < ⊤) :=
      ⟨by change (volume.prod volume) _ < ⊤
          rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top⟩
    refine Integrable.of_bound hF_meas.aestronglyMeasurable.restrict (max Mc 0 * B) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp only [Function.uncurry, F]
    split_ifs with hlt
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hMc p.1 (Ioc_subset_Icc_self hp.1)).trans (le_max_left _ _))
        (hH_bdd p.2) (abs_nonneg _) (le_max_right _ _)
    · rw [Real.norm_eq_abs, abs_zero]; positivity
  have hswap := intervalIntegral_intervalIntegral_swap (F := F) (a := 0) (b := T) (c := 0) (d := T)
    hF_int
  have hlhs_F : ∀ s ∈ Ioc 0 T,
      ∫ u in (0 : ℝ)..T, F s u = c' s * ∫ u in (0 : ℝ)..s, H u := fun s hs ↦ by
    have hF_s1 : IntervalIntegrable (F s) volume 0 s := by
      refine ((hH_int 0 s).const_mul (c' s)).congr_ae ?_
      rw [uIoc_of_le hs.1.le, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      have hs_null : volume ({u : ℝ | ¬u ≠ s}) = 0 := by simp
      filter_upwards [MeasureTheory.ae_iff.mpr hs_null] with u hu_ne hus
      exact (ite_eq_left (lt_of_le_of_ne hus.2 hu_ne)).symm
    have hF_s2 : IntervalIntegrable (F s) volume s T :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun u hu ↦ by
        rw [uIoc_of_le hs.2] at hu; exact (ite_eq_right (not_lt_of_ge hu.1.le)).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hF_s1 hF_s2]
    have h1 : ∫ u in (0 : ℝ)..s, F s u = c' s * ∫ u in (0 : ℝ)..s, H u := by
      rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ite_eq_left hu.2
    have h2 : ∫ u in s..T, F s u = 0 := by
      rw [intervalIntegral.integral_of_le hs.2]
      refine (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
        ite_eq_right (not_lt_of_ge hu.1.le)).trans ?_
      simp
    rw [h1, h2, add_zero]
  have hrhs_F : ∀ u ∈ Ioc 0 T,
      ∫ s in (0 : ℝ)..T, F s u = (c T - c u) * H u := fun u hu ↦ by
    have hFu1 : IntervalIntegrable (fun s ↦ F s u) volume 0 u :=
      intervalIntegrable_const.congr fun s hs ↦ by
        rw [uIoc_of_le hu.1.le] at hs; exact (ite_eq_right (not_lt_of_ge hs.2)).symm
    have hFu2 : IntervalIntegrable (fun s ↦ F s u) volume u T :=
      ((hc'_cont.intervalIntegrable u T).mul_const (H u)).congr fun s hs ↦ by
        rw [uIoc_of_le hu.2] at hs; exact (ite_eq_left hs.1).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hFu1 hFu2]
    have h1 : ∫ s in (0 : ℝ)..u, F s u = 0 := by
      rw [intervalIntegral.integral_of_le hu.1.le]
      exact (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        ite_eq_right (not_lt_of_ge hs.2)).trans (by simp)
    have h2 : ∫ s in u..T, F s u = (c T - c u) * H u := by
      have hcongr : ∫ s in u..T, F s u = ∫ s in u..T, c' s * H u := by
        rw [intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_of_le hu.2]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_eq_left hs.1
      rw [hcongr, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hc_deriv s (by rw [uIcc_of_le hu.2] at hs; exact ⟨hu.1.le.trans hs.1, hs.2⟩))
          (hc'_cont.intervalIntegrable u T)]
    rw [h1, h2, zero_add]
  have hswap1 : ∫ s in (0 : ℝ)..T, c' s * (∫ u in (0 : ℝ)..s, H u) =
      ∫ u in (0 : ℝ)..T, (c T - c u) * H u := by
    rw [intervalIntegral.integral_of_le hT.le,
      ← setIntegral_congr_fun measurableSet_Ioc hlhs_F, ← intervalIntegral.integral_of_le hT.le,
      hswap, intervalIntegral.integral_of_le hT.le,
      setIntegral_congr_fun measurableSet_Ioc hrhs_F, ← intervalIntegral.integral_of_le hT.le]
  have hG_cont : Continuous G :=
    continuous_const.add (intervalIntegral.continuous_primitive hH_int 0)
  have hint_cG : IntervalIntegrable (fun s ↦ c' s * G s) volume 0 T :=
    (hc'_cont.mul hG_cont).intervalIntegrable 0 T
  have hint_cH : IntervalIntegrable (fun u ↦ c u * H u) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    obtain ⟨Mc0, hMc0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
    have : Fact (volume (Ioc (0 : ℝ) T) < ⊤) := ⟨measure_Ioc_lt_top⟩
    refine Integrable.of_bound ((hc_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc |>.mul hH_meas.aestronglyMeasurable.restrict) (max Mc0 0 * B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hMc0 u (Ioc_subset_Icc_self hu)).trans (le_max_left _ _))
      (hH_bdd u) (abs_nonneg _) (le_max_right _ _)
  have hint_cTH : IntervalIntegrable (fun u ↦ c T * H u) volume 0 T :=
    (hH_int 0 T).const_mul (c T)
  have hc_ftc : ∫ s in (0 : ℝ)..T, c' s * G₀ = (c T - c 0) * G₀ := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hc_deriv s (by rwa [uIcc_of_le hT.le] at hs))
        (hc'_cont.intervalIntegrable 0 T)]
  have hint_prim : IntervalIntegrable (fun s ↦ c' s * ∫ u in (0 : ℝ)..s, H u) volume 0 T :=
    (hc'_cont.mul (intervalIntegral.continuous_primitive hH_int 0)).intervalIntegrable 0 T
  have hint_cG0 : IntervalIntegrable (fun s ↦ c' s * G₀) volume 0 T :=
    (hc'_cont.mul continuous_const).intervalIntegrable 0 T
  have hsplitG : ∫ s in (0 : ℝ)..T, c' s * G s =
      (∫ s in (0 : ℝ)..T, c' s * G₀) + ∫ s in (0 : ℝ)..T, c' s * ∫ u in (0 : ℝ)..s, H u := by
    rw [← intervalIntegral.integral_add hint_cG0 hint_prim]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [G]; ring
  have hsplitH : ∫ u in (0 : ℝ)..T, (c T - c u) * H u =
      c T * (∫ u in (0 : ℝ)..T, H u) - ∫ u in (0 : ℝ)..T, c u * H u := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hint_cTH hint_cH, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add hint_cG hint_cH, hsplitG, hc_ftc, hswap1, hsplitH]
  dsimp only [G]; simp only [intervalIntegral.integral_same, add_zero]; ring

end PoissonCalculus

/-! ### 2. Stopped Dynkin Comparison on Regular Resolvent Domains -/

section StoppedDynkinBound

private lemma martingale_ambientNullAugmentation' {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob}
    {P : Measure Ω_prob} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M_proc : ℝ≥0 → Ω_prob → ℝ}
    (hM : Martingale M_proc ℱ P) :
    Martingale M_proc (ℱ.ambientNullAugmentation P) P := by
  have hadp : StronglyAdapted (ℱ.ambientNullAugmentation P) M_proc :=
    fun t ↦ (hM.stronglyMeasurable t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t)
  refine (hadp.martingale_iff_setIntegral_eq hM.integrable).mpr fun s t hst A hA ↦ ?_
  obtain ⟨_, B, hB, hAB⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff P s A).mp hA
  exact (setIntegral_congr_set hAB).trans
    ((hM.setIntegral_eq hst hB).trans (setIntegral_congr_set hAB.symm))

private lemma isCompact_resolventSuperlevel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Ω_dom : Opens M} {w1 : M → ℝ}
    (hcl_comp : IsCompact (closure (Ω_dom : Set M)))
    (hw1_cd : ContMDiffOn I 𝓘(ℝ) ∞ w1 Ω_dom)
    (hw1_front : ∀ p ∈ frontier (Ω_dom : Set M), Tendsto w1 (𝓝[(Ω_dom : Set M)] p) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    IsCompact {z : M | z ∈ (Ω_dom : Set M) ∧ ε ≤ w1 z} := by
  let S := {z : M | z ∈ (Ω_dom : Set M) ∧ ε ≤ w1 z}
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    have hp_clΩ : p ∈ closure (Ω_dom : Set M) := closure_mono (fun _ (h : _ ∈ S) ↦ h.1) hp
    have _ : NeBot (𝓝[S] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
    by_cases hpΩ : p ∈ (Ω_dom : Set M)
    · have htend : Tendsto w1 (𝓝[S] p) (𝓝 (w1 p)) :=
        (hw1_cd.continuousOn.continuousAt (Ω_dom.isOpen.mem_nhds hpΩ)).tendsto.mono_left
          nhdsWithin_le_nhds
      exact ⟨hpΩ, isClosed_Ici.mem_of_tendsto htend (eventually_mem_nhdsWithin.mono fun _ h ↦ h.2)⟩
    · have hp_fr : p ∈ frontier (Ω_dom : Set M) :=
        ⟨hp_clΩ, by rwa [Ω_dom.isOpen.interior_eq]⟩
      have htend : Tendsto w1 (𝓝[S] p) (𝓝 0) :=
        (hw1_front p hp_fr).mono_left (nhdsWithin_mono p fun _ h ↦ h.1)
      have hle0 : ε ≤ 0 :=
        isClosed_Ici.mem_of_tendsto htend (eventually_mem_nhdsWithin.mono fun _ h ↦ h.2)
      exact False.elim (hε.not_ge hle0)
  exact hcl_comp.of_isClosed_subset hS_closed fun _ h ↦ subset_closure h.1

/-- **Poisson–Dynkin cemetery probability bound**: for any exploding Riemannian Brownian motion `X`
started at `y ∈ Ω_dom` and any smooth Dirichlet resolvent chain `(w j)` on precompact `Ω_dom` with
step size `h = 2 * T / K` (`T > 0`, `K ≥ 32`) vanishing continuously at `∂Ω_dom`,
`(P {om | X ⟨T, hT.le⟩ om = OnePoint.infty}).toReal ≤ 2 * (1 - w K y)`. -/
theorem prob_infty_le_two_mul_one_sub_resolvent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {P : Measure Ω_prob}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω_prob → OnePoint M}
    {y : M} {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 32 ≤ K)
    {Ω_dom : Opens M} {w : ℕ → M → ℝ}
    (hy_Ω : y ∈ (Ω_dom : Set M))
    (hcl_comp : IsCompact (closure (Ω_dom : Set M)))
    (hw0 : ∀ x : M, w 0 x = 1)
    (hw_pde : ∀ j : ℕ, 1 ≤ j → ContMDiffOn I 𝓘(ℝ) ∞ (w j) Ω_dom ∧
      ∀ x ∈ (Ω_dom : Set M),
        w j x - ((2 * T / (K : ℝ)) / 2) * laplaceBeltrami I (w j) x = w (j - 1) x)
    (hw_mono : ∀ j : ℕ, ∀ x ∈ (Ω_dom : Set M), 0 ≤ w j x ∧ w j x ≤ 1 ∧ w (j + 1) x ≤ w j x)
    (hw1_front : ∀ p ∈ frontier (Ω_dom : Set M), Tendsto (w 1) (𝓝[(Ω_dom : Set M)] p) (𝓝 0)) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    IsExplodingRiemannianBrownianMotion I y ℱ X P →
      (P {om | X ⟨T, hT.le⟩ om = OnePoint.infty}).toReal ≤ 2 * (1 - w K y) := by
  dsimp only
  let _ : ProperSpace M := properSpace_of_completeSpace I
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro hX
  rcases isExplodingRiemannianBrownianMotion_iff.mp hX with ⟨hP, h0, hcont, _, hadp, hsol⟩
  let h : ℝ := 2 * T / (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hh_pos : 0 < h := div_pos (by linarith) hK_pos
  obtain ⟨_, χ_dom, _, hcl_sub_Vχ, _, _, hχ_one_V, hχ_01⟩ :=
    exists_smooth_cutoff_on_domain (I := I) (Ω := (⊤ : Opens M)) hcl_comp (subset_univ _)
  have hχ_mem : (χ_dom : M → ℝ) ∈ smoothCompactSupportDomain I M :=
    mem_smoothCompactSupportDomain_iff.mpr ⟨χ_dom.contMDiff, χ_dom.hasCompactSupport⟩
  let T_nn : ℝ≥0 := ⟨T, hT.le⟩
  let F_exit : Ω_prob → ℝ := fun om ↦ 1 - onePointZeroExt (χ_dom : M → ℝ) (X T_nn om)
  have hF_sm : StronglyMeasurable F_exit :=
    stronglyMeasurable_const.sub ((hadp hχ_mem T_nn).mono (ℱ.le T_nn))
  have hF_01 : ∀ om, 0 ≤ F_exit om ∧ F_exit om ≤ 1 := fun om ↦ by
    dsimp only [F_exit]
    induction X T_nn om using OnePoint.rec with
    | infty => simp
    | coe z => simp [onePointZeroExt_coe]; constructor <;> linarith [(hχ_01 z).1, (hχ_01 z).2]
  have hF_int : Integrable F_exit P :=
    Integrable.of_bound hF_sm.aestronglyMeasurable 1 (.of_forall fun om ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_01 om).1]; exact (hF_01 om).2)
  have hprob_le_int : (P {om | X T_nn om = OnePoint.infty}).toReal ≤ ∫ om, F_exit om ∂P := by
    let A := {om : Ω_prob | 1 ≤ F_exit om}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const hF_sm.measurable
    have hsub : {om | X T_nn om = OnePoint.infty} ⊆ A := fun om hom ↦ by
      change 1 ≤ 1 - onePointZeroExt (χ_dom : M → ℝ) (X T_nn om); rw [hom]; simp
    have hle_enn : P {om | X T_nn om = OnePoint.infty} ≤ ENNReal.ofReal (∫ om, F_exit om ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall fun om ↦ (hF_01 om).1)]
      calc P {om | X T_nn om = OnePoint.infty} ≤ P A := measure_mono hsub
        _ = ∫⁻ om, A.indicator 1 om ∂P := (lintegral_indicator_one hA_meas).symm
        _ ≤ ∫⁻ om, ENNReal.ofReal (F_exit om) ∂P := lintegral_mono fun om ↦ by
            by_cases hom : om ∈ A
            · rw [indicator_of_mem hom, Pi.one_apply, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal hom
            · rw [indicator_of_notMem hom]; exact zero_le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (integral_nonneg fun om ↦ (hF_01 om).1))
  have hw_mono_le : ∀ {i j : ℕ}, i ≤ j → ∀ x ∈ (Ω_dom : Set M), w j x ≤ w i x := by
    intro i j hij x hx
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hw_mono m x hx).2.2.trans ih
  have hmain_ε : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * (1 / 2) * (∫ om, F_exit om ∂P) ≤ 1 - w K y := by
    intro ε hε_pos hε_lt1
    classical
    let S_ε := {z : M | z ∈ (Ω_dom : Set M) ∧ ε ≤ w 1 z}
    have hS_comp : IsCompact S_ε :=
      isCompact_resolventSuperlevel hcl_comp (hw_pde 1 le_rfl).1 hw1_front hε_pos
    have hK0_comp : IsCompact (S_ε ∪ {y}) := hS_comp.union isCompact_singleton
    have hK0_sub : S_ε ∪ {y} ⊆ (Ω_dom : Set M) :=
      union_subset (fun _ hz ↦ hz.1) (singleton_subset_iff.mpr hy_Ω)
    obtain ⟨V_ε, θ_ε, hV_open, hK0_V, hclV_Ω, _, hθ_one, hθ_01⟩ :=
      exists_smooth_cutoff_on_domain (I := I) hK0_comp hK0_sub
    have hV_sub_Ω : V_ε ⊆ (Ω_dom : Set M) := subset_closure.trans hclV_Ω
    obtain ⟨U_ε, η_ε, _, hK0_U, _, _, hη_one, _⟩ :=
      exists_smooth_cutoff_on_domain (I := I) (Ω := ⟨V_ε, hV_open⟩) hK0_comp hK0_V
    let ℱ' := ℱ.ambientNullAugmentation P
    let S_bad : Set Ω_prob := {om | ¬(X 0 om = (y : OnePoint M) ∧ Continuous (fun t ↦ X t om))}
    let N_bad : Set Ω_prob := toMeasurable P S_bad
    have hN_null : P N_bad = 0 := (measure_toMeasurable S_bad).trans (h0.and hcont)
    have hN_sm (t : ℝ≥0) : MeasurableSet[ℱ' t] N_bad :=
      ℱ.measurableSet_ambientNullAugmentation_of_null P t (measurableSet_toMeasurable P S_bad)
        hN_null
    let X' : ℝ≥0 → Ω_prob → OnePoint M := fun t om ↦
      if om ∈ N_bad then (y : OnePoint M) else X t om
    have hX'0 (om : Ω_prob) : X' 0 om = (y : OnePoint M) := by
      dsimp only [X']; split_ifs with hom
      · rfl
      · exact (Classical.not_not.mp fun hn ↦ hom (subset_toMeasurable P S_bad hn)).1
    have hX'_cont (om : Ω_prob) : Continuous (fun t : ℝ≥0 ↦ X' t om) := by
      dsimp only [X']
      by_cases hom : om ∈ N_bad
      · simp only [hom, ↓reduceIte]; exact continuous_const
      · simp only [hom, ↓reduceIte]
        exact (Classical.not_not.mp fun hn ↦ hom (subset_toMeasurable P S_bad hn)).2
    have hX'_adp : ∀ ⦃φ : M → ℝ⦄, φ ∈ smoothCompactSupportDomain I M →
        StronglyAdapted ℱ' (fun t om ↦ onePointZeroExt φ (X' t om)) := fun φ hφ t ↦ by
      have heq : (fun om ↦ onePointZeroExt φ (X' t om)) = fun om ↦
          if om ∈ N_bad then φ y else onePointZeroExt φ (X t om) := by
        ext om; dsimp only [X']; split_ifs <;> simp
      dsimp only; rw [heq]
      exact stronglyMeasurable_const.ite (hN_sm t)
        ((hadp hφ t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t))
    have hη_dom : (η_ε : M → ℝ) ∈ smoothCompactSupportDomain I M :=
      mem_smoothCompactSupportDomain_iff.mpr ⟨η_ε.contMDiff, η_ε.hasCompactSupport⟩
    let Y_ε : ℝ≥0 → Ω_prob → ℝ := fun t om ↦ onePointZeroExt (η_ε : M → ℝ) (X' t om)
    have hY_cont (om : Ω_prob) : Continuous (fun t ↦ Y_ε t om) :=
      (continuous_onePointZeroExt η_ε.continuous η_ε.hasCompactSupport).comp (hX'_cont om)
    let σ_ε : Ω_prob → WithTop ℝ≥0 :=
      fun om ↦ Function.hittingAfter (Y_ε · om) (Iic (1 / 2 : ℝ)) 0
    have hσ_stop : IsStoppingTime ℱ' σ_ε :=
      Adapted.isStoppingTime_hittingAfter_of_isClosed
        (fun t ↦ (hX'_adp hη_dom t).measurable) hY_cont isClosed_Iic 0
    have hσ_meas : Measurable σ_ε := hσ_stop.measurable'
    have hbefore_σ : ∀ {u : ℝ≥0} {om : Ω_prob}, (u : WithTop ℝ≥0) < σ_ε om →
        ∃ z ∈ V_ε, X' u om = (z : OnePoint M) := fun {u om} hu ↦ by
      have hgt : 1 / 2 < Y_ε u om :=
        not_le.mp (Function.notMem_of_lt_hittingAfter (zero_le : (0 : ℝ≥0) ≤ u) hu)
      induction hXu : X' u om using OnePoint.rec with
      | infty =>
        have : Y_ε u om = 0 := by simp [Y_ε, hXu]
        linarith
      | coe z =>
        have hz_ne : (η_ε : M → ℝ) z ≠ 0 := by
          have : 1 / 2 < (η_ε : M → ℝ) z := by simpa [Y_ε, hXu] using hgt
          linarith
        exact ⟨z, η_ε.tsupport_subset (subset_tsupport _ hz_ne), rfl⟩
    let f : ℕ → M → ℝ := fun j ↦
      if j = 0 then 1 else cutoffMulExtend (Ω_dom : Set M) θ_ε (w j)
    let g : ℕ → OnePoint M → ℝ := fun j z ↦
      if j = 0 then 0 else 1 - onePointZeroExt (f j) z
    have hf_01 : ∀ j : ℕ, 1 ≤ j → ∀ x : M, 0 ≤ f j x ∧ f j x ≤ 1 := fun j hj x ↦ by
      have hj0 : j ≠ 0 := by omega
      dsimp only [f]; rw [ite_eq_right hj0]
      by_cases hxΩ : x ∈ (Ω_dom : Set M)
      · rw [cutoffMulExtend_of_mem hxΩ]
        exact ⟨mul_nonneg (hθ_01 x).1 (hw_mono j x hxΩ).1, by
          nlinarith [(hθ_01 x).1, (hθ_01 x).2, (hw_mono j x hxΩ).1, (hw_mono j x hxΩ).2.1]⟩
      · rw [cutoffMulExtend_of_notMem hxΩ]; exact ⟨le_rfl, zero_le_one⟩
    have hg_01 : ∀ j : ℕ, ∀ z : OnePoint M, 0 ≤ g j z ∧ g j z ≤ 1 := fun j z ↦ by
      by_cases hj : j = 0
      · simp [g, hj]
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
        dsimp only [g]; rw [ite_eq_right hj]
        induction z using OnePoint.rec with
        | infty => simp
        | coe x =>
          simp only [onePointZeroExt_coe]
          exact ⟨sub_nonneg.mpr (hf_01 j hj1 x).2, sub_le_self 1 (hf_01 j hj1 x).1⟩
    have hg_mono : ∀ j : ℕ, 1 ≤ j → ∀ z : OnePoint M, g (j - 1) z ≤ g j z := fun j hj z ↦ by
      by_cases hj1 : j = 1
      · subst hj1; simp only [Nat.sub_self, g, ↓reduceIte]; exact (hg_01 1 z).1
      · have hj2 : 2 ≤ j := by omega
        have hj0 : j ≠ 0 := by omega
        have hjm0 : j - 1 ≠ 0 := by omega
        dsimp only [g]; rw [ite_eq_right hjm0, ite_eq_right hj0]
        induction z using OnePoint.rec with
        | infty => simp
        | coe x =>
          simp only [onePointZeroExt_coe]
          have hfle : f j x ≤ f (j - 1) x := by
            dsimp only [f]; rw [ite_eq_right hj0, ite_eq_right hjm0]
            by_cases hxΩ : x ∈ (Ω_dom : Set M)
            · rw [cutoffMulExtend_of_mem hxΩ, cutoffMulExtend_of_mem hxΩ]
              exact mul_le_mul_of_nonneg_left (hw_mono_le (Nat.sub_le j 1) x hxΩ) (hθ_01 x).1
            · rw [cutoffMulExtend_of_notMem hxΩ, cutoffMulExtend_of_notMem hxΩ]
          linarith
    have hf_cd : ∀ j : ℕ, 1 ≤ j → ContMDiff I 𝓘(ℝ) ∞ (f j) := fun j hj ↦ by
      dsimp only [f]; rw [ite_eq_right (by omega : j ≠ 0)]
      exact contMDiff_cutoffMulExtend Ω_dom.isOpen (hw_pde j hj).1 θ_ε.contMDiff
        θ_ε.tsupport_subset
    have hf_supp : ∀ j : ℕ, 1 ≤ j → HasCompactSupport (f j) := fun j hj ↦ by
      dsimp only [f]; rw [ite_eq_right (by omega : j ≠ 0)]
      exact hasCompactSupport_cutoffMulExtend θ_ε.hasCompactSupport
    have hf_dom : ∀ j : ℕ, 1 ≤ j → f j ∈ smoothCompactSupportDomain I M := fun j hj ↦
      mem_smoothCompactSupportDomain_iff.mpr ⟨hf_cd j hj, hf_supp j hj⟩
    have hf_on_V : ∀ j : ℕ, 1 ≤ j → ∀ z ∈ V_ε,
        f j z = w j z ∧ halfLaplaceBeltrami I (f j) z = (1 / h) * (w j z - w (j - 1) z) := by
      intro j hj z hzV
      have hj0 : j ≠ 0 := by omega
      have hev : f j =ᶠ[𝓝 z] w j := by
        filter_upwards [hV_open.mem_nhds hzV] with z' hz'
        dsimp only [f]; rw [ite_eq_right hj0, cutoffMulExtend_of_mem (hV_sub_Ω hz'), hθ_one z' hz',
          one_mul]
      refine ⟨hev.eq_of_nhds, ?_⟩
      have hΔ : laplaceBeltrami I (f j) z = laplaceBeltrami I (w j) z :=
        laplaceBeltrami_congr_nhds ((hf_cd j hj).contMDiffAt.of_le (by simp)) hev
      have hpde := (hw_pde j hj).2 z (hV_sub_Ω hzV)
      rw [halfLaplaceBeltrami_apply, hΔ]
      have h_eq : h = 2 * T / (K : ℝ) := rfl
      rw [← h_eq] at hpde
      field_simp [hh_pos.ne'] at hpde ⊢; linarith
    have hg_at_exit : ∀ j : ℕ, 1 ≤ j → ∀ {s : ℝ≥0} {om : Ω_prob}, σ_ε om ≤ (s : WithTop ℝ≥0) →
        1 - ε ≤ stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε s om := by
      intro j hj s om hσs
      obtain ⟨τ, hστ, _, hYτ⟩ :=
        isClosed_Iic.exists_hittingAfter_eq_of_isRightContinuous (X := Y_ε)
          (hY_cont om).isRightContinuous (ne_top_of_le_ne_top WithTop.coe_ne_top hσs)
      have hstop_eq : stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε s om = g j (X' τ om) := by
        rw [stoppedProcess_eq_of_ge hσs]
        dsimp only [stoppedValue, σ_ε]
        rw [hστ]
        rfl
      rw [hstop_eq]
      dsimp only [g]; rw [ite_eq_right (by omega : j ≠ 0)]
      induction hXτ : X' τ om using OnePoint.rec with
      | infty => simp [hε_pos.le]
      | coe z =>
        simp only [onePointZeroExt_coe]
        have hz_not_K0 : z ∉ S_ε ∪ {y} := fun hzK ↦ by
          have : (η_ε : M → ℝ) z = 1 := hη_one z (hK0_U hzK)
          have hle : (η_ε : M → ℝ) z ≤ 1 / 2 := by simpa [Y_ε, hXτ] using hYτ
          linarith
        have hz_not_S : z ∉ S_ε := fun hzS ↦ hz_not_K0 (Or.inl hzS)
        have hfj_le : f j z ≤ ε := by
          dsimp only [f]; rw [ite_eq_right (by omega : j ≠ 0)]
          by_cases hzΩ : z ∈ (Ω_dom : Set M)
          · have hw1_lt : w 1 z < ε := not_le.mp fun hge ↦ hz_not_S ⟨hzΩ, hge⟩
            rw [cutoffMulExtend_of_mem hzΩ]
            calc θ_ε z * w j z ≤ 1 * w j z :=
                  mul_le_mul_of_nonneg_right (hθ_01 z).2 (hw_mono j z hzΩ).1
              _ = w j z := one_mul _
              _ ≤ w 1 z := hw_mono_le hj z hzΩ
              _ ≤ ε := hw1_lt.le
          · rw [cutoffMulExtend_of_notMem hzΩ]; exact hε_pos.le
        linarith
    let G : ℕ → ℝ → ℝ := fun j r ↦
      if j = 0 then 0
      else ∫ om, stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε r.toNNReal om ∂P
    let A : ℕ → ℝ → ℝ := fun j u ↦
      if j = 0 then 0
      else ∫ om, (if (u.toNNReal : WithTop ℝ≥0) < σ_ε om then g j (X' u.toNNReal om) else 0) ∂P
    let D : ℕ → ℝ → ℝ := fun j u ↦ G j u - A j u
    have hZA_sm : ∀ j : ℕ, 1 ≤ j →
        StronglyMeasurable (fun p : ℝ × Ω_prob ↦
          if (p.1.toNNReal : WithTop ℝ≥0) < σ_ε p.2 then g j (X' p.1.toNNReal p.2) else 0) := by
      intro j hj
      have hj0 : j ≠ 0 := by omega
      have hgj_adp : StronglyAdapted ℱ' (fun t om ↦ g j (X' t om)) := fun t ↦ by
        simp only [g, hj0, ↓reduceIte]
        exact stronglyMeasurable_const.sub (hX'_adp (hf_dom j hj) t)
      have hgj_rc : ∀ om, IsRightContinuous (fun t ↦ g j (X' t om)) := fun om t ↦ by
        have hc : Continuous (fun t ↦ g j (X' t om)) := by
          simp only [g, hj0, ↓reduceIte]
          exact continuous_const.sub
            ((continuous_onePointZeroExt (hf_cd j hj).continuous (hf_supp j hj)).comp
              (hX'_cont om))
        exact hc.continuousAt.continuousWithinAt
      have hgj_prog := hgj_adp.isStronglyProgressive_of_isRightContinuous hgj_rc
      have hgj_joint : StronglyMeasurable (fun p : ℝ × Ω_prob ↦ g j (X' p.1.toNNReal p.2)) := by
        let approx : ℕ → ℝ × Ω_prob → ℝ := fun n p ↦
          g j (X' (min p.1.toNNReal (n : ℝ≥0)) p.2)
        have hsm_n (n : ℕ) : StronglyMeasurable (approx n) := by
          have hn := (hgj_prog (n : ℝ≥0)).mono
            (sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ'.le (n : ℝ≥0))))
          let φ_n : ℝ × Ω_prob → Iic (n : ℝ≥0) × Ω_prob :=
            fun p ↦ (⟨min p.1.toNNReal (n : ℝ≥0), min_le_right _ _⟩, p.2)
          have hφ_n : Measurable φ_n :=
            (((continuous_real_toNNReal.measurable.comp measurable_fst).min
              measurable_const).subtype_mk).prodMk measurable_snd
          exact hn.comp_measurable hφ_n
        refine stronglyMeasurable_of_tendsto atTop hsm_n (tendsto_pi_nhds.mpr fun p ↦ ?_)
        obtain ⟨N0, hN0⟩ := exists_nat_ge p.1.toNNReal
        exact tendsto_const_nhds.congr' ((eventually_ge_atTop N0).mono fun n hn ↦ by
          dsimp only [approx]; rw [min_eq_left (hN0.trans (Nat.cast_le.mpr hn))])
      exact hgj_joint.ite
        (measurableSet_lt
          (WithTop.continuous_coe.measurable.comp
            (continuous_real_toNNReal.measurable.comp measurable_fst))
          (hσ_meas.comp measurable_snd))
        stronglyMeasurable_const
    have hA_meas : ∀ j : ℕ, Measurable (A j) := fun j ↦ by
      by_cases hj : j = 0
      · simp [A, hj, measurable_const]
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
        have hsm := (hZA_sm j hj1).integral_prod_right' (ν := P)
        simpa [A, hj] using hsm.measurable
    have hA_01 : ∀ j : ℕ, ∀ u : ℝ, 0 ≤ A j u ∧ A j u ≤ 1 := fun j u ↦ by
      by_cases hj : j = 0
      · simp [A, hj]
      · dsimp only [A]; rw [ite_eq_right hj]
        have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
        have hint : Integrable
            (fun om ↦ if (u.toNNReal : WithTop ℝ≥0) < σ_ε om then
              g j (X' u.toNNReal om) else 0) P :=
          Integrable.of_bound
            ((hZA_sm j hj1).comp_measurable (measurable_prodMk_left (x := u))).aestronglyMeasurable
            1 (.of_forall fun om ↦ by
              split_ifs
              · rw [Real.norm_eq_abs, abs_of_nonneg (hg_01 j _).1]; exact (hg_01 j _).2
              · simp)
        refine ⟨integral_nonneg fun om ↦ by split_ifs; exacts [(hg_01 j _).1, le_rfl], ?_⟩
        calc ∫ om, (if (u.toNNReal : WithTop ℝ≥0) < σ_ε om then g j (X' u.toNNReal om) else 0) ∂P
            ≤ ∫ _, (1 : ℝ) ∂P := integral_mono hint (integrable_const 1) fun om ↦ by
                split_ifs; exacts [(hg_01 j _).2, zero_le_one]
          _ = 1 := by simp [Measure.real]
    have hD_step : ∀ u : ℝ, 0 ≤ D 1 u ∧ ∀ j : ℕ, 2 ≤ j → D (j - 1) u ≤ D j u := fun u ↦ by
      let s := u.toNNReal
      have hstop_int : ∀ j : ℕ, 1 ≤ j →
          Integrable (stoppedProcess (fun t om ↦ g j (X' t om)) σ_ε s) P := fun j hj ↦ by
        have hj0 : j ≠ 0 := by omega
        have hadp_g : StronglyAdapted ℱ' (fun t om ↦ g j (X' t om)) := fun t ↦ by
          simp only [g, hj0, ↓reduceIte]
          exact stronglyMeasurable_const.sub (hX'_adp (hf_dom j hj) t)
        have hcont_g : ∀ om, Continuous (fun t ↦ g j (X' t om)) := fun om ↦ by
          simp only [g, hj0, ↓reduceIte]
          exact continuous_const.sub
            ((continuous_onePointZeroExt (hf_cd j hj).continuous (hf_supp j hj)).comp
              (hX'_cont om))
        have hsm := hadp_g.stronglyMeasurable_stoppedProcess hcont_g hσ_stop s
        exact Integrable.of_bound hsm.aestronglyMeasurable 1 (.of_forall fun om ↦ by
          change ‖g j (X' _ om)‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_01 j _).1]; exact (hg_01 j _).2)
      have hA_int : ∀ j : ℕ, 1 ≤ j →
          Integrable (fun om ↦ if (s : WithTop ℝ≥0) < σ_ε om then g j (X' s om) else 0) P :=
        fun j hj ↦ Integrable.of_bound
          ((hZA_sm j hj).comp_measurable (measurable_prodMk_left (x := u))).aestronglyMeasurable
          1 (.of_forall fun om ↦ by
            split_ifs
            · rw [Real.norm_eq_abs, abs_of_nonneg (hg_01 j _).1]; exact (hg_01 j _).2
            · simp)
      have hD_eq : ∀ j : ℕ, 1 ≤ j →
          D j u = ∫ om, (if σ_ε om ≤ (s : WithTop ℝ≥0) then
            stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε s om else 0) ∂P := fun j hj ↦ by
        have hj0 : j ≠ 0 := by omega
        dsimp only [D, G, A]; rw [ite_eq_right hj0, ite_eq_right hj0,
          ← integral_sub (hstop_int j hj) (hA_int j hj)]
        refine integral_congr_ae (.of_forall fun om ↦ ?_)
        dsimp only
        by_cases hle : σ_ε om ≤ (s : WithTop ℝ≥0)
        · rw [ite_eq_right (not_lt_of_ge hle), ite_eq_left hle, sub_zero]
        · have hlt : (s : WithTop ℝ≥0) < σ_ε om := not_le.mp hle
          rw [ite_eq_left hlt, ite_eq_right hle, stoppedProcess_eq_of_le hlt.le, sub_self]
      refine ⟨?_, fun j hj2 ↦ ?_⟩
      · rw [hD_eq 1 le_rfl]
        exact integral_nonneg fun om ↦ by split_ifs; exacts [(hg_01 1 _).1, le_rfl]
      · rw [hD_eq (j - 1) (by omega), hD_eq j (by omega)]
        have hint1 : Integrable (fun om ↦ if σ_ε om ≤ (s : WithTop ℝ≥0) then
            stoppedProcess (fun t om' ↦ g (j - 1) (X' t om')) σ_ε s om else 0) P :=
          ((hstop_int (j - 1) (by omega)).sub (hA_int (j - 1) (by omega))).congr
            (.of_forall fun om ↦ by
              simp only [Pi.sub_apply]
              by_cases hle : σ_ε om ≤ (s : WithTop ℝ≥0)
              · rw [ite_eq_right (not_lt_of_ge hle), ite_eq_left hle, sub_zero]
              · have hlt : (s : WithTop ℝ≥0) < σ_ε om := not_le.mp hle
                rw [ite_eq_left hlt, ite_eq_right hle,
                  stoppedProcess_eq_of_le hlt.le, sub_self])
        have hint2 : Integrable (fun om ↦ if σ_ε om ≤ (s : WithTop ℝ≥0) then
            stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε s om else 0) P :=
          ((hstop_int j (by omega)).sub (hA_int j (by omega))).congr
            (.of_forall fun om ↦ by
              simp only [Pi.sub_apply]
              by_cases hle : σ_ε om ≤ (s : WithTop ℝ≥0)
              · rw [ite_eq_right (not_lt_of_ge hle), ite_eq_left hle, sub_zero]
              · have hlt : (s : WithTop ℝ≥0) < σ_ε om := not_le.mp hle
                rw [ite_eq_left hlt, ite_eq_right hle,
                  stoppedProcess_eq_of_le hlt.le, sub_self])
        refine integral_mono hint1 hint2 fun om ↦ ?_
        split_ifs with hle
        · exact hg_mono j (by omega) _
        · exact le_rfl
    have hG_ode : ∀ j : ℕ, 1 ≤ j → ∀ r ∈ Icc 0 T,
        G j r = (1 - w j y) + ∫ u in (0 : ℝ)..r, (1 / h) * (A j u - A (j - 1) u) := by
      intro j hj r hr
      have hj0 : j ≠ 0 := by omega
      let s : ℝ≥0 := r.toNNReal
      have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
      let M_j := dynkinProcess (onePointHalfLaplaceBeltrami I) X' (onePointZeroExt (f j))
      have hMX : Martingale
          (dynkinProcess (onePointHalfLaplaceBeltrami I) X (onePointZeroExt (f j))) ℱ' P :=
        martingale_ambientNullAugmentation' (hsol.martingale_dynkinProcess ⟨f j, hf_dom j hj, rfl⟩)
      have hMj_eq (t : ℝ≥0) : M_j t = fun om ↦
          if om ∈ N_bad then -(∫ u in (0 : ℝ)..(t : ℝ), halfLaplaceBeltrami I (f j) y)
          else dynkinProcess (onePointHalfLaplaceBeltrami I) X (onePointZeroExt (f j)) t om := by
        ext om
        by_cases hom : om ∈ N_bad
        · simp [M_j, dynkinProcess_apply, X', hom]
        · simp [M_j, dynkinProcess_apply, X', hom]
      have hMj_mart : Martingale M_j ℱ' P :=
        hMX.congr (fun t ↦ by
          rw [hMj_eq t]; exact stronglyMeasurable_const.ite (hN_sm t) (hMX.stronglyMeasurable t))
          fun t ↦ by
            filter_upwards [compl_mem_ae_iff.mpr hN_null] with om hom
            rw [hMj_eq t]; simp [show om ∉ N_bad from hom]
      have hLf_cont : Continuous (onePointHalfLaplaceBeltrami I (onePointZeroExt (f j))) := by
        rw [onePointHalfLaplaceBeltrami_onePointZeroExt]
        exact continuous_onePointZeroExt
          (continuous_halfLaplaceBeltrami ((hf_cd j hj).of_le (by simp)))
          (hf_supp j hj).halfLaplaceBeltrami
      have hMj_cont : ∀ om, Continuous (fun t : ℝ≥0 ↦ M_j t om) := fun om ↦ by
        have hq : ∀ om', Continuous (fun u : ℝ ↦
            onePointHalfLaplaceBeltrami I (onePointZeroExt (f j)) (X' u.toNNReal om')) :=
          fun om' ↦ hLf_cont.comp ((hX'_cont om').comp continuous_real_toNNReal)
        exact (((continuous_onePointZeroExt (hf_cd j hj).continuous (hf_supp j hj)).comp
          (hX'_cont om)).sub continuous_const).sub
          ((intervalIntegral.continuous_primitive (fun a b ↦ (hq om).intervalIntegrable a b) 0).comp
            NNReal.continuous_coe)
      have hMj_stop : Martingale (stoppedProcess M_j σ_ε) ℱ' P :=
        hMj_mart.stoppedProcess_of_ae_isRightContinuous
          (hMj_mart.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
            fun om t ↦ (hMj_cont om).continuousAt.continuousWithinAt)
          (.of_forall fun om t ↦ (hMj_cont om).continuousAt.continuousWithinAt) hσ_stop
      have hexp0 : ∫ om, stoppedProcess M_j σ_ε s om ∂P = 0 := by
        have hset := hMj_stop.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ s) MeasurableSet.univ
        rw [Measure.restrict_univ] at hset
        rw [← hset]
        refine integral_eq_zero_of_ae (.of_forall fun om ↦ ?_)
        rw [stoppedProcess_eq_of_le (τ := σ_ε)
          (Function.start_le_hittingAfter (Y_ε · om) (Iic (1 / 2 : ℝ)) 0)]
        simp [M_j]
      have hfj_y : f j y = w j y := (hf_on_V j hj y (hK0_V (Or.inr (mem_singleton y)))).1
      have hdrift_pw : ∀ om : Ω_prob,
          stoppedProcess M_j σ_ε s om =
            (1 - w j y) - stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε s om +
              (1 / h) * ∫ u in (0 : ℝ)..r,
                (if (u.toNNReal : WithTop ℝ≥0) < σ_ε om then
                  g j (X' u.toNNReal om) - g (j - 1) (X' u.toNNReal om) else 0) := by
        intro om
        let τ_om : ℝ≥0 := (min (s : WithTop ℝ≥0) (σ_ε om)).untopA
        have hcoe_τ : ((τ_om : ℝ≥0) : WithTop ℝ≥0) = min (s : WithTop ℝ≥0) (σ_ε om) := by
          obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.mp
            (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left (s : WithTop ℝ≥0) (σ_ε om)))
          dsimp only [τ_om]; rw [← ht0]; rfl
        have hτ_le_s : τ_om ≤ s := WithTop.coe_le_coe.mp (hcoe_τ.trans_le (min_le_left _ _))
        have hτ_le_r : (τ_om : ℝ) ≤ r := hs_coe ▸ NNReal.coe_le_coe.mpr hτ_le_s
        have hM_val : stoppedProcess M_j σ_ε s om = M_j τ_om om := rfl
        have hg_val : stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε s om = g j (X' τ_om om) := rfl
        rw [hM_val, hg_val]
        dsimp only [M_j, dynkinProcess_apply, g]
        rw [ite_eq_right hj0, hX'0 om, onePointZeroExt_coe, hfj_y]
        have hint_eq : ∫ u in (0 : ℝ)..(τ_om : ℝ),
              onePointHalfLaplaceBeltrami I (onePointZeroExt (f j)) (X' u.toNNReal om) =
            -(1 / h) * ∫ u in (0 : ℝ)..r,
              (if (u.toNNReal : WithTop ℝ≥0) < σ_ε om then
                g j (X' u.toNNReal om) - g (j - 1) (X' u.toNNReal om) else 0) := by
          rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg τ_om),
            intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
          have hsub_Ioo : Ioo (0 : ℝ) (τ_om : ℝ) ⊆ Ioo (0 : ℝ) r :=
            Ioo_subset_Ioo_right hτ_le_r
          have hset0 : ∫ u in Ioo (0 : ℝ) (τ_om : ℝ),
                -(1 / h) * (if (u.toNNReal : WithTop ℝ≥0) < σ_ε om then
                  g j (X' u.toNNReal om) - g (j - 1) (X' u.toNNReal om) else 0) =
              ∫ u in Ioo (0 : ℝ) r,
                -(1 / h) * (if (u.toNNReal : WithTop ℝ≥0) < σ_ε om then
                  g j (X' u.toNNReal om) - g (j - 1) (X' u.toNNReal om) else 0) := by
            rw [← integral_indicator measurableSet_Ioo,
              ← integral_indicator measurableSet_Ioo]
            refine integral_congr_ae (.of_forall fun u ↦ ?_)
            by_cases hu_r : u ∈ Ioo (0 : ℝ) r
            · by_cases hu_τ : u < (τ_om : ℝ)
              · rw [indicator_of_mem (s := Ioo (0 : ℝ) (τ_om : ℝ)) ⟨hu_r.1, hu_τ⟩,
                  indicator_of_mem hu_r]
              · have hnot_σ : ¬(u.toNNReal : WithTop ℝ≥0) < σ_ε om := by
                  intro hlt_σ
                  have hs_pos : (0 : ℝ) < (s : ℝ) := hs_coe ▸ hu_r.1.trans hu_r.2
                  have hu_lt_s : u.toNNReal < s := by
                    simpa [Real.toNNReal_coe] using
                      (Real.toNNReal_lt_toNNReal_iff hs_pos).mpr (hs_coe.symm ▸ hu_r.2)
                  have hlt_min : (u.toNNReal : WithTop ℝ≥0) < min (s : WithTop ℝ≥0) (σ_ε om) :=
                    lt_min (WithTop.coe_lt_coe.mpr hu_lt_s) hlt_σ
                  rw [← hcoe_τ, WithTop.coe_lt_coe] at hlt_min
                  have : (u.toNNReal : ℝ) < (τ_om : ℝ) := NNReal.coe_lt_coe.mpr hlt_min
                  rw [Real.coe_toNNReal u hu_r.1.le] at this
                  linarith
                rw [indicator_of_notMem (s := Ioo (0 : ℝ) (τ_om : ℝ)) fun hm ↦ hu_τ hm.2,
                  indicator_of_mem hu_r, ite_eq_right hnot_σ, mul_zero]
            · rw [indicator_of_notMem (s := Ioo (0 : ℝ) (τ_om : ℝ)) fun hm ↦ hu_r (hsub_Ioo hm),
                indicator_of_notMem hu_r]
          rw [← hset0]
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have hu_lt_τ : u.toNNReal < τ_om := by
            simpa [Real.toNNReal_coe] using
              (Real.toNNReal_lt_toNNReal_iff (hu.1.trans hu.2)).mpr hu.2
          have hlt_σ : (u.toNNReal : WithTop ℝ≥0) < σ_ε om :=
            (WithTop.coe_lt_coe.mpr hu_lt_τ).trans_le (hcoe_τ.trans_le (min_le_right _ _))
          obtain ⟨z, hzV, hXz⟩ := hbefore_σ hlt_σ
          obtain ⟨hfz, hLfz⟩ := hf_on_V j hj z hzV
          rw [ite_eq_left hlt_σ, onePointHalfLaplaceBeltrami_onePointZeroExt, hXz,
            onePointZeroExt_coe, hLfz]
          by_cases hj1 : j = 1
          · subst hj1
            simp only [Nat.sub_self, g, Nat.one_ne_zero, ↓reduceIte, onePointZeroExt_coe, hfz,
              hw0 z]
            ring
          · have hjm0 : j - 1 ≠ 0 := by omega
            have hfz_prev := (hf_on_V (j - 1) (by omega) z hzV).1
            simp only [g, ite_eq_right hj0, ite_eq_right hjm0, onePointZeroExt_coe, hfz, hfz_prev]
            ring
        rw [hint_eq]; ring
      let Z_diff : ℝ → Ω_prob → ℝ := fun u om ↦
        if (u.toNNReal : WithTop ℝ≥0) < σ_ε om then
          g j (X' u.toNNReal om) - g (j - 1) (X' u.toNNReal om) else 0
      have hZ_sm : StronglyMeasurable (Function.uncurry Z_diff) := by
        by_cases hj1 : j = 1
        · subst hj1
          have heqZ : Function.uncurry Z_diff = fun p : ℝ × Ω_prob ↦
              if (p.1.toNNReal : WithTop ℝ≥0) < σ_ε p.2 then g 1 (X' p.1.toNNReal p.2) else 0 := by
            ext ⟨u, om⟩; simp [Function.uncurry, Z_diff, g]
          rw [heqZ]; exact hZA_sm 1 le_rfl
        · have heqZ : Function.uncurry Z_diff =
              (fun p : ℝ × Ω_prob ↦
                if (p.1.toNNReal : WithTop ℝ≥0) < σ_ε p.2 then g j (X' p.1.toNNReal p.2) else 0) -
              (fun p : ℝ × Ω_prob ↦
                if (p.1.toNNReal : WithTop ℝ≥0) < σ_ε p.2 then
                  g (j - 1) (X' p.1.toNNReal p.2) else 0) := by
            ext ⟨u, om⟩; dsimp only [Function.uncurry, Z_diff, Pi.sub_apply]
            split_ifs <;> ring
          rw [heqZ]; exact (hZA_sm j hj).sub (hZA_sm (j - 1) (by omega))
      have hZ_prod_int : Integrable (Function.uncurry Z_diff)
          ((volume.restrict (uIoc 0 r)).prod P) := by
        have : Fact (volume (uIoc 0 r) < ⊤) := ⟨measure_Ioc_lt_top⟩
        exact Integrable.of_bound hZ_sm.aestronglyMeasurable 1 (.of_forall fun ⟨u, om⟩ ↦ by
          dsimp only [Function.uncurry, Z_diff]
          split_ifs
          · rw [Real.norm_eq_abs, abs_le]
            have hb1 := hg_01 j (X' u.toNNReal om)
            have hb2 := hg_01 (j - 1) (X' u.toNNReal om)
            exact ⟨by linarith, by linarith⟩
          · rw [Real.norm_eq_abs, abs_zero]; exact zero_le_one)
      have hswap_Z := intervalIntegral_integral_swap (a := 0) (b := r) (μ := P) hZ_prod_int
      have hstop_g_int : Integrable (stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε s) P := by
        have hadp_g : StronglyAdapted ℱ' (fun t om ↦ g j (X' t om)) := fun t ↦ by
          simp only [g, hj0, ↓reduceIte]
          exact stronglyMeasurable_const.sub (hX'_adp (hf_dom j hj) t)
        have hcont_g : ∀ om, Continuous (fun t ↦ g j (X' t om)) := fun om ↦ by
          simp only [g, hj0, ↓reduceIte]
          exact continuous_const.sub
            ((continuous_onePointZeroExt (hf_cd j hj).continuous (hf_supp j hj)).comp
              (hX'_cont om))
        exact Integrable.of_bound
          (hadp_g.stronglyMeasurable_stoppedProcess hcont_g hσ_stop s).aestronglyMeasurable 1
          (.of_forall fun om ↦ by
            change ‖g j (X' _ om)‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_01 j _).1]; exact (hg_01 j _).2)
      have hZ_int_om : Integrable (fun om ↦ ∫ u in (0 : ℝ)..r, Z_diff u om) P := by
        simp_rw [intervalIntegral.integral_of_le hr.1]
        have hZ_ioc : Integrable (Function.uncurry Z_diff)
            ((volume.restrict (Ioc 0 r)).prod P) := by
          rwa [uIoc_of_le hr.1] at hZ_prod_int
        exact hZ_ioc.integral_prod_right
      have hint_part1 : Integrable
          (fun om ↦ (1 - w j y) - stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε s om) P :=
        (integrable_const (1 - w j y)).sub hstop_g_int
      have hint_part2 : Integrable
          (fun om ↦ (1 / h) * ∫ u in (0 : ℝ)..r, Z_diff u om) P :=
        hZ_int_om.const_mul (1 / h)
      have hint_pw := integral_congr_ae (μ := P) (.of_forall hdrift_pw)
      rw [hexp0, integral_add hint_part1 hint_part2,
        integral_sub (integrable_const (1 - w j y)) hstop_g_int, integral_const, Measure.real,
        measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul, ← hswap_Z] at hint_pw
      have hZ_eq_A : ∀ u : ℝ, ∫ om, Z_diff u om ∂P = A j u - A (j - 1) u := fun u ↦ by
        by_cases hj1 : j = 1
        · subst hj1
          simp only [Nat.sub_self, A, ↓reduceIte, sub_zero, show (1 : ℕ) ≠ 0 by decide]
          exact integral_congr_ae (.of_forall fun om ↦ by simp [Z_diff, g])
        · have hjm0 : j - 1 ≠ 0 := by omega
          have hint1 : Integrable
              (fun om ↦ if (u.toNNReal : WithTop ℝ≥0) < σ_ε om then
                g j (X' u.toNNReal om) else 0) P :=
            Integrable.of_bound
              ((hZA_sm j hj).comp_measurable (measurable_prodMk_left (x := u))).aestronglyMeasurable
              1 (.of_forall fun om ↦ by
                split_ifs
                · rw [Real.norm_eq_abs, abs_of_nonneg (hg_01 j _).1]; exact (hg_01 j _).2
                · simp)
          have hint2 : Integrable
              (fun om ↦ if (u.toNNReal : WithTop ℝ≥0) < σ_ε om then
                g (j - 1) (X' u.toNNReal om) else 0) P :=
            Integrable.of_bound
              ((hZA_sm (j - 1) (by omega)).comp_measurable
                (measurable_prodMk_left (x := u))).aestronglyMeasurable 1
              (.of_forall fun om ↦ by
                split_ifs
                · rw [Real.norm_eq_abs, abs_of_nonneg (hg_01 (j - 1) _).1]
                  exact (hg_01 (j - 1) _).2
                · simp)
          dsimp only [A]; rw [ite_eq_right hj0, ite_eq_right hjm0, ← integral_sub hint1 hint2]
          exact integral_congr_ae (.of_forall fun om ↦ by dsimp only [Z_diff]; split_ifs <;> ring)
      simp_rw [hZ_eq_A] at hint_pw
      rw [← intervalIntegral.integral_const_mul] at hint_pw
      dsimp only [G]; rw [ite_eq_right hj0]
      linarith
    let c : ℕ → ℝ → ℝ := fun j u ↦
      if 1 ≤ j ∧ j ≤ K then poissonWeight (K - j) (u / h) else 0
    let c' : ℕ → ℝ → ℝ := fun j u ↦
      if 1 ≤ j ∧ j ≤ K then
        if j = K then -(1 / h) * poissonWeight 0 (u / h)
        else -(1 / h) * poissonWeight (K - j) (u / h) +
          (1 / h) * poissonWeight (K - (j + 1)) (u / h)
      else 0
    have hc_eq : ∀ j ∈ Finset.Icc 1 K, c j = fun x : ℝ ↦ poissonWeight (K - j) (x / h) :=
      fun j hj ↦ funext fun _ ↦ ite_eq_left (Finset.mem_Icc.mp hj)
    have hc_deriv : ∀ j ∈ Finset.Icc 1 K, ∀ u : ℝ, HasDerivAt (c j) (c' j u) u := by
      intro j hj u
      have hj_mem : 1 ≤ j ∧ j ≤ K := Finset.mem_Icc.mp hj
      have hdiv : HasDerivAt (fun x : ℝ ↦ x / h) (1 / h) u := by
        simpa [one_div] using (hasDerivAt_id u).div_const h
      rw [hc_eq j hj]
      dsimp only [c']; rw [ite_eq_left hj_mem]
      by_cases hjK : j = K
      · subst hjK; simp only [Nat.sub_self, ↓reduceIte]
        refine ((hasDerivAt_poissonWeight_zero (u / h)).comp u hdiv).congr_deriv ?_
        ring
      · rw [ite_eq_right hjK]
        have hsub_succ : K - j = (K - (j + 1)) + 1 := by omega
        rw [hsub_succ]
        refine ((hasDerivAt_poissonWeight_succ (K - (j + 1)) (u / h)).comp u hdiv).congr_deriv ?_
        ring
    have hc'_cont : ∀ j ∈ Finset.Icc 1 K, Continuous (c' j) := fun j hj ↦ by
      have hj_mem : 1 ≤ j ∧ j ≤ K := Finset.mem_Icc.mp hj
      dsimp only [c']; simp only [ite_eq_left hj_mem]
      split_ifs
      · exact continuous_const.mul
          ((continuous_poissonWeight 0).comp (continuous_id.div_const h))
      · exact (continuous_const.mul
          ((continuous_poissonWeight (K - j)).comp (continuous_id.div_const h))).add
          (continuous_const.mul
            ((continuous_poissonWeight (K - (j + 1))).comp (continuous_id.div_const h)))
    let H_j : ℕ → ℝ → ℝ := fun j u ↦ (1 / h) * (A j u - A (j - 1) u)
    have hH_meas : ∀ j : ℕ, Measurable (H_j j) :=
      fun j ↦ measurable_const.mul ((hA_meas j).sub (hA_meas (j - 1)))
    have hH_bdd : ∀ j : ℕ, ∀ u : ℝ, |H_j j u| ≤ 1 / h := fun j u ↦ by
      dsimp only [H_j]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hh_pos)]
      have habs : |A j u - A (j - 1) u| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [(hA_01 j u).1, (hA_01 (j - 1) u).2],
          by linarith [(hA_01 j u).2, (hA_01 (j - 1) u).1]⟩
      nlinarith [one_div_pos.mpr hh_pos]
    let G_tilde : ℕ → ℝ → ℝ := fun j s ↦ (1 - w j y) + ∫ u in (0 : ℝ)..s, H_j j u
    have hG_eq_tilde : ∀ j ∈ Finset.Icc 1 K, ∀ s ∈ Icc 0 T, G j s = G_tilde j s :=
      fun j hj s hs ↦ hG_ode j (Finset.mem_Icc.mp hj).1 s hs
    have hibp_j : ∀ j ∈ Finset.Icc 1 K,
        c j T * G j T - c j 0 * (1 - w j y) =
          ∫ u in (0 : ℝ)..T, (c' j u * G j u + c j u * H_j j u) := by
      intro j hj
      have hibp := ibp_primitive_intervalIntegral hT (1 - w j y)
        (fun s _ ↦ hc_deriv j hj s) (hc'_cont j hj) (hH_meas j) (one_div_pos.mpr hh_pos).le
        (hH_bdd j)
      dsimp only at hibp
      have hGT : (1 - w j y) + ∫ u in (0 : ℝ)..T, H_j j u = G j T :=
        (hG_eq_tilde j hj T ⟨hT.le, le_rfl⟩).symm
      have hG0 : (1 - w j y) + ∫ u in (0 : ℝ)..(0 : ℝ), H_j j u = 1 - w j y := by simp
      rw [hGT, hG0] at hibp
      rw [hibp]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hT.le] at hu
      rw [hG_eq_tilde j hj u hu]
    have hint_term : ∀ j ∈ Finset.Icc 1 K,
        IntervalIntegrable (fun u ↦ c' j u * G j u + c j u * H_j j u) volume 0 T := by
      intro j hj
      have hG_tilde_cont : Continuous (G_tilde j) := by
        refine continuous_const.add (intervalIntegral.continuous_primitive (fun a b ↦ ?_) 0)
        have : Fact (volume (uIoc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
        rw [intervalIntegrable_iff]
        exact Integrable.of_bound (hH_meas j).aestronglyMeasurable.restrict (1 / h)
          (.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hH_bdd j u)
      have hc_cont_j : Continuous (c j) := by
        rw [hc_eq j hj]
        exact (continuous_poissonWeight (K - j)).comp (continuous_id.div_const h)
      have hint1 : IntervalIntegrable (fun u ↦ c' j u * G j u) volume 0 T :=
        (((hc'_cont j hj).mul hG_tilde_cont).intervalIntegrable 0 T).congr fun u hu ↦ by
          rw [uIoc_of_le hT.le] at hu; exact congrArg (c' j u * ·)
            (hG_eq_tilde j hj u (Ioc_subset_Icc_self hu)).symm
      have hint2 : IntervalIntegrable (fun u ↦ c j u * H_j j u) volume 0 T := by
        have : Fact (volume (uIoc 0 T) < ⊤) := ⟨measure_Ioc_lt_top⟩
        obtain ⟨Mcj, hMcj⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont_j.continuousOn
        rw [intervalIntegrable_iff]
        refine Integrable.of_bound
          (hc_cont_j.aestronglyMeasurable.restrict.mul (hH_meas j).aestronglyMeasurable.restrict)
          (max Mcj 0 * (1 / h)) ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        rw [uIoc_of_le hT.le] at hu
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hMcj u (Ioc_subset_Icc_self hu)).trans (le_max_left _ _))
          (hH_bdd j u) (abs_nonneg _) (le_max_right _ _)
      exact hint1.add hint2
    have hint_finset_sum : ∀ S : Finset ℕ,
        (∀ j ∈ S, IntervalIntegrable (fun u ↦ c' j u * G j u + c j u * H_j j u) volume 0 T) →
        IntervalIntegrable (fun u ↦ ∑ j ∈ S, (c' j u * G j u + c j u * H_j j u)) volume 0 T ∧
          ∑ j ∈ S, (∫ u in (0 : ℝ)..T, (c' j u * G j u + c j u * H_j j u)) =
            ∫ u in (0 : ℝ)..T, ∑ j ∈ S, (c' j u * G j u + c j u * H_j j u) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro _; simp [intervalIntegrable_const]
      | cons a s ha ih =>
        intro hs
        obtain ⟨h_int_s, h_eq_s⟩ := ih (fun j hj ↦ hs j (Finset.mem_cons_of_mem hj))
        have h_int_a := hs a (Finset.mem_cons_self a s)
        simp only [Finset.sum_cons]
        exact ⟨h_int_a.add h_int_s,
          by rw [h_eq_s, ← intervalIntegral.integral_add h_int_a h_int_s]⟩
    have hsum_ibp : ∑ j ∈ Finset.Icc 1 K, (c j T * G j T - c j 0 * (1 - w j y)) =
        ∫ u in (0 : ℝ)..T, ∑ j ∈ Finset.Icc 1 K, (c' j u * G j u + c j u * H_j j u) := by
      rw [Finset.sum_congr rfl fun j hj ↦ hibp_j j hj,
        (hint_finset_sum (Finset.Icc 1 K) hint_term).2]
    have hsum_c0 : ∑ j ∈ Finset.Icc 1 K, c j 0 * (1 - w j y) = 1 - w K y := by
      rw [Finset.sum_eq_single K]
      · dsimp only [c]
        rw [ite_eq_left ⟨by omega, le_rfl⟩, Nat.sub_self, zero_div, poissonWeight_zero, neg_zero,
          Real.exp_zero, one_mul]
      · intro j hj hjK
        have hj_mem := Finset.mem_Icc.mp hj
        have hpos_sub : K - j ≠ 0 := by omega
        dsimp only [c]
        rw [ite_eq_left hj_mem, zero_div, poissonWeight, zero_pow hpos_sub, zero_div, mul_zero,
          zero_mul]
      · intro hnot
        exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    have htele_nonpos : ∀ u ∈ Icc 0 T,
        ∑ j ∈ Finset.Icc 1 K, (c' j u * G j u + c j u * H_j j u) ≤ 0 := by
      intro u hu
      have hIcc_eq : Finset.Icc 1 K = Finset.Ico 1 K ∪ {K} := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.Ico 1 K) {K} := by simp
      have hsplit_c' : ∑ j ∈ Finset.Icc 1 K, c' j u * G j u =
          (-(1 / h)) * ∑ j ∈ Finset.Icc 1 K, c j u * G j u +
            (1 / h) * ∑ j ∈ Finset.Icc 2 K, c j u * G (j - 1) u := by
        nth_rw 1 [hIcc_eq]
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
        have hc_val : ∀ m : ℕ, 1 ≤ m → m ≤ K → c m u = poissonWeight (K - m) (u / h) :=
          fun m hm1 hmK ↦ ite_eq_left ⟨hm1, hmK⟩
        have h1 : ∑ j ∈ Finset.Ico 1 K, c' j u * G j u =
            ∑ j ∈ Finset.Ico 1 K, (-(1 / h) * c j u * G j u) +
              ∑ j ∈ Finset.Ico 1 K, ((1 / h) * c (j + 1) u * G j u) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_ico := Finset.mem_Ico.mp hj
          rw [hc_val j hj_ico.1 hj_ico.2.le, hc_val (j + 1) (by omega) (by omega)]
          dsimp only [c']
          rw [ite_eq_left ⟨hj_ico.1, hj_ico.2.le⟩, ite_eq_right hj_ico.2.ne]
          ring
        have hK_c' : c' K u * G K u = -(1 / h) * c K u * G K u := by
          rw [hc_val K (by omega) le_rfl]
          dsimp only [c']
          rw [ite_eq_left ⟨by omega, le_rfl⟩, ite_eq_left rfl, Nat.sub_self]
        have hshift : ∑ j ∈ Finset.Ico 1 K, ((1 / h) * c (j + 1) u * G j u) =
            (1 / h) * ∑ m ∈ Finset.Icc 2 K, c m u * G (m - 1) u := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
            (fun m hm ↦ ⟨m - 1, ?_, by have := Finset.mem_Icc.mp hm; omega⟩)
            fun j _ ↦ by simp [mul_assoc]
          · have := Finset.mem_Ico.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · have := Finset.mem_Icc.mp hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hcomb : (∑ j ∈ Finset.Ico 1 K, (-(1 / h) * c j u * G j u)) +
              (-(1 / h) * c K u * G K u) =
            (-(1 / h)) * ∑ j ∈ Finset.Icc 1 K, c j u * G j u := by
          rw [hIcc_eq, Finset.sum_union hdisj, Finset.sum_singleton, mul_add,
            Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · ring
        rw [h1, hK_c', hshift]; linarith [hcomb]
      have hsplit_H : ∑ j ∈ Finset.Icc 1 K, c j u * H_j j u =
          (1 / h) * ∑ j ∈ Finset.Icc 1 K, c j u * A j u -
            (1 / h) * ∑ j ∈ Finset.Icc 2 K, c j u * A (j - 1) u := by
        have hIcc_1 : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h1_not : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
        have hA0 : A 0 u = 0 := by simp [A]
        have hexp : ∑ j ∈ Finset.Icc 1 K, c j u * H_j j u =
            (1 / h) * ∑ j ∈ Finset.Icc 1 K, c j u * A j u -
              (1 / h) * ∑ j ∈ Finset.Icc 1 K, c j u * A (j - 1) u := by
          simp only [H_j, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hexp]; congr 1; congr 1
        rw [hIcc_1, Finset.sum_insert h1_not, Nat.sub_self, hA0, mul_zero, zero_add]
      have hId : ∑ j ∈ Finset.Icc 1 K, (c' j u * G j u + c j u * H_j j u) =
          -(1 / h) * (c 1 u * D 1 u +
            ∑ j ∈ Finset.Icc 2 K, c j u * (D j u - D (j - 1) u)) := by
        have hIcc_1 : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h1_not : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
        rw [Finset.sum_add_distrib, hsplit_c', hsplit_H]
        have hGD : ∑ j ∈ Finset.Icc 1 K, c j u * G j u -
              ∑ j ∈ Finset.Icc 1 K, c j u * A j u =
            c 1 u * D 1 u + ∑ j ∈ Finset.Icc 2 K, c j u * D j u := by
          rw [← Finset.sum_sub_distrib, hIcc_1, Finset.sum_insert h1_not]
          simp only [D, mul_sub]
        have hGD_prev : ∑ j ∈ Finset.Icc 2 K, c j u * G (j - 1) u -
              ∑ j ∈ Finset.Icc 2 K, c j u * A (j - 1) u =
            ∑ j ∈ Finset.Icc 2 K, c j u * D (j - 1) u := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp only [D, mul_sub]
        have hsum_sub : ∑ j ∈ Finset.Icc 2 K, c j u * D j u -
              ∑ j ∈ Finset.Icc 2 K, c j u * D (j - 1) u =
            ∑ j ∈ Finset.Icc 2 K, c j u * (D j u - D (j - 1) u) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
        have halg :
            ((-(1 / h)) * ∑ j ∈ Finset.Icc 1 K, c j u * G j u +
              (1 / h) * ∑ j ∈ Finset.Icc 2 K, c j u * G (j - 1) u) +
            ((1 / h) * ∑ j ∈ Finset.Icc 1 K, c j u * A j u -
              (1 / h) * ∑ j ∈ Finset.Icc 2 K, c j u * A (j - 1) u) =
            -(1 / h) * ((∑ j ∈ Finset.Icc 1 K, c j u * G j u -
                ∑ j ∈ Finset.Icc 1 K, c j u * A j u) -
              (∑ j ∈ Finset.Icc 2 K, c j u * G (j - 1) u -
                ∑ j ∈ Finset.Icc 2 K, c j u * A (j - 1) u)) := by ring
        rw [halg, hGD, hGD_prev, add_sub_assoc, hsum_sub]
      rw [hId]
      have hc_nn : ∀ j ∈ Finset.Icc 1 K, 0 ≤ c j u := fun j hj ↦ by
        dsimp only [c]; rw [ite_eq_left (Finset.mem_Icc.mp hj)]
        exact poissonWeight_nonneg _ (div_nonneg hu.1 hh_pos.le)
      have hterm1 : 0 ≤ c 1 u * D 1 u :=
        mul_nonneg (hc_nn 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) (hD_step u).1
      have hterm2 : 0 ≤ ∑ j ∈ Finset.Icc 2 K, c j u * (D j u - D (j - 1) u) :=
        Finset.sum_nonneg fun j hj ↦ mul_nonneg
          (hc_nn j (Finset.mem_Icc.mpr
            ⟨by have := Finset.mem_Icc.mp hj; omega, (Finset.mem_Icc.mp hj).2⟩))
          (sub_nonneg.mpr ((hD_step u).2 j (Finset.mem_Icc.mp hj).1))
      have hh_inv_nn : 0 ≤ 1 / h := (one_div_pos.mpr hh_pos).le
      nlinarith
    have hsum_le_rhs : ∑ j ∈ Finset.Icc 1 K, c j T * G j T ≤ 1 - w K y := by
      have hint_le0 : ∫ u in (0 : ℝ)..T,
          ∑ j ∈ Finset.Icc 1 K, (c' j u * G j u + c j u * H_j j u) ≤ 0 := by
        have hnn : 0 ≤ ∫ u in (0 : ℝ)..T,
            -(∑ j ∈ Finset.Icc 1 K, (c' j u * G j u + c j u * H_j j u)) :=
          intervalIntegral.integral_nonneg hT.le fun u hu ↦ neg_nonneg.mpr (htele_nonpos u hu)
        rwa [intervalIntegral.integral_neg, Left.nonneg_neg_iff] at hnn
      rw [Finset.sum_sub_distrib, hsum_c0] at hsum_ibp
      linarith
    have hGJ_lower : ∀ j ∈ Finset.Icc 1 K, (1 - ε) * (∫ om, F_exit om ∂P) ≤ G j T := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj0 : j ≠ 0 := by omega
      have hT_toNN : T.toNNReal = T_nn := by ext; exact Real.coe_toNNReal T hT.le
      dsimp only [G]; rw [ite_eq_right hj0, hT_toNN, ← integral_const_mul]
      have hstop_int : Integrable (stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε T_nn) P := by
        have hadp_g : StronglyAdapted ℱ' (fun t om ↦ g j (X' t om)) := fun t ↦ by
          simp only [g, hj0, ↓reduceIte]
          exact stronglyMeasurable_const.sub (hX'_adp (hf_dom j hj1) t)
        have hcont_g : ∀ om, Continuous (fun t ↦ g j (X' t om)) := fun om ↦ by
          simp only [g, hj0, ↓reduceIte]
          exact continuous_const.sub
            ((continuous_onePointZeroExt (hf_cd j hj1).continuous (hf_supp j hj1)).comp
              (hX'_cont om))
        exact Integrable.of_bound
          (hadp_g.stronglyMeasurable_stoppedProcess hcont_g hσ_stop T_nn).aestronglyMeasurable 1
          (.of_forall fun om ↦ by
            change ‖g j (X' _ om)‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_01 j _).1]; exact (hg_01 j _).2)
      refine integral_mono_ae (hF_int.const_mul (1 - ε)) hstop_int ?_
      filter_upwards [compl_mem_ae_iff.mpr hN_null] with om hom_good
      have hXT_eq : X' T_nn om = X T_nn om := by dsimp only [X']; rw [ite_eq_right hom_good]
      by_cases hσT : σ_ε om ≤ (T_nn : WithTop ℝ≥0)
      · calc (1 - ε) * F_exit om ≤ (1 - ε) * 1 :=
              mul_le_mul_of_nonneg_left (hF_01 om).2 (by linarith)
          _ = 1 - ε := mul_one _
          _ ≤ stoppedProcess (fun t om' ↦ g j (X' t om')) σ_ε T_nn om := hg_at_exit j hj1 hσT
      · have hlt : (T_nn : WithTop ℝ≥0) < σ_ε om := not_le.mp hσT
        obtain ⟨z, hzV, hXz⟩ := hbefore_σ hlt
        have hz_clΩ : z ∈ closure (Ω_dom : Set M) := subset_closure (hV_sub_Ω hzV)
        have hF0 : F_exit om = 0 := by
          dsimp only [F_exit]; rw [← hXT_eq, hXz, onePointZeroExt_coe,
            hχ_one_V z (hcl_sub_Vχ hz_clΩ), sub_self]
        rw [hF0, mul_zero]; exact (hg_01 j _).1
    have hTh : T / h = (K : ℝ) / 2 := by
      dsimp only [h]; field_simp [hT.ne', hK_pos.ne']
    have hsum_cT : ∑ j ∈ Finset.Icc 1 K, c j T =
        ∑ m ∈ Finset.range K, poissonWeight m ((K : ℝ) / 2) := by
      refine Finset.sum_bij (fun j _ ↦ K - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
        (fun m hm ↦ ⟨K - m, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega),
          by have := Finset.mem_range.mp hm; omega⟩)
        fun j hj ↦ ?_
      dsimp only [c]; rw [ite_eq_left (Finset.mem_Icc.mp hj), hTh]
    have hsum_ge_half : 1 / 2 ≤ ∑ j ∈ Finset.Icc 1 K, c j T := by
      rw [hsum_cT]; exact sum_poissonWeight_ge_half hK
    have hcT_nn : ∀ j ∈ Finset.Icc 1 K, 0 ≤ c j T := fun j hj ↦ by
      dsimp only [c]; rw [ite_eq_left (Finset.mem_Icc.mp hj)]
      exact poissonWeight_nonneg _ (div_nonneg hT.le hh_pos.le)
    have hint_F_nn : 0 ≤ ∫ om, F_exit om ∂P := integral_nonneg fun om ↦ (hF_01 om).1
    calc (1 - ε) * (1 / 2) * (∫ om, F_exit om ∂P)
        ≤ (1 - ε) * (∑ j ∈ Finset.Icc 1 K, c j T) * (∫ om, F_exit om ∂P) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_ge_half (by linarith)) hint_F_nn
      _ = ∑ j ∈ Finset.Icc 1 K, c j T * ((1 - ε) * ∫ om, F_exit om ∂P) := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.Icc 1 K, c j T * G j T :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hGJ_lower j hj) (hcT_nn j hj)
      _ ≤ 1 - w K y := hsum_le_rhs
  have hint_bound : (1 / 2) * (∫ om, F_exit om ∂P) ≤ 1 - w K y := by
    have htend : Tendsto (fun n : ℕ ↦
        (1 - 1 / ((n : ℝ) + 2)) * (1 / 2) * (∫ om, F_exit om ∂P)) atTop
        (𝓝 ((1 - 0) * (1 / 2) * (∫ om, F_exit om ∂P))) := by
      refine ((tendsto_const_nhds.sub ?_).mul tendsto_const_nhds).mul tendsto_const_nhds
      have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact hlim.congr fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring_nf
    rw [sub_zero, one_mul] at htend
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ hmain_ε (1 / ((n : ℝ) + 2))
      (by positivity) ?_)
    exact div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith [hprob_le_int, hint_bound]

end StoppedDynkinBound

end PaperLib.ProbabilityTheory

end
end
