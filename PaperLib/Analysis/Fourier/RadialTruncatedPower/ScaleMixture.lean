/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.RadialTruncatedPower.EuclidHat
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Askey's Nonnegative Radial Scale-Mixture Representation

This module defines the nonnegative polynomial weight `askeyScaleWeight m` (`1 ≤ m`) and proves
Askey's radial scale-mixture representation
(`radialTruncatedPower_eq_scaleMixture_euclidHatIntegral`) expressing `(1 - r) ^ (m + 1)` on
`[0, 1]` as a nonnegative linear combination and continuous integral mixture of rescaled Euclid's
hat slice integrals `euclidHatIntegral m (r / u)`.

## Main declarations

* `FourierAnalysis.askeyScaleWeight`: the polynomial weight `W_m(u)` in Askey's representation,
  with `askeyScaleWeight_def`, `askeyScaleWeight_zero`, and `askeyScaleWeight_nonneg`.
* `FourierAnalysis.continuousOn_scaleMixture_integrand`: continuity on `[0, 1]` of
  `u ↦ askeyScaleWeight m u * euclidHatIntegral m (r / u)` for `0 ≤ r`.
* `FourierAnalysis.radialTruncatedPower_eq_scaleMixture_euclidHatIntegral`: Askey's radial
  scale-mixture identity for `(1 - r) ^ (m + 1)` (`r ∈ [0, 1]`, `1 ≤ m`).

## References

* R. Askey, *"Radial characteristic functions"*, Technical Summary Report MRC-1262, Mathematics
  Research Center, University of Wisconsin–Madison (1973).
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press (2005), Section 6.2.
* Hartmut Führ, Max Getter, *Energy Propagation in Scattering Convolution Networks Can Be
  Arbitrarily Slow*, arXiv:2406.05121 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace FourierAnalysis

/-! ### 1. Askey's Scale-Mixture Weight and Integral Representation -/

/-- Nonnegative polynomial weight in Askey's radial scale-mixture representation of
`(1 - r)^{m+1}` in terms of Euclid's hat slice integrals `euclidHatIntegral m (r / u)`. -/
def askeyScaleWeight (m : ℕ) (u : ℝ) : ℝ :=
  ((m + 1 : ℝ) / 2 ^ m) * u *
    ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      (((m - 1).choose (2 * k) * (2 * k).choose k : ℝ) / 4 ^ k) *
        ((2 * (m : ℝ) - 1) * (1 - u ^ 2) ^ k + 2 * (k : ℝ) * u ^ 2 * (1 - u ^ 2) ^ (k - 1))

/-- Definitional unfolding of `askeyScaleWeight`. -/
theorem askeyScaleWeight_def (m : ℕ) (u : ℝ) :
    askeyScaleWeight m u =
      ((m + 1 : ℝ) / 2 ^ m) * u *
        ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          (((m - 1).choose (2 * k) * (2 * k).choose k : ℝ) / 4 ^ k) *
            ((2 * (m : ℝ) - 1) * (1 - u ^ 2) ^ k +
              2 * (k : ℝ) * u ^ 2 * (1 - u ^ 2) ^ (k - 1)) := by rfl

/-- At `u = 0`, `askeyScaleWeight m 0 = 0`. -/
@[simp, grind =]
theorem askeyScaleWeight_zero (m : ℕ) : askeyScaleWeight m 0 = 0 := by
  simp [askeyScaleWeight_def]

/-- `askeyScaleWeight m u` is nonnegative for `1 ≤ m` and `u ∈ [0, 1]`. -/
theorem askeyScaleWeight_nonneg (m : ℕ) (hm : 1 ≤ m) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    0 ≤ askeyScaleWeight m u := by
  rw [askeyScaleWeight_def]
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hm' : 0 ≤ 2 * (m : ℝ) - 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hm]
  refine mul_nonneg (mul_nonneg (by positivity) hu₀) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg hm' (pow_nonneg h1u k))
    (mul_nonneg (by positivity) (pow_nonneg h1u (k - 1))))

private lemma continuous_askeyScaleWeight (m : ℕ) : Continuous (askeyScaleWeight m) := by
  simp only [funext (askeyScaleWeight_def m)]
  fun_prop

private lemma alternating_binomial_pow_eq_zero :
    ∀ (m d : ℕ), d < m →
      ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * (r : ℝ) ^ d = 0
  | 0, _, hd => absurd hd (Nat.not_lt_zero _)
  | m + 1, 0, _ => by
      have h := add_pow (-1 : ℝ) 1 (m + 1)
      rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero m)] at h
      exact (Finset.sum_congr rfl fun r _ ↦ by ring).trans h.symm
  | m + 1, d + 1, hd => by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d), mul_zero, add_zero]
      have hstep : ∀ s : ℕ, (-1 : ℝ) ^ (s + 1) * ((m + 1).choose (s + 1) : ℝ) *
          ((s + 1 : ℕ) : ℝ) ^ (d + 1) =
          -((m + 1 : ℝ) * ((-1 : ℝ) ^ s * (m.choose s : ℝ) * ((s : ℝ) + 1) ^ d)) := fun s ↦ by
        have hch : (s + 1 : ℝ) * ((m + 1).choose (s + 1) : ℝ) =
            (m + 1 : ℝ) * (m.choose s : ℝ) :=
          by exact_mod_cast ((Nat.add_one_mul_choose_eq m s).trans (mul_comm _ _)).symm
        rw [pow_succ (-1 : ℝ), pow_succ' ((s + 1 : ℕ) : ℝ), Nat.cast_add, Nat.cast_one]
        linear_combination -((-1 : ℝ) ^ s * ((s : ℝ) + 1) ^ d) * hch
      simp_rw [hstep, Finset.sum_neg_distrib, ← Finset.mul_sum, add_pow]
      have hswap : (∑ s ∈ Finset.range (m + 1), (-1 : ℝ) ^ s * (m.choose s : ℝ) *
          ∑ j ∈ Finset.range (d + 1), (s : ℝ) ^ j * 1 ^ (d - j) * (d.choose j : ℝ)) =
          ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) *
            ∑ s ∈ Finset.range (m + 1), (-1 : ℝ) ^ s * (m.choose s : ℝ) * (s : ℝ) ^ j := by
        simp_rw [one_pow, mul_one, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hswap, Finset.sum_eq_zero fun j hj ↦ ?_, mul_zero, neg_zero]
      rw [alternating_binomial_pow_eq_zero m j
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          (Nat.succ_lt_succ_iff.mp hd)), mul_zero]

private def halfFallingProd (r j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, ((r : ℝ) / 2 - (i : ℝ))

private def askeySqrtDeriv (m j : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ r * (m.choose r : ℝ) * halfFallingProd r j * x ^ ((r : ℝ) / 2 - (j : ℝ))

private lemma askeySqrtDeriv_zero (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    askeySqrtDeriv m 0 x = (1 - √x) ^ m := by
  unfold askeySqrtDeriv halfFallingProd
  have hpow := add_pow (-√x) 1 m
  rw [show (-√x + 1) = 1 - √x by ring] at hpow; rw [hpow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrpow : x ^ ((r : ℝ) / 2 - (0 : ℕ)) = (√x) ^ r := by
    rw [Nat.cast_zero, sub_zero, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1; ring
  simp only [Finset.range_zero, Finset.prod_empty, mul_one, one_pow, hrpow]
  rw [neg_eq_neg_one_mul, mul_pow]; ring

private lemma hasDerivAt_askeySqrtDeriv (m j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (askeySqrtDeriv m j) (askeySqrtDeriv m (j + 1) x) x := by
  unfold askeySqrtDeriv
  have hsum := HasDerivAt.sum (u := Finset.range (m + 1)) fun r _ ↦
    (Real.hasDerivAt_rpow_const (p := (r : ℝ) / 2 - (j : ℝ)) (Or.inl hx.ne')).const_mul
      ((-1 : ℝ) ^ r * (m.choose r : ℝ) * halfFallingProd r j)
  convert hsum using 1
  · ext y; simp
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    unfold halfFallingProd
    rw [Finset.prod_range_succ, show ((r : ℝ) / 2 - ((j + 1 : ℕ) : ℝ)) =
      (r : ℝ) / 2 - (j : ℝ) - 1 by push_cast; ring]; ring

private lemma askeySqrtDeriv_one_eq_zero {m j : ℕ} (hj : j < m) :
    askeySqrtDeriv m j 1 = 0 := by
  unfold askeySqrtDeriv
  let P : Polynomial ℝ :=
    ∏ i ∈ Finset.range j, (Polynomial.C (1 / 2 : ℝ) * Polynomial.X - Polynomial.C (i : ℝ))
  have hdeg : P.natDegree < m := by
    refine lt_of_le_of_lt (Polynomial.natDegree_prod_le (Finset.range j) _) ?_
    have hle : (∑ i ∈ Finset.range j,
        (Polynomial.C (1 / 2 : ℝ) * Polynomial.X - Polynomial.C (i : ℝ)).natDegree) ≤
        ∑ _i ∈ Finset.range j, 1 := Finset.sum_le_sum fun i _ ↦
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
    exact lt_of_le_of_lt hle hj
  have heval : ∀ r : ℕ, halfFallingProd r j = P.eval (r : ℝ) := fun r ↦ by
    unfold halfFallingProd; rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp; ring
  simp_rw [Real.one_rpow, mul_one, heval, P.eval_eq_sum_range' hdeg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hex : (∑ x ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ x * (m.choose x : ℝ) * (P.coeff d * (x : ℝ) ^ d)) =
      P.coeff d * ∑ x ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ x * (m.choose x : ℝ) * (x : ℝ) ^ d := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hex, alternating_binomial_pow_eq_zero m d (Finset.mem_range.mp hd), mul_zero]

private lemma taylor_askeySqrtDeriv {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    (1 - √t) ^ m = (1 / ((m - 1).factorial : ℝ)) *
      ∫ x in t..1, (x - t) ^ (m - 1) * ((-1 : ℝ) ^ m * askeySqrtDeriv m m x) := by
  let term : ℕ → ℝ → ℝ := fun j x ↦ ((t - x) ^ j / (j.factorial : ℝ)) * askeySqrtDeriv m j x
  have htel : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y ↦ ∑ j ∈ Finset.range n, term j y)
        (((t - x) ^ (n - 1) / ((n - 1).factorial : ℝ)) * askeySqrtDeriv m n x) x := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base =>
      intro x hx; simp only [Finset.range_one, Finset.sum_singleton, term, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.sub_self]
      exact hasDerivAt_askeySqrtDeriv m 0 hx
    | succ k _ ih =>
      intro x hx
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨r, rfl⟩
      have hpoly : HasDerivAt (fun y ↦ (t - y) ^ (r + 1) / ((r + 1).factorial : ℝ))
          (-((t - x) ^ r / (r.factorial : ℝ))) x := by
        have h1 : HasDerivAt (fun y ↦ t - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub t
        convert (h1.pow (r + 1)).div_const ((r + 1).factorial : ℝ) using 1
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have : ((r : ℝ) + 1) ≠ 0 := by positivity
        have : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        field_simp
      convert (ih x hx).add (hpoly.mul (hasDerivAt_askeySqrtDeriv m (r + 1) hx)) using 1
      · ext y; exact Finset.sum_range_succ (fun j ↦ term j y) (r + 1)
      · simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  have hcont : ContinuousOn
      (fun x ↦ ((t - x) ^ (m - 1) / ((m - 1).factorial : ℝ)) * askeySqrtDeriv m m x)
      (uIcc 1 t) := by
    rw [uIcc_of_ge ht₁]; refine ContinuousOn.mul (by fun_prop) ?_
    unfold askeySqrtDeriv
    refine continuousOn_finsetSum _ fun r _ ↦ ContinuousOn.mul continuousOn_const ?_
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (lt_of_lt_of_le ht₀ hx.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y ↦ ∑ j ∈ Finset.range m, term j y)
    (f' := fun x ↦ ((t - x) ^ (m - 1) / ((m - 1).factorial : ℝ)) * askeySqrtDeriv m m x)
    (fun x hx ↦ htel m hm x (lt_of_lt_of_le ht₀ (by rw [uIcc_of_ge ht₁] at hx; exact hx.1)))
    hcont.intervalIntegrable
  have h1_val : (∑ j ∈ Finset.range m, term j 1) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [term, askeySqrtDeriv_one_eq_zero (Finset.mem_range.mp hj)]
  have ht_val : (∑ j ∈ Finset.range m, term j t) = (1 - √t) ^ m := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ ↦ by simp [term], zero_add]
    simp [term, askeySqrtDeriv_zero (k + 1) ht₀.le]
  rw [h1_val, ht_val, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hsign : (t - x) ^ (m - 1) = (-1 : ℝ) ^ (m - 1) * (x - t) ^ (m - 1) := by
    rw [← mul_pow]; congr 1; ring
  have hm1 : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
    nth_rw 1 [← Nat.sub_add_cancel hm]; rw [pow_succ]; ring
  rw [hsign, hm1]; ring

private lemma odd_prod_mul_pow_mul_factorial :
    ∀ n : ℕ, (∏ j ∈ Finset.range n, (2 * j + 1)) * (2 ^ n * n.factorial) = (2 * n).factorial
  | 0 => by simp
  | n + 1 => by
      rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ,
        show 2 * (n + 1) = 2 * n + 2 by omega, Nat.factorial_succ, Nat.factorial_succ,
        ← odd_prod_mul_pow_mul_factorial n]; ring

private lemma odd_prod_eq_div (n : ℕ) :
    (∏ j ∈ Finset.range n, (2 * (j : ℝ) + 1)) =
      ((2 * n).factorial : ℝ) / (2 ^ n * (n.factorial : ℝ)) := by
  have h : ((∏ j ∈ Finset.range n, (2 * j + 1)) * (2 ^ n * n.factorial) : ℝ) =
      ((2 * n).factorial : ℝ) := by exact_mod_cast odd_prod_mul_pow_mul_factorial n
  push_cast at h
  exact (eq_div_iff (mul_ne_zero (by positivity)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))).mpr h

private lemma choose_poly_sum_eq (m₀ q : ℕ) (hq : q ≤ m₀ / 2) :
    (∑ k ∈ Finset.Ico q (m₀ / 2 + 1),
      m₀.choose (2 * k) * (2 * k).choose k * k.choose q * 2 ^ (m₀ - 2 * k)) =
      (2 * (m₀ - q)).choose m₀ * m₀.choose q := by
  have hqm : 2 * q ≤ m₀ := by omega
  have hpoly : ((Polynomial.X ^ 2 + 1 + 2 * Polynomial.X : Polynomial ℤ) ^ (m₀ - q)).coeff m₀ =
      ((Polynomial.X + 1 : Polynomial ℤ) ^ (2 * (m₀ - q))).coeff m₀ := by
    rw [show (Polynomial.X ^ 2 + 1 + 2 * Polynomial.X : Polynomial ℤ) =
      (Polynomial.X + 1) ^ 2 by ring, ← pow_mul]
  rw [Polynomial.coeff_X_add_one_pow] at hpoly
  have hexp : ((Polynomial.X ^ 2 + 1 + 2 * Polynomial.X : Polynomial ℤ) ^ (m₀ - q)).coeff m₀ =
      ∑ k ∈ Finset.Ico q (m₀ / 2 + 1),
        (((m₀ - q).choose (2 * k - q) * (2 * k - q).choose k * 2 ^ (m₀ - 2 * k) : ℕ) : ℤ) := by
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (m₀ - q + 1),
        ((Polynomial.X ^ 2 + 1 : Polynomial ℤ) ^ j * (2 * Polynomial.X) ^ (m₀ - q - j) *
          ((m₀ - q).choose j : Polynomial ℤ)).coeff m₀ =
        ∑ i ∈ Finset.range (j + 1),
          if m₀ = 2 * i + (m₀ - q - j) then
            (((m₀ - q).choose j * j.choose i * 2 ^ (m₀ - q - j) : ℕ) : ℤ)
          else 0 := fun j _ ↦ by
      rw [add_pow, Finset.sum_mul, Finset.sum_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp : (Polynomial.X ^ 2 : Polynomial ℤ) ^ i * 1 ^ (j - i) *
          (j.choose i : Polynomial ℤ) * (2 * Polynomial.X) ^ (m₀ - q - j) *
          ((m₀ - q).choose j : Polynomial ℤ) =
          Polynomial.C (((m₀ - q).choose j * j.choose i * 2 ^ (m₀ - q - j) : ℕ) : ℤ) *
            Polynomial.X ^ (2 * i + (m₀ - q - j)) := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow, map_ofNat,
          Polynomial.C_eq_natCast]
        ring
      rw [hp, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hterm]
    have hsub : (Finset.Ico q (m₀ / 2 + 1)).image (fun k ↦ 2 * k - q) ⊆
        Finset.range (m₀ - q + 1) := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a ha b hb hab ↦ by
        have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Ico.mp hk
      rw [Finset.sum_eq_single k]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
          show m₀ - q - (2 * k - q) = m₀ - 2 * k by omega]
      · intro i hi hne
        have := Finset.mem_range.mp hi
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro j hj hnot
      have hj' := Finset.mem_range.mp hj
      refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hnot ?_)
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hexp, ← Nat.cast_sum] at hpoly
  rw [← Int.ofNat_inj.mp hpoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Ico.mp hk
  have h1 := Nat.choose_mul (n := m₀) (k := 2 * k) (s := q) (by omega)
  have h2 := Nat.choose_mul (n := 2 * k) (k := k) (s := q) hk'.1
  rw [show k - q = 2 * k - q - k by omega, Nat.choose_symm (by omega : k ≤ 2 * k - q)] at h2
  calc m₀.choose (2 * k) * (2 * k).choose k * k.choose q * 2 ^ (m₀ - 2 * k)
      = m₀.choose (2 * k) * ((2 * k).choose k * k.choose q) * 2 ^ (m₀ - 2 * k) := by ring
    _ = (m₀.choose (2 * k) * (2 * k).choose q) * (2 * k - q).choose k * 2 ^ (m₀ - 2 * k) := by
        rw [h2]; ring
    _ = (m₀ - q).choose (2 * k - q) * (2 * k - q).choose k * 2 ^ (m₀ - 2 * k) * m₀.choose q := by
        rw [h1]; ring

private def askeyPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
    (((m - 1).choose (2 * k) * (2 * k).choose k : ℝ) / 4 ^ k) * (1 - x) ^ k

private lemma halfFallingProd_even_eq_zero {m s : ℕ} (_hm : 1 ≤ m) (hs : 2 * s ≤ m) :
    halfFallingProd (2 * s) m = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : s < m)) (by push_cast; ring)

private lemma halfFallingProd_odd_coeff (m₀ q : ℕ) (hq : q ≤ m₀ / 2) :
    (-1 : ℝ) ^ (m₀ + 1) * (-1 : ℝ) ^ (2 * q + 1) * ((m₀ + 1).choose (2 * q + 1) : ℝ) *
      halfFallingProd (2 * q + 1) (m₀ + 1) =
      (((m₀ + 1).factorial : ℝ) / 2 ^ (m₀ + 1)) * (-1 : ℝ) ^ q *
        ((((2 * (m₀ - q)).choose m₀ * m₀.choose q : ℕ) : ℝ) / 2 ^ m₀) := by
  have hqm : 2 * q ≤ m₀ := by omega
  have hprod : halfFallingProd (2 * q + 1) (m₀ + 1) =
      (1 / 2 ^ (m₀ + 1) : ℝ) * (-1 : ℝ) ^ (m₀ - q) *
        (∏ j ∈ Finset.range (q + 1), (2 * (j : ℝ) + 1)) *
        (∏ j ∈ Finset.range (m₀ - q), (2 * (j : ℝ) + 1)) := by
    unfold halfFallingProd
    rw [show m₀ + 1 = (q + 1) + (m₀ - q) by omega, Finset.prod_range_add]
    have h1 : (∏ i ∈ Finset.range (q + 1), (((2 * q + 1 : ℕ) : ℝ) / 2 - (i : ℝ))) =
        (1 / 2 ^ (q + 1) : ℝ) * ∏ j ∈ Finset.range (q + 1), (2 * (j : ℝ) + 1) := by
      have href :=
        (Finset.prod_range_reflect (fun j ↦ (1 / 2 : ℝ) * (2 * (j : ℝ) + 1)) (q + 1)).symm
      have heq : (∏ i ∈ Finset.range (q + 1), (((2 * q + 1 : ℕ) : ℝ) / 2 - (i : ℝ))) =
          ∏ i ∈ Finset.range (q + 1), (1 / 2 : ℝ) * (2 * ((q + 1 - 1 - i : ℕ) : ℝ) + 1) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [Nat.add_sub_cancel, Nat.cast_sub hiq, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one]; ring
      rw [heq, ← href, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, one_div,
        one_div, inv_pow]
    have h2 : (∏ j ∈ Finset.range (m₀ - q), (((2 * q + 1 : ℕ) : ℝ) / 2 - ((q + 1 + j : ℕ) : ℝ))) =
        (1 / 2 ^ (m₀ - q) : ℝ) * (-1 : ℝ) ^ (m₀ - q) *
          ∏ j ∈ Finset.range (m₀ - q), (2 * (j : ℝ) + 1) := by
      simp_rw [show ∀ j : ℕ, (((2 * q + 1 : ℕ) : ℝ) / 2 - ((q + 1 + j : ℕ) : ℝ)) =
        (-(1 / 2 : ℝ)) * (2 * (j : ℝ) + 1) from fun _ ↦ by push_cast; ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, neg_eq_neg_one_mul,
        mul_pow, one_div, inv_pow]; ring
    rw [h1, h2, pow_add]; ring
  have hsign : (-1 : ℝ) ^ (m₀ + 1) * (-1 : ℝ) ^ (2 * q + 1) * (-1 : ℝ) ^ (m₀ - q) =
      (-1 : ℝ) ^ q := by
    rw [← pow_add, ← pow_add, show m₀ + 1 + (2 * q + 1) + (m₀ - q) = q + 2 * (m₀ + 1) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hodd1 : (∏ j ∈ Finset.range (q + 1), (2 * (j : ℝ) + 1)) =
      ((2 * q + 1).factorial : ℝ) / (2 ^ q * (q.factorial : ℝ)) := by
    have hfac : ((q + 1).factorial : ℝ) = ((q : ℝ) + 1) * (q.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [odd_prod_eq_div (q + 1), show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
      Nat.factorial_succ, pow_succ, hfac]
    have : ((q : ℝ) + 1) ≠ 0 := by positivity
    have : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    push_cast; field_simp; ring
  have hnat : (m₀ + 1).choose (2 * q + 1) * (2 * q + 1).factorial * (2 * (m₀ - q)).factorial =
      (m₀ + 1).factorial *
        ((2 * (m₀ - q)).choose m₀ * m₀.choose q * q.factorial * (m₀ - q).factorial) := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m₀ - 2 * q)) (Int.ofNat_inj.mp ?_)
    have f1 : (((m₀ + 1).choose (2 * q + 1) * (2 * q + 1).factorial *
        (m₀ - 2 * q).factorial : ℕ) : ℤ) = ((m₀ + 1).factorial : ℤ) := by
      exact_mod_cast (show m₀ + 1 - (2 * q + 1) = m₀ - 2 * q by omega) ▸
        Nat.choose_mul_factorial_mul_factorial (by omega : 2 * q + 1 ≤ m₀ + 1)
    have f2 : (((2 * (m₀ - q)).choose m₀ * m₀.factorial * (m₀ - 2 * q).factorial : ℕ) : ℤ) =
        ((2 * (m₀ - q)).factorial : ℤ) := by
      exact_mod_cast (show 2 * (m₀ - q) - m₀ = m₀ - 2 * q by omega) ▸
        Nat.choose_mul_factorial_mul_factorial (by omega : m₀ ≤ 2 * (m₀ - q))
    have f3 : ((m₀.choose q * q.factorial * (m₀ - q).factorial : ℕ) : ℤ) =
        (m₀.factorial : ℤ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : q ≤ m₀)
    push_cast at f1 f2 f3 ⊢
    linear_combination ((2 * (m₀ - q)).factorial : ℤ) * f1 - ((m₀ + 1).factorial : ℤ) * f2 -
      (((m₀ + 1).factorial : ℤ) * ((2 * (m₀ - q)).choose m₀ : ℤ) *
        ((m₀ - 2 * q).factorial : ℤ)) * f3
  have hnat_real : ((m₀ + 1).choose (2 * q + 1) : ℝ) * ((2 * q + 1).factorial : ℝ) *
      ((2 * (m₀ - q)).factorial : ℝ) =
      ((m₀ + 1).factorial : ℝ) * (((2 * (m₀ - q)).choose m₀ * m₀.choose q : ℕ) : ℝ) *
        (q.factorial : ℝ) * ((m₀ - q).factorial : ℝ) := by
    have hc : (((m₀ + 1).choose (2 * q + 1) * (2 * q + 1).factorial *
        (2 * (m₀ - q)).factorial : ℕ) : ℝ) =
        (((m₀ + 1).factorial * ((2 * (m₀ - q)).choose m₀ * m₀.choose q * q.factorial *
          (m₀ - q).factorial) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hc ⊢; linarith
  have h2pow : (2 : ℝ) ^ q * (2 : ℝ) ^ (m₀ - q) = (2 : ℝ) ^ m₀ := by
    rw [← pow_add, show q + (m₀ - q) = m₀ by omega]
  have : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have : ((m₀ - q).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hprod, hodd1, odd_prod_eq_div (m₀ - q)]
  calc (-1 : ℝ) ^ (m₀ + 1) * (-1 : ℝ) ^ (2 * q + 1) * ((m₀ + 1).choose (2 * q + 1) : ℝ) *
        ((1 / 2 ^ (m₀ + 1) : ℝ) * (-1 : ℝ) ^ (m₀ - q) *
          (((2 * q + 1).factorial : ℝ) / (2 ^ q * (q.factorial : ℝ))) *
          (((2 * (m₀ - q)).factorial : ℝ) / (2 ^ (m₀ - q) * ((m₀ - q).factorial : ℝ))))
      = ((-1 : ℝ) ^ (m₀ + 1) * (-1 : ℝ) ^ (2 * q + 1) * (-1 : ℝ) ^ (m₀ - q)) *
          ((((m₀ + 1).choose (2 * q + 1) : ℝ) * ((2 * q + 1).factorial : ℝ) *
            ((2 * (m₀ - q)).factorial : ℝ)) /
            (2 ^ (m₀ + 1) * (2 ^ q * 2 ^ (m₀ - q)) * (q.factorial : ℝ) *
              ((m₀ - q).factorial : ℝ))) := by field_simp
    _ = (((m₀ + 1).factorial : ℝ) / 2 ^ (m₀ + 1)) * (-1 : ℝ) ^ q *
          ((((2 * (m₀ - q)).choose m₀ * m₀.choose q : ℕ) : ℝ) / 2 ^ m₀) := by
        rw [hsign, hnat_real, h2pow]; field_simp

private lemma neg_one_pow_mul_askeySqrtDeriv_eq {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ m * askeySqrtDeriv m m x =
      ((m.factorial : ℝ) / 2 ^ m) * x ^ (-(m : ℝ) + 1 / 2) * askeyPoly m x := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 m₀] at hm ⊢
  unfold askeySqrtDeriv; rw [Finset.mul_sum]
  let f : ℕ → ℝ := fun r ↦
    (-1 : ℝ) ^ (m₀ + 1) * ((-1 : ℝ) ^ r * ((m₀ + 1).choose r : ℝ) *
      halfFallingProd r (m₀ + 1) * x ^ ((r : ℝ) / 2 - ((m₀ + 1 : ℕ) : ℝ)))
  have hodd_sum : ∑ r ∈ Finset.range (m₀ + 2), f r =
      ∑ q ∈ Finset.range (m₀ / 2 + 1), f (2 * q + 1) := by
    have hsub : (Finset.range (m₀ / 2 + 1)).image (fun q ↦ 2 * q + 1) ⊆
        Finset.range (m₀ + 2) := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ by omega]
    · intro r hr hnot
      have hrm : r ≤ m₀ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have heven : r = 2 * (r / 2) := by
        by_cases hmod : r % 2 = 0
        · omega
        · exact absurd
            (Finset.mem_image.mpr ⟨r / 2, Finset.mem_range.mpr (by omega), by omega⟩) hnot
      dsimp only [f]; rw [heven, halfFallingProd_even_eq_zero hm (by omega)]; ring
  change ∑ r ∈ Finset.range (m₀ + 2), f r = _; rw [hodd_sum]
  have hpoly_exp : askeyPoly (m₀ + 1) x =
      ∑ q ∈ Finset.range (m₀ / 2 + 1), (-1 : ℝ) ^ q * x ^ q *
        ∑ k ∈ Finset.Ico q (m₀ / 2 + 1),
          ((m₀.choose (2 * k) * (2 * k).choose k * k.choose q : ℝ) / 4 ^ k) := by
    unfold askeyPoly; simp only [Nat.add_sub_cancel]
    let M : ℕ := m₀ / 2 + 1
    have h1x : ∀ k : ℕ, (1 - x) ^ k =
        ∑ q ∈ Finset.range (k + 1), (-1 : ℝ) ^ q * x ^ q * (k.choose q : ℝ) := fun k ↦ by
      rw [sub_eq_add_neg, add_comm, add_pow]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    simp_rw [h1x]
    have hext : (∑ k ∈ Finset.range M, ((m₀.choose (2 * k) * (2 * k).choose k : ℝ) / 4 ^ k) *
          ∑ q ∈ Finset.range (k + 1), (-1 : ℝ) ^ q * x ^ q * (k.choose q : ℝ)) =
        ∑ k ∈ Finset.range M, ∑ q ∈ Finset.range M,
          if q ≤ k then
            (-1 : ℝ) ^ q * x ^ q *
              ((m₀.choose (2 * k) * (2 * k).choose k * k.choose q : ℝ) / 4 ^ k)
          else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hk))]
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) h]
        ring
      · intro q _ hnot
        exact ite_eq_right_iff.mpr fun h ↦
          absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hnot
    rw [hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hunion : Finset.range M = Finset.range q ∪ Finset.Ico q M := by
      have := Finset.mem_range.mp hq
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    have hzero : (∑ k ∈ Finset.range q,
        if q ≤ k then
          (-1 : ℝ) ^ q * x ^ q * ((m₀.choose (2 * k) * (2 * k).choose k * k.choose q : ℝ) / 4 ^ k)
        else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hzero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hk).1 h
  rw [hpoly_exp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqm : q ≤ m₀ / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  dsimp only [f]
  have hrpow : x ^ (((2 * q + 1 : ℕ) : ℝ) / 2 - ((m₀ + 1 : ℕ) : ℝ)) =
      x ^ (-((m₀ + 1 : ℕ) : ℝ) + 1 / 2) * x ^ q := by
    rw [← Real.rpow_natCast x q, ← Real.rpow_add hx]; congr 1; push_cast; ring
  have hcoeff : (-1 : ℝ) ^ (m₀ + 1) *
      ((-1 : ℝ) ^ (2 * q + 1) * ((m₀ + 1).choose (2 * q + 1) : ℝ) *
        halfFallingProd (2 * q + 1) (m₀ + 1) * (x ^ (-((m₀ + 1 : ℕ) : ℝ) + 1 / 2) * x ^ q)) =
      ((-1 : ℝ) ^ (m₀ + 1) * (-1 : ℝ) ^ (2 * q + 1) * ((m₀ + 1).choose (2 * q + 1) : ℝ) *
        halfFallingProd (2 * q + 1) (m₀ + 1)) * x ^ (-((m₀ + 1 : ℕ) : ℝ) + 1 / 2) * x ^ q := by
    ring
  rw [hrpow, hcoeff, halfFallingProd_odd_coeff m₀ q hqm, ← choose_poly_sum_eq m₀ q hqm]
  have hsum_div : ((((∑ k ∈ Finset.Ico q (m₀ / 2 + 1),
        m₀.choose (2 * k) * (2 * k).choose k * k.choose q * 2 ^ (m₀ - 2 * k) : ℕ) : ℝ)) /
        2 ^ m₀) =
      ∑ k ∈ Finset.Ico q (m₀ / 2 + 1),
        ((m₀.choose (2 * k) * (2 * k).choose k * k.choose q : ℝ) / 4 ^ k) := by
    push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h2k : 2 * k ≤ m₀ := by have := (Finset.mem_Ico.mp hk).2; omega
    have hpow4 : (2 : ℝ) ^ m₀ = 4 ^ k * 2 ^ (m₀ - 2 * k) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add,
        show 2 * k + (m₀ - 2 * k) = m₀ by omega]
    rw [hpow4]; field_simp
  rw [hsum_div]; ring

private lemma hasDerivAt_askeyPoly_rpow (m : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y ↦ y ^ (-(2 * (m : ℝ) - 1)) * askeyPoly m (y ^ 2))
      (-(2 ^ m / (m + 1 : ℝ)) * u ^ (-(2 * (m : ℝ) + 1)) * askeyScaleWeight m u) u := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (-(2 * (m : ℝ) - 1)))
      ((-(2 * (m : ℝ) - 1)) * u ^ (-(2 * (m : ℝ) - 1) - 1)) u := by
    simpa using Real.hasDerivAt_rpow_const (p := -(2 * (m : ℝ) - 1)) (Or.inl hu.ne')
  have hterms : ∀ k ∈ Finset.range ((m - 1) / 2 + 1),
      HasDerivAt
        (fun y : ℝ ↦ (((m - 1).choose (2 * k) * (2 * k).choose k : ℝ) / 4 ^ k) * (1 - y ^ 2) ^ k)
        ((((m - 1).choose (2 * k) * (2 * k).choose k : ℝ) / 4 ^ k) *
          (-(2 * (k : ℝ) * u * (1 - u ^ 2) ^ (k - 1)))) u := fun k _ ↦ by
    rcases k with _ | k
    · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, neg_zero, mul_zero]
      exact hasDerivAt_const u (((m - 1).choose 0 * (0 : ℕ).choose 0 : ℝ) / 4 ^ 0)
    · have hbase : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * u)) u := by
        simpa [two_mul] using (hasDerivAt_pow 2 u).const_sub (1 : ℝ)
      convert (hbase.pow (k + 1)).const_mul
        (((m - 1).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1)) using 1
      simp only [Nat.add_sub_cancel]; ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ askeyPoly m (y ^ 2))
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        (((m - 1).choose (2 * k) * (2 * k).choose k : ℝ) / 4 ^ k) *
          (-(2 * (k : ℝ) * u * (1 - u ^ 2) ^ (k - 1)))) u := by
    unfold askeyPoly
    exact (HasDerivAt.sum hterms).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  convert hd1.mul hd2 using 1
  rw [askeyScaleWeight_def]
  unfold askeyPoly
  have hu1 : u ^ (-(2 * (m : ℝ) + 1)) * u = u ^ (-(2 * (m : ℝ) - 1) - 1) := by
    nth_rw 2 [← Real.rpow_one u]; rw [← Real.rpow_add hu]; congr 1; ring
  have hu2 : u ^ (-(2 * (m : ℝ) - 1) - 1) * u ^ 2 = u ^ (-(2 * (m : ℝ) - 1)) * u := by
    calc u ^ (-(2 * (m : ℝ) - 1) - 1) * u ^ 2
        = u ^ (-(2 * (m : ℝ) - 1) - 1) * u ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = u ^ (-(2 * (m : ℝ) - 1) + 1) := by rw [← Real.rpow_add hu]; congr 1; ring
      _ = u ^ (-(2 * (m : ℝ) - 1)) * u ^ (1 : ℝ) := by rw [Real.rpow_add hu]
      _ = u ^ (-(2 * (m : ℝ) - 1)) * u := by rw [Real.rpow_one]
  have hcancel : -(2 ^ m / (m + 1 : ℝ)) * u ^ (-(2 * (m : ℝ) + 1)) *
      (((m + 1 : ℝ) / 2 ^ m) * u) = -(u ^ (-(2 * (m : ℝ) - 1) - 1)) := by
    have hc : -(2 ^ m / (m + 1 : ℝ)) * ((m + 1 : ℝ) / 2 ^ m) = -1 := by field_simp
    calc -(2 ^ m / (m + 1 : ℝ)) * u ^ (-(2 * (m : ℝ) + 1)) * (((m + 1 : ℝ) / 2 ^ m) * u)
        = (-(2 ^ m / (m + 1 : ℝ)) * ((m + 1 : ℝ) / 2 ^ m)) *
            (u ^ (-(2 * (m : ℝ) + 1)) * u) := by ring
      _ = -(u ^ (-(2 * (m : ℝ) - 1) - 1)) := by rw [hc, hu1]; ring
  rw [← mul_assoc, hcancel, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination -((((m - 1).choose (2 * k) * (2 * k).choose k : ℝ) / 4 ^ k) *
    (2 * (k : ℝ) * (1 - u ^ 2) ^ (k - 1))) * hu2

private lemma inner_scaleMixture_identity {m : ℕ} (hm : 1 ≤ m) {τ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ((m + 1 : ℝ) / 2 ^ m) * (1 - τ ^ 2) ^ m +
      ∫ u in τ..1, askeyScaleWeight m u * u ^ (-(2 * (m : ℝ) + 1)) * (u ^ 2 - τ ^ 2) ^ m =
      (m + 1 : ℝ) * (1 - τ) ^ m := by
  have htaylor := taylor_askeySqrtDeriv hm (sq_pos_of_pos hτ₀) (by nlinarith : τ ^ 2 ≤ 1)
  rw [Real.sqrt_sq hτ₀.le] at htaylor
  let f : ℝ → ℝ := fun x ↦
    (x - τ ^ 2) ^ (m - 1) *
      (((m.factorial : ℝ) / 2 ^ m) * x ^ (-(m : ℝ) + 1 / 2) * askeyPoly m x)
  have hcongr : (∫ x in (τ ^ 2)..1,
      (x - τ ^ 2) ^ (m - 1) * ((-1 : ℝ) ^ m * askeySqrtDeriv m m x)) = ∫ x in (τ ^ 2)..1, f x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le (by nlinarith : τ ^ 2 ≤ 1)] at hx
      rw [neg_one_pow_mul_askeySqrtDeriv_eq hm (lt_of_lt_of_le (sq_pos_of_pos hτ₀) hx.1)]
  rw [hcongr] at htaylor
  have hsub_sq : ∫ u in τ..1, (2 * u) * f (u ^ 2) = ∫ x in (τ ^ 2)..1, f x := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := τ) (b := 1) (f := fun u : ℝ ↦ u ^ 2) (f' := fun u : ℝ ↦ 2 * u) (g := f)
      (by fun_prop) (fun u _ ↦ by simpa [two_mul] using hasDerivAt_pow 2 u)
      fun u hu ↦ by rw [min_eq_left hτ₁] at hu; linarith [hu.1, hτ₀]
    rw [one_pow] at hcomp
    exact (intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _).trans hcomp
  rw [← hsub_sq] at htaylor
  let P : ℝ → ℝ := fun u ↦ u ^ (-(2 * (m : ℝ) - 1)) * askeyPoly m (u ^ 2)
  let P' : ℝ → ℝ := fun u ↦
    -(2 ^ m / (m + 1 : ℝ)) * u ^ (-(2 * (m : ℝ) + 1)) * askeyScaleWeight m u
  let K : ℝ → ℝ := fun u ↦ P u * (u ^ 2 - τ ^ 2) ^ m
  let K' : ℝ → ℝ := fun u ↦
    P' u * (u ^ 2 - τ ^ 2) ^ m + P u * ((m : ℝ) * (u ^ 2 - τ ^ 2) ^ (m - 1) * (2 * u))
  have hK_deriv : ∀ u ∈ uIcc τ 1, HasDerivAt K (K' u) u := fun u hu ↦ by
    rw [uIcc_of_le hτ₁] at hu
    have hd_sub : HasDerivAt (fun y : ℝ ↦ y ^ 2 - τ ^ 2) (2 * u) u := by
      simpa [two_mul] using (hasDerivAt_pow 2 u).sub_const (τ ^ 2)
    exact (hasDerivAt_askeyPoly_rpow m (lt_of_lt_of_le hτ₀ hu.1)).mul (hd_sub.pow m)
  have hint1 : ContinuousOn (fun u ↦ P' u * (u ^ 2 - τ ^ 2) ^ m) (Icc τ 1) := by
    refine (ContinuousOn.mul (continuousOn_const.mul ?_)
      (continuous_askeyScaleWeight m).continuousOn).mul (by fun_prop)
    exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (lt_of_lt_of_le hτ₀ hu.1).ne'
  have hint2 : ContinuousOn
      (fun u ↦ P u * ((m : ℝ) * (u ^ 2 - τ ^ 2) ^ (m - 1) * (2 * u))) (Icc τ 1) := by
    refine (ContinuousOn.mul ?_ (by unfold askeyPoly; fun_prop)).mul (by fun_prop)
    exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (lt_of_lt_of_le hτ₀ hu.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hK_deriv
    ((hint1.add hint2).intervalIntegrable_of_Icc hτ₁)
  have hK1 : K 1 = (1 - τ ^ 2) ^ m := by
    have hp1 : askeyPoly m 1 = 1 := by
      unfold askeyPoly; rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; rw [sub_self, zero_pow hk0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
    simp [K, P, hp1]
  rw [hK1, show K τ = 0 by simp [K, zero_pow (by omega : m ≠ 0)], sub_zero,
    intervalIntegral.integral_add (hint1.intervalIntegrable_of_Icc hτ₁)
      (hint2.intervalIntegrable_of_Icc hτ₁)] at hftc
  have hmatch2 : (∫ u in τ..1, P u * ((m : ℝ) * (u ^ 2 - τ ^ 2) ^ (m - 1) * (2 * u))) =
      (2 ^ m / ((m - 1).factorial : ℝ)) * ∫ u in τ..1, (2 * u) * f (u ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hτ₁] at hu; have hu_pos : 0 < u := lt_of_lt_of_le hτ₀ hu.1
    dsimp only [P, f]
    have hrp : (u ^ 2) ^ (-(m : ℝ) + 1 / 2) = u ^ (-(2 * (m : ℝ) - 1)) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; congr 1; push_cast; ring
    have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub hm]; push_cast; ring
    have : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hrp, hfac]; field_simp
  have hmatch1 : (∫ u in τ..1, P' u * (u ^ 2 - τ ^ 2) ^ m) =
      -(2 ^ m / (m + 1 : ℝ)) *
        ∫ u in τ..1, askeyScaleWeight m u * u ^ (-(2 * (m : ℝ) + 1)) * (u ^ 2 - τ ^ 2) ^ m := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [P']; ring
  have hmf_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have htaylor' : (∫ u in τ..1, (2 * u) * f (u ^ 2)) =
      ((m - 1).factorial : ℝ) * (1 - τ) ^ m := by symm; rw [htaylor]; field_simp
  rw [hmatch1, hmatch2, htaylor'] at hftc
  have hftc_mul := congrArg (((m + 1 : ℝ) / 2 ^ m) * ·) hftc
  have hsimp : ((m + 1 : ℝ) / 2 ^ m) *
      (-(2 ^ m / (m + 1 : ℝ)) *
        (∫ u in τ..1, askeyScaleWeight m u * u ^ (-(2 * (m : ℝ) + 1)) * (u ^ 2 - τ ^ 2) ^ m) +
        2 ^ m / ((m - 1).factorial : ℝ) * (((m - 1).factorial : ℝ) * (1 - τ) ^ m)) =
      -(∫ u in τ..1, askeyScaleWeight m u * u ^ (-(2 * (m : ℝ) + 1)) * (u ^ 2 - τ ^ 2) ^ m) +
        (m + 1 : ℝ) * (1 - τ) ^ m := by field_simp
  rw [hsimp] at hftc_mul; linarith

/-- Continuity on `[0, 1]` of the scale-mixture integrand
`u ↦ askeyScaleWeight m u * euclidHatIntegral m (r / u)` for every `0 ≤ r`. -/
theorem continuousOn_scaleMixture_integrand (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (fun u : ℝ ↦ askeyScaleWeight m u * euclidHatIntegral m (r / u)) (Icc 0 1) := by
  have hW_cont : Continuous (askeyScaleWeight m) := continuous_askeyScaleWeight m
  rcases hr.eq_or_lt with rfl | hr_pos
  · have heq : (fun u : ℝ ↦ askeyScaleWeight m u * euclidHatIntegral m (0 / u)) =
        fun u ↦ askeyScaleWeight m u * euclidHatIntegral m 0 := by ext u; simp
    rw [heq]; exact (hW_cont.mul continuous_const).continuousOn
  · let c : ℝ := min 1 r
    have hc_pos : 0 < c := lt_min zero_lt_one hr_pos
    rw [(Icc_union_Icc_eq_Icc hc_pos.le (min_le_left 1 r)).symm]
    have hzero : EqOn (fun u : ℝ ↦ askeyScaleWeight m u * euclidHatIntegral m (r / u))
        (fun _ ↦ (0 : ℝ)) (Icc 0 c) := fun u hu ↦ by
      dsimp only; rcases hu.1.eq_or_lt with rfl | hu_pos
      · simp
      · have hur : u ≤ r := hu.2.trans (min_le_right 1 r)
        rcases hur.eq_or_lt with rfl | hu_lt
        · simp [div_self hu_pos.ne']
        · rw [euclidHatIntegral_of_gt ((one_lt_div hu_pos).mpr hu_lt), mul_zero]
    have hright : ContinuousOn
        (fun u : ℝ ↦ askeyScaleWeight m u * euclidHatIntegral m (r / u)) (Icc c 1) :=
      hW_cont.continuousOn.mul ((continuous_euclidHatIntegral m).comp_continuousOn
        (continuousOn_const.div continuousOn_id fun u hu ↦ (lt_of_lt_of_le hc_pos hu.1).ne'))
    exact ContinuousOn.union_of_isClosed
      ((show ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 c) from continuousOn_const).congr hzero)
      hright isClosed_Icc isClosed_Icc

private lemma scaleMixture_of_pos_lt (m : ℕ) (hm : 1 ≤ m) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (1 - ρ) ^ (m + 1) = ((m + 1 : ℝ) / 2 ^ m) * euclidHatIntegral m ρ +
      ∫ u in (0 : ℝ)..1, askeyScaleWeight m u * euclidHatIntegral m (ρ / u) := by
  have hlhs : ∫ τ in ρ..1, (m + 1 : ℝ) * (1 - τ) ^ m = (1 - ρ) ^ (m + 1) := by
    have hd : ∀ τ ∈ uIcc ρ 1,
        HasDerivAt (fun y : ℝ ↦ -((1 - y) ^ (m + 1))) ((m + 1 : ℝ) * (1 - τ) ^ m) τ :=
      fun τ _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) τ := by
        simpa using (hasDerivAt_id τ).const_sub (1 : ℝ)
      convert (h1.pow (m + 1)).neg using 1; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun τ : ℝ ↦ (m + 1 : ℝ) * (1 - τ) ^ m).intervalIntegrable ρ 1)]
    simp [zero_pow (Nat.succ_ne_zero m)]
  let K : ℝ → ℝ → ℝ := fun τ u ↦
    if τ ≤ u then askeyScaleWeight m u * u ^ (-(2 * (m : ℝ) + 1)) * (u ^ 2 - τ ^ 2) ^ m else 0
  have hK_cont : ContinuousOn K.uncurry (Icc ρ 1 ×ˢ Icc ρ 1) := by
    have hbase : ContinuousOn
        (fun p : ℝ × ℝ ↦
          askeyScaleWeight m p.2 * p.2 ^ (-(2 * (m : ℝ) + 1)) * (p.2 ^ 2 - p.1 ^ 2) ^ m)
        (Icc ρ 1 ×ˢ Icc ρ 1) :=
      (ContinuousOn.mul ((continuous_askeyScaleWeight m).comp continuous_snd).continuousOn
        (ContinuousOn.rpow_const continuousOn_snd
          fun (p : ℝ × ℝ) (hp : p ∈ Icc ρ 1 ×ˢ Icc ρ 1) ↦
            Or.inl (lt_of_lt_of_le hρ₀ hp.2.1).ne')).mul (by fun_prop)
    have hpairs : (Icc ρ 1 ×ˢ Icc ρ 1) =
        ((Icc ρ 1 ×ˢ Icc ρ 1) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) ∪
          ((Icc ρ 1 ×ˢ Icc ρ 1) ∩ {p : ℝ × ℝ | p.2 ≤ p.1}) := by
      ext p; simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
      exact ⟨fun hp ↦ (le_total p.1 p.2).elim (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inr ⟨hp, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    rw [hpairs]
    refine ContinuousOn.union_of_isClosed
      ((hbase.mono inter_subset_left).congr fun p hp ↦ ?_)
      ((show ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _ from continuousOn_const).congr
        fun p hp ↦ ?_)
      ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd))
      ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_snd continuous_fst))
    · dsimp only [Function.uncurry, K]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_ofPred.mp hp.2) h
    · dsimp only [Function.uncurry, K]; split_ifs with hle
      · rw [le_antisymm hle (mem_ofPred.mp hp.2), sub_self, zero_pow (by omega : m ≠ 0), mul_zero]
      · rfl
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (F := K) (a := ρ) (b := 1)
    (c := ρ) (d := 1) <| by
    refine (hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [uIoc_of_le hρ₁.le]; exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hK_tau : ∀ τ ∈ uIcc ρ 1,
      ∫ u in ρ..1, K τ u =
        ∫ u in τ..1, askeyScaleWeight m u * u ^ (-(2 * (m : ℝ) + 1)) * (u ^ 2 - τ ^ 2) ^ m := by
    intro τ hτ; rw [uIcc_of_le hρ₁.le] at hτ
    have hcu : ContinuousOn (K τ) (Icc ρ 1) :=
      hK_cont.comp (Continuous.continuousOn (by fun_prop : Continuous fun u : ℝ ↦ (τ, u)))
        fun u hu ↦ ⟨hτ, hu⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcu.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1)
      ((hcu.mono (Icc_subset_Icc_left hτ.1)).intervalIntegrable_of_Icc hτ.2)]
    have hz : ∫ u in ρ..τ, K τ u = 0 :=
      (intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hτ.1] at hu; dsimp only [K]; split_ifs with htu
        · rw [le_antisymm htu hu.2, sub_self, zero_pow (by omega : m ≠ 0), mul_zero]
        · rfl).trans intervalIntegral.integral_zero
    rw [hz, zero_add]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hτ.2] at hu; dsimp only [K]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hu.1 h
  have hK_u : ∀ u ∈ uIcc ρ 1,
      ∫ τ in ρ..1, K τ u = askeyScaleWeight m u * euclidHatIntegral m (ρ / u) := by
    intro u hu; rw [uIcc_of_le hρ₁.le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hρ₀ hu.1
    have hct : ContinuousOn (fun τ ↦ K τ u) (Icc ρ 1) :=
      hK_cont.comp (Continuous.continuousOn (by fun_prop : Continuous fun τ : ℝ ↦ (τ, u)))
        fun τ hτ ↦ ⟨hτ, hu⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hct.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
      ((hct.mono (Icc_subset_Icc_left hu.1)).intervalIntegrable_of_Icc hu.2)]
    have hz : ∫ τ in u..1, K τ u = 0 :=
      (intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hu.2] at hτ; dsimp only [K]; split_ifs with htu
        · rw [le_antisymm htu hτ.1, sub_self, zero_pow (by omega : m ≠ 0), mul_zero]
        · rfl).trans intervalIntegral.integral_zero
    rw [hz, add_zero]
    have hleft : ∫ τ in ρ..u, K τ u =
        askeyScaleWeight m u * ∫ τ in ρ..u, u ^ (-(2 * (m : ℝ) + 1)) * (u ^ 2 - τ ^ 2) ^ m := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hu.1] at hτ; dsimp only [K]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ.2 h]; ring
    rw [hleft]; congr 1
    rw [euclidHatIntegral_of_le ((div_le_one hu_pos).mpr hu.1),
      max_eq_right (div_nonneg hρ₀.le hu_pos.le)]
    have hscale := intervalIntegral.integral_comp_mul_left
      (fun τ ↦ u ^ (-(2 * (m : ℝ) + 1)) * (u ^ 2 - τ ^ 2) ^ m) (a := ρ / u) (b := 1) hu_pos.ne'
    rw [mul_div_cancel₀ ρ hu_pos.ne', mul_one] at hscale
    have hsmul : (∫ s in (ρ / u)..1, u ^ (-(2 * (m : ℝ) + 1)) * (u ^ 2 - (u * s) ^ 2) ^ m) =
        u⁻¹ * ∫ s in (ρ / u)..1, (1 - s ^ 2) ^ m := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have h1 : (u ^ 2 - (u * s) ^ 2) ^ m = u ^ (2 * m) * (1 - s ^ 2) ^ m := by
        rw [pow_mul u 2 m, ← mul_pow]; congr 1; ring
      have h2 : u ^ (-(2 * (m : ℝ) + 1)) * u ^ (2 * m) = u⁻¹ := by
        rw [← Real.rpow_natCast u (2 * m), ← Real.rpow_add hu_pos, ← Real.rpow_neg_one]
        congr 1; push_cast; ring
      rw [h1, ← mul_assoc, h2]
    exact mul_left_cancel₀ (inv_ne_zero hu_pos.ne')
      (by simpa [smul_eq_mul] using hscale.symm.trans hsmul)
  have hstep1 : (∫ τ in ρ..1, (m + 1 : ℝ) * (1 - τ) ^ m) =
      ∫ τ in ρ..1, (((m + 1 : ℝ) / 2 ^ m) * (1 - τ ^ 2) ^ m + ∫ u in ρ..1, K τ u) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [hK_tau τ hτ]; rw [uIcc_of_le hρ₁.le] at hτ
      exact (inner_scaleMixture_identity hm (lt_of_lt_of_le hρ₀ hτ.1) hτ.2).symm
  have hint_K : IntervalIntegrable (fun τ ↦ ∫ u in ρ..1, K τ u) volume ρ 1 :=
    ((by fun_prop : ContinuousOn
      (fun τ ↦ (m + 1 : ℝ) * (1 - τ) ^ m - ((m + 1 : ℝ) / 2 ^ m) * (1 - τ ^ 2) ^ m)
      (Icc ρ 1)).congr fun τ hτ ↦ by
        have h := inner_scaleMixture_identity hm (lt_of_lt_of_le hρ₀ hτ.1) hτ.2
        have hKt := hK_tau τ (by rwa [uIcc_of_le hρ₁.le])
        linarith).intervalIntegrable_of_Icc hρ₁.le
  have hpoly_int :
      IntervalIntegrable (fun τ : ℝ ↦ ((m + 1 : ℝ) / 2 ^ m) * (1 - τ ^ 2) ^ m) volume ρ 1 :=
    (by fun_prop : Continuous _).intervalIntegrable ρ 1
  rw [hlhs, intervalIntegral.integral_add hpoly_int hint_K,
    intervalIntegral.integral_const_mul, hswap, intervalIntegral.integral_congr hK_u] at hstep1
  have hcg := continuousOn_scaleMixture_integrand m hρ₀.le
  have hext0 : ∫ u in (0 : ℝ)..1, askeyScaleWeight m u * euclidHatIntegral m (ρ / u) =
      ∫ u in ρ..1, askeyScaleWeight m u * euclidHatIntegral m (ρ / u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcg.mono (Icc_subset_Icc_right hρ₁.le)).intervalIntegrable_of_Icc hρ₀.le)
      ((hcg.mono (Icc_subset_Icc_left hρ₀.le)).intervalIntegrable_of_Icc hρ₁.le)]
    have hz : ∫ u in (0 : ℝ)..ρ, askeyScaleWeight m u * euclidHatIntegral m (ρ / u) = 0 :=
      (intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hρ₀.le] at hu; rcases hu.1.eq_or_lt with rfl | hu_pos
        · simp
        · rcases hu.2.eq_or_lt with rfl | hu_lt
          · simp [div_self hu_pos.ne']
          · rw [euclidHatIntegral_of_gt ((one_lt_div hu_pos).mpr hu_lt), mul_zero]).trans
        intervalIntegral.integral_zero
    rw [hz, zero_add]
  have hEρ : euclidHatIntegral m ρ = ∫ τ in ρ..1, (1 - τ ^ 2) ^ m := by
    rw [euclidHatIntegral_of_le hρ₁.le, max_eq_right hρ₀.le]
  rw [hEρ, hext0]; exact hstep1

/-- Askey's radial scale-mixture representation of `(1 - r)^{m+1}` (`r ∈ [0, 1]`, `1 ≤ m`) as a
nonnegative combination of rescaled Euclid's hat integrals `euclidHatIntegral m (r / u)`. -/
theorem radialTruncatedPower_eq_scaleMixture_euclidHatIntegral (m : ℕ) (hm : 1 ≤ m)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    (1 - r) ^ (m + 1) = ((m + 1 : ℝ) / 2 ^ m) * euclidHatIntegral m r +
      ∫ u in (0 : ℝ)..1, askeyScaleWeight m u * euclidHatIntegral m (r / u) := by
  rcases hr₀.eq_or_lt with rfl | hr_pos
  · let ρ : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
    have hρ0 : ∀ n, 0 < ρ n := fun _ ↦ by positivity
    have hρ1 : ∀ n, ρ n < 1 := fun n ↦
      (div_lt_one (by positivity)).mpr (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    have ht0 : Tendsto ρ atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, ρ, one_div, Nat.cast_add, Nat.cast_one]; ring_nf
    have hW_cont : Continuous (askeyScaleWeight m) := continuous_askeyScaleWeight m
    have hdct : Tendsto
        (fun n ↦ ∫ u in (0 : ℝ)..1, askeyScaleWeight m u * euclidHatIntegral m (ρ n / u)) atTop
        (𝓝 (∫ u in (0 : ℝ)..1, askeyScaleWeight m u * euclidHatIntegral m (0 / u))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun u ↦ ‖askeyScaleWeight m u‖) ?_ ?_ (hW_cont.norm.intervalIntegrable 0 1) ?_
      · refine Eventually.of_forall fun n ↦ ?_
        rw [uIoc_of_le zero_le_one]
        exact ((continuousOn_scaleMixture_integrand m (hρ0 n).le).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · refine Eventually.of_forall fun n ↦ ae_of_all _ fun u _ ↦ ?_
        have hIcc := euclidHatIntegral_mem_Icc m (ρ n / u)
        rw [norm_mul, Real.norm_of_nonneg hIcc.1]
        exact mul_le_of_le_one_right (norm_nonneg _) hIcc.2
      · refine ae_of_all _ fun u hu ↦ ?_
        rw [uIoc_of_le zero_le_one] at hu
        exact tendsto_const_nhds.mul ((continuous_euclidHatIntegral m).continuousAt.tendsto.comp
          (ht0.div_const u))
    have hlim1 : Tendsto (fun n ↦ (1 - ρ n) ^ (m + 1)) atTop (𝓝 ((1 - (0 : ℝ)) ^ (m + 1))) :=
      ((continuous_const.sub continuous_id).pow (m + 1)).continuousAt.tendsto.comp ht0
    have hlim2 := (((continuous_const.mul
      (continuous_euclidHatIntegral m)).continuousAt.tendsto.comp ht0).add hdct).congr fun n ↦
        (scaleMixture_of_pos_lt m hm (hρ0 n) (hρ1 n)).symm
    exact tendsto_nhds_unique hlim1 hlim2
  · rcases hr₁.eq_or_lt with rfl | hr_lt
    · have hz : ∫ u in (0 : ℝ)..1, askeyScaleWeight m u * euclidHatIntegral m (1 / u) = 0 :=
        (intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le zero_le_one] at hu; rcases hu.1.eq_or_lt with rfl | hu_pos
          · simp
          · rcases hu.2.eq_or_lt with rfl | hu_lt
            · simp
            · rw [euclidHatIntegral_of_gt (one_lt_one_div hu_pos hu_lt), mul_zero]).trans
          intervalIntegral.integral_zero
      rw [euclidHatIntegral_one, hz, mul_zero, add_zero, sub_self, zero_pow (Nat.succ_ne_zero m)]
    · exact scaleMixture_of_pos_lt m hm hr_pos hr_lt

end FourierAnalysis
