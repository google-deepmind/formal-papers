module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Schroder

import PaperLib.Combinatorics.Analytic.DeltaTransfer
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Analytic Combinatorics and Asymptotics of Large Schröder Numbers

This module develops the exponential growth rate, elementary combinatorial bounds, complex
generating-function representation on the disc of convergence, and Flajolet–Odlyzko singularity
transfer asymptotics for the large Schröder numbers `Nat.largeSchroder` (OEIS A006318):

1. **Growth rate and asymptotic constant**: `Nat.largeSchroderGrowthRate = 3 + 2 * √2`, its
   reciprocal `3 - 2 * √2`, and `Nat.largeSchroderAsympConst = √(3 * √2 + 4) / (2 * √π)`.
2. **Elementary combinatorial bounds**: strict positivity (`Nat.largeSchroder_pos`), the step
   lower bound `2 * L_n ≤ L_{n+1}` (`Nat.two_mul_largeSchroder_le_succ`), and the upper bound
   `L_n ≤ 6^n` (`Nat.largeSchroder_le_six_pow`) via the recurrence partial sums at `x = 1/6`.
3. **Complex generating series**: exact `HasSum` expansions on `Metric.ball 0 (3 - 2 * √2)` for
   both the shifted series `∑_{n ≥ 1} L_{n-1} z^n` (`Nat.hasSum_largeSchroder_ball`) and the
   unshifted series `∑_{n ≥ 0} L_n z^n` (`Nat.hasSum_largeSchroder_succ_ball`).
4. **Asymptotic equivalence and limits**: $\Delta$-domain transfer via
   `Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real` yields
   `L_{n-1} ~ (C / λ) * λ^n * n^{-3/2}` (`Nat.isEquivalent_largeSchroder_pred`) and
   `L_n ~ C * λ^n * n^{-3/2}` (`Nat.isEquivalent_largeSchroder`), together with the ratio limit
   `L_n / L_{n+1} → 3 - 2 * √2` (`Nat.tendsto_largeSchroder_ratio`) and root limit
   `L_n^{1/n} → 3 + 2 * √2` (`Nat.tendsto_rpow_largeSchroder`).

## Main declarations

- `Nat.largeSchroderGrowthRate`, `Nat.largeSchroderGrowthRate_def`,
  `Nat.largeSchroderGrowthRate_pos`, `Nat.inv_largeSchroderGrowthRate`.
- `Nat.largeSchroderAsympConst`, `Nat.largeSchroderAsympConst_def`,
  `Nat.largeSchroderAsympConst_pos`.
- `Nat.largeSchroder_pos`, `Nat.two_mul_largeSchroder_le_succ`, `Nat.largeSchroder_le_six_pow`.
- `Nat.hasSum_largeSchroder_ball`, `Nat.hasSum_largeSchroder_succ_ball`.
- `Nat.isEquivalent_largeSchroder_pred`, `Nat.isEquivalent_largeSchroder`,
  `Nat.tendsto_largeSchroder_ratio`, `Nat.tendsto_rpow_largeSchroder`.

## References

* Robert Dougherty-Bliss, Alejandro B. Galván, Michaela A. Polley, David Shuster, *Enumerating
  separable derangements*, arXiv:2608.27583 (2026) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter
open scoped Topology Asymptotics

namespace Nat

/-! ### Growth Rate and Asymptotic Constant -/

/-- The exponential growth rate `3 + 2 * √2` of the large Schröder numbers `Nat.largeSchroder`. -/
@[expose]
noncomputable def largeSchroderGrowthRate : ℝ := 3 + 2 * Real.sqrt 2

/-- Unfolding formula for `Nat.largeSchroderGrowthRate`. -/
theorem largeSchroderGrowthRate_def :
    largeSchroderGrowthRate = 3 + 2 * Real.sqrt 2 :=
  rfl

/-- Positivity of `Nat.largeSchroderGrowthRate`. -/
theorem largeSchroderGrowthRate_pos : 0 < largeSchroderGrowthRate := by
  rw [largeSchroderGrowthRate_def]
  positivity

/-- The reciprocal of `Nat.largeSchroderGrowthRate` equals the dominant singularity radius
`3 - 2 * √2`. -/
theorem inv_largeSchroderGrowthRate :
    largeSchroderGrowthRate⁻¹ = 3 - 2 * Real.sqrt 2 := by
  rw [largeSchroderGrowthRate_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : (3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) = 1 := by
    calc (3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2)
        = 9 - 4 * Real.sqrt 2 ^ 2 := by ring
      _ = 1 := by rw [hsq]; norm_num
  exact inv_eq_of_mul_eq_one_right hmul

/-- The asymptotic prefactor `√(3 * √2 + 4) / (2 * √π)` in
`Nat.largeSchroder n ~ largeSchroderAsympConst * largeSchroderGrowthRate ^ n * n ^ (-(3 / 2))`. -/
@[expose]
noncomputable def largeSchroderAsympConst : ℝ :=
  Real.sqrt (3 * Real.sqrt 2 + 4) / (2 * Real.sqrt Real.pi)

/-- Unfolding formula for `Nat.largeSchroderAsympConst`. -/
theorem largeSchroderAsympConst_def :
    largeSchroderAsympConst = Real.sqrt (3 * Real.sqrt 2 + 4) / (2 * Real.sqrt Real.pi) :=
  rfl

/-- Positivity of `Nat.largeSchroderAsympConst`. -/
theorem largeSchroderAsympConst_pos : 0 < largeSchroderAsympConst := by
  rw [largeSchroderAsympConst_def]
  positivity

/-! ### Elementary Bounds -/

/-- Every large Schröder number `Nat.largeSchroder n` is strictly positive. -/
theorem largeSchroder_pos (n : ℕ) : 0 < largeSchroder n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [largeSchroder_succ]
    exact lt_of_lt_of_le ih (Nat.le_add_right _ _)

/-- Every large Schröder number satisfies `2 * L_n ≤ L_{n + 1}`. -/
theorem two_mul_largeSchroder_le_succ (n : ℕ) :
    2 * largeSchroder n ≤ largeSchroder (n + 1) := by
  rw [largeSchroder_succ]
  have h0 : largeSchroder 0 * largeSchroder (n - 0) ≤
      ∑ i ∈ Finset.Iic n, largeSchroder i * largeSchroder (n - i) :=
    Finset.single_le_sum (f := fun i ↦ largeSchroder i * largeSchroder (n - i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr (Nat.zero_le n))
  simp only [largeSchroder_zero, one_mul, tsub_zero] at h0
  omega

private def largeSchroderPartialSum (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (N + 1), (largeSchroder n : ℚ) * (1 / 6 : ℚ) ^ (n + 1)

private lemma largeSchroderPartialSum_nonneg (N : ℕ) : 0 ≤ largeSchroderPartialSum N :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma largeSchroderPartialSum_le (N : ℕ) :
    largeSchroderPartialSum N ≤ 1 / 3 := by
  induction N with
  | zero =>
    simp only [largeSchroderPartialSum, zero_add, Finset.range_one, Finset.sum_singleton,
      largeSchroder_zero, Nat.cast_one, pow_one, one_mul]
    norm_num
  | succ N ih =>
    let u : ℕ → ℚ := fun m ↦ (largeSchroder m : ℚ) * (1 / 6 : ℚ) ^ (m + 1)
    have hu_nn : ∀ m : ℕ, 0 ≤ u m := fun m ↦ by positivity
    have hsplit : largeSchroderPartialSum (N + 1) =
        (∑ k ∈ Finset.range (N + 1), (largeSchroder (k + 1) : ℚ) * (1 / 6 : ℚ) ^ (k + 2)) +
          1 / 6 := by
      simp only [largeSchroderPartialSum, Finset.sum_range_succ', largeSchroder_zero,
        Nat.cast_one, zero_add, pow_one, one_mul]
    have hstep : ∀ k : ℕ, (largeSchroder (k + 1) : ℚ) * (1 / 6 : ℚ) ^ (k + 2) =
        (1 / 6 : ℚ) * u k + ∑ ij ∈ Finset.antidiagonal k, u ij.1 * u ij.2 := by
      intro k
      have hrec : largeSchroder (k + 1) =
          largeSchroder k + ∑ i ∈ Finset.range (k + 1),
            largeSchroder i * largeSchroder (k - i) := by
        rw [largeSchroder_succ, ← Nat.Iio_eq_range, Finset.Iio_add_one_eq_Iic]
      rw [hrec, Nat.cast_add, Nat.cast_sum, add_mul]
      congr 1
      · simp only [u]; ring
      · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ u i * u j) k,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [u, Nat.cast_mul]
        have hpow : (1 / 6 : ℚ) ^ (i + 1) * (1 / 6 : ℚ) ^ (k - i + 1) =
            (1 / 6 : ℚ) ^ (k + 2) := by
          rw [← pow_add]; congr 1; omega
        rw [mul_mul_mul_comm, hpow]
    have hconv_le :
        (∑ k ∈ Finset.range (N + 1), ∑ ij ∈ Finset.antidiagonal k, u ij.1 * u ij.2) ≤
          largeSchroderPartialSum N ^ 2 := by
      let S : Finset ℕ := Finset.range (N + 1)
      have hdisj : (S : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ij h1 h2
        rw [Finset.mem_antidiagonal] at h1 h2
        exact hne (h1.symm.trans h2)
      rw [← Finset.sum_biUnion hdisj]
      have hsub : S.biUnion Finset.antidiagonal ⊆ S ×ˢ S := by
        intro ij hij
        rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hmem⟩
        rw [Finset.mem_antidiagonal] at hmem
        rw [Finset.mem_range] at hk
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      calc ∑ ij ∈ S.biUnion Finset.antidiagonal, u ij.1 * u ij.2
          ≤ ∑ ij ∈ S ×ˢ S, u ij.1 * u ij.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun ij _ _ ↦
              mul_nonneg (hu_nn ij.1) (hu_nn ij.2)
        _ = (∑ i ∈ S, u i) * (∑ j ∈ S, u j) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
        _ = largeSchroderPartialSum N ^ 2 := by
            rw [sq]; rfl
    have hsum_eq :
        (∑ k ∈ Finset.range (N + 1), (largeSchroder (k + 1) : ℚ) * (1 / 6 : ℚ) ^ (k + 2)) =
          (1 / 6 : ℚ) * largeSchroderPartialSum N +
            ∑ k ∈ Finset.range (N + 1), ∑ ij ∈ Finset.antidiagonal k, u ij.1 * u ij.2 := by
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    rw [hsplit, hsum_eq]
    have hnn := largeSchroderPartialSum_nonneg N
    nlinarith

/-- Exponential upper bound `Nat.largeSchroder n ≤ 6 ^ n` for all `n : ℕ`. -/
theorem largeSchroder_le_six_pow (n : ℕ) : largeSchroder n ≤ 6 ^ n := by
  rcases n with _ | n
  · simp
  have hle := largeSchroderPartialSum_le (n + 1)
  have hsplit : largeSchroderPartialSum (n + 1) =
      (∑ k ∈ Finset.range (n + 1), (largeSchroder (k + 1) : ℚ) * (1 / 6 : ℚ) ^ (k + 2)) +
        1 / 6 := by
    simp only [largeSchroderPartialSum, Finset.sum_range_succ', largeSchroder_zero, Nat.cast_one,
      zero_add, pow_one, one_mul]
  rw [hsplit] at hle
  have htail :
      ∑ k ∈ Finset.range (n + 1), (largeSchroder (k + 1) : ℚ) * (1 / 6 : ℚ) ^ (k + 2) ≤
        1 / 6 := by
    linarith
  have hterm : (largeSchroder (n + 1) : ℚ) * (1 / 6 : ℚ) ^ (n + 2) ≤
      ∑ k ∈ Finset.range (n + 1), (largeSchroder (k + 1) : ℚ) * (1 / 6 : ℚ) ^ (k + 2) :=
    Finset.single_le_sum
      (f := fun k ↦ (largeSchroder (k + 1) : ℚ) * (1 / 6 : ℚ) ^ (k + 2))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hq : (largeSchroder (n + 1) : ℚ) * (1 / 6 : ℚ) ^ (n + 2) ≤ 1 / 6 := hterm.trans htail
  have h6 : (largeSchroder (n + 1) : ℚ) ≤ (6 : ℚ) ^ (n + 1) := by
    have hpow_pos : (0 : ℚ) < (6 : ℚ) ^ (n + 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hq hpow_pos.le
    calc (largeSchroder (n + 1) : ℚ)
        = (largeSchroder (n + 1) : ℚ) * (1 / 6 : ℚ) ^ (n + 2) * (6 : ℚ) ^ (n + 2) := by
          rw [mul_assoc, one_div, inv_pow, inv_mul_cancel₀ hpow_pos.ne', mul_one]
      _ ≤ (1 / 6 : ℚ) * (6 : ℚ) ^ (n + 2) := hmul
      _ = (6 : ℚ) ^ (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
        ring
  exact_mod_cast h6

/-! ### Complex Generating Function on the Disc of Convergence -/

private noncomputable def schroderSplitFun (z : ℂ) : ℂ :=
  (1 - z -
    (1 - z / ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
    (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) / 2

private lemma sqrt2_mul_two_lt_three : 2 * Real.sqrt 2 < 3 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [Real.sqrt_nonneg 2]

private lemma schroderSingRadius_pos : 0 < 3 - 2 * Real.sqrt 2 :=
  sub_pos.mpr sqrt2_mul_two_lt_three

private lemma schroderSingRadius_mul_growth :
    (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2)
      = 9 - 4 * Real.sqrt 2 ^ 2 := by ring
    _ = 1 := by rw [hsq]; norm_num

private lemma two_mul_schroderSingRadius_lt_growth :
    2 * (3 - 2 * Real.sqrt 2) < 3 + 2 * Real.sqrt 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    have hsq : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw
    rw [Complex.zero_cpow (by norm_num), zero_pow (by norm_num)]
  · rw [sq, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add, ← mul_add]
    norm_num
    exact Complex.exp_log hw

private lemma schroderRadical_sq (z : ℂ) :
    ((1 - z / ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
      (1 - z) ^ 2 - 4 * z := by
  rw [mul_pow, cpow_half_sq, cpow_half_sq]
  have hρ_inv : ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) := by
    have hmul : ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) * ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast schroderSingRadius_mul_growth
    exact inv_eq_of_mul_eq_one_right hmul
  have hlam_inv : ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) := by
    have hmul : ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) * ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      rw [mul_comm]
      exact_mod_cast schroderSingRadius_mul_growth
    exact inv_eq_of_mul_eq_one_right hmul
  rw [div_eq_mul_inv, div_eq_mul_inv, hρ_inv, hlam_inv]
  have hsum : ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) + ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) = 6 := by
    norm_cast; ring
  have hprod : ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) * ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    rw [mul_comm]
    exact_mod_cast schroderSingRadius_mul_growth
  linear_combination -z * hsum + z ^ 2 * hprod

private lemma schroderSplitFun_sq_eq (z : ℂ) :
    schroderSplitFun z ^ 2 - (1 - z) * schroderSplitFun z + z = 0 := by
  let u : ℂ :=
    (1 - z / ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
  have hu : u ^ 2 = (1 - z) ^ 2 - 4 * z := schroderRadical_sq z
  have hs : schroderSplitFun z = (1 - z - u) / 2 := rfl
  have h4 : (4 : ℂ) * (schroderSplitFun z ^ 2 - (1 - z) * schroderSplitFun z + z) = 0 := by
    rw [hs]
    linear_combination hu
  exact (_root_.mul_eq_zero.mp h4).resolve_left (by norm_num)

private lemma schroder_den_ne_zero (z : ℂ) :
    1 - z +
      (1 - z / ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
        (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h0
  let u : ℂ :=
    (1 - z / ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
  have hu_eq : u = -(1 - z) := eq_neg_of_add_eq_zero_right h0
  have hsq : u ^ 2 = (1 - z) ^ 2 := by rw [hu_eq, neg_sq]
  have hz : (4 : ℂ) * z = 0 := by linear_combination schroderRadical_sq z - hsq
  have hz0 : z = 0 := (_root_.mul_eq_zero.mp hz).resolve_left (by norm_num)
  subst hz0
  simp only [sub_zero, zero_div, Complex.one_cpow, mul_one] at h0
  norm_num at h0

private lemma schroderSplitFun_differentiableOn :
    DifferentiableOn ℂ schroderSplitFun
      (Combinatorics.Analytic.rescaledDeltaDomain
        ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) (Real.pi / 4) 2) := by
  have h1 : DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 - z / ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ))
      (Combinatorics.Analytic.rescaledDeltaDomain
        ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) (Real.pi / 4) 2) :=
    ((differentiableOn_const 1).sub (differentiableOn_id.div_const _)).cpow_const
      fun z hz ↦
        Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain
          (by positivity) hz
  have h2 : DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ))
      (Combinatorics.Analytic.rescaledDeltaDomain
        ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) (Real.pi / 4) 2) := by
    refine ((differentiableOn_const 1).sub (differentiableOn_id.div_const _)).cpow_const
      fun z hz ↦ ?_
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff,
      Combinatorics.Analytic.mem_deltaDomain_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg schroderSingRadius_pos.le] at hz
    have hzn : ‖z‖ < 2 * (3 - 2 * Real.sqrt 2) :=
      (div_lt_iff₀ schroderSingRadius_pos).mp hz.1
    have hlam_pos : 0 < 3 + 2 * Real.sqrt 2 := by positivity
    have hz_lam : ‖z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, div_lt_one hlam_pos]
      exact hzn.trans two_mul_schroderSingRadius_lt_growth
    have hre : 0 < (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)).re := by
      have hle := Complex.re_le_norm (z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.one_re]
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).sub (h1.mul h2)).div_const 2

private lemma ball_subset_schroderDelta :
    Metric.ball (0 : ℂ) (3 - 2 * Real.sqrt 2) ⊆
      Combinatorics.Analytic.rescaledDeltaDomain
        ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) (Real.pi / 4) 2 := by
  intro z hz
  rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff]
  apply Combinatorics.Analytic.ball_subset_deltaDomain (by linarith [Real.pi_pos]) (by norm_num)
  rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
    Real.norm_of_nonneg schroderSingRadius_pos.le, div_lt_one schroderSingRadius_pos]
  simpa [Metric.mem_ball, dist_zero_right] using hz

private lemma summable_norm_largeSchroder_mul_pow {z : ℂ} (hz : ‖z‖ < 1 / 6) :
    Summable (fun n : ℕ ↦ ‖(largeSchroder n : ℂ) * z ^ n‖) := by
  have hgeom : Summable (fun n : ℕ ↦ (6 * ‖z‖) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  gcongr
  exact_mod_cast largeSchroder_le_six_pow n

private lemma summable_norm_largeSchroder_pred_mul_pow {z : ℂ} (hz : ‖z‖ < 1 / 6) :
    Summable (fun n : ℕ ↦
      ‖(if n = 0 then (0 : ℂ) else (largeSchroder (n - 1) : ℂ)) * z ^ n‖) := by
  have hgeom : Summable (fun n : ℕ ↦ (6 * ‖z‖) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
    have hle : (largeSchroder n : ℝ) ≤ (6 : ℝ) ^ (n + 1) := by
      calc (largeSchroder n : ℝ) ≤ (6 : ℝ) ^ n := by exact_mod_cast largeSchroder_le_six_pow n
        _ ≤ (6 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    gcongr

/-- **Complex generating function on the disc of convergence (shifted form).** For every `z : ℂ`
with `‖z‖ < 3 - 2 * √2`, the shifted large Schröder series `∑_{n ≥ 1} L_{n-1} z^n` converges to
`(1 - z - (1 - z / (3 - 2 * √2))^(1/2) * (1 - z / (3 + 2 * √2))^(1/2)) / 2`. -/
theorem hasSum_largeSchroder_ball {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (3 - 2 * Real.sqrt 2)) :
    HasSum
      (fun n : ℕ ↦ (if n = 0 then (0 : ℂ) else (largeSchroder (n - 1) : ℂ)) * z ^ n)
      ((1 - z -
        (1 - z / ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
        (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) / 2) := by
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (largeSchroder (n - 1) : ℂ)
  let S : ℂ → ℂ := fun w ↦ ∑' n : ℕ, (largeSchroder n : ℂ) * w ^ n
  let T : ℂ → ℂ := fun w ↦ ∑' n : ℕ, a n * w ^ n
  have hT_fps : HasFPowerSeriesOnBall T (.ofScalars ℂ a) 0 (ENNReal.ofReal (1 / 6)) := by
    refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_,
      ENNReal.ofReal_pos.mpr (by norm_num), fun {w} hw ↦ ?_⟩
    · have hr'_lt : (r' : ℝ) < 1 / 6 := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hr'
        exact hr'
      refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      have ha_le : ‖a n‖ ≤ (6 : ℝ) ^ n := by
        rcases n with _ | n
        · simp [a]
        · simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Complex.norm_natCast]
          calc (largeSchroder n : ℝ) ≤ (6 : ℝ) ^ n := by
                exact_mod_cast largeSchroder_le_six_pow n
            _ ≤ (6 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      have hpow_le : (6 * (r' : ℝ)) ^ n ≤ 1 :=
        pow_le_one₀ (by positivity) (by linarith)
      calc ‖a n‖ * (r' : ℝ) ^ n ≤ (6 : ℝ) ^ n * (r' : ℝ) ^ n := by gcongr
        _ = (6 * (r' : ℝ)) ^ n := (mul_pow _ _ _).symm
        _ ≤ 1 := hpow_le
    · have hw_lt : ‖w‖ < 1 / 6 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
          ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hw
        exact hw
      have hs := (summable_norm_largeSchroder_pred_mul_pow hw_lt).of_norm
      simpa [T, a, zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
        using hs.hasSum
  have hT_sq : ∀ w : ℂ, ‖w‖ < 1 / 6 → T w ^ 2 - (1 - w) * T w + w = 0 := by
    intro w hw
    have hsS_norm : Summable (fun n : ℕ ↦ ‖(largeSchroder n : ℂ) * w ^ n‖) :=
      summable_norm_largeSchroder_mul_pow hw
    have hsS : Summable (fun n : ℕ ↦ (largeSchroder n : ℂ) * w ^ n) := hsS_norm.of_norm
    have hsT : Summable (fun n : ℕ ↦ a n * w ^ n) :=
      (summable_norm_largeSchroder_pred_mul_pow hw).of_norm
    have hTS : T w = w * S w := by
      have hTS_term : ∀ n : ℕ,
          a (n + 1) * w ^ (n + 1) = w * ((largeSchroder n : ℂ) * w ^ n) := by
        intro n
        simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, pow_add, pow_one]
        ring
      have h0 : a 0 * w ^ 0 = 0 := by simp [a]
      rw [show T w = a 0 * w ^ 0 + ∑' n : ℕ, a (n + 1) * w ^ (n + 1) from
        hsT.tsum_eq_zero_add, h0, zero_add]
      simp_rw [hTS_term]
      exact hsS.tsum_mul_left w
    have hS_sq : S w * S w = ∑' k : ℕ,
        (∑ i ∈ Finset.range (k + 1), (largeSchroder i : ℂ) * (largeSchroder (k - i) : ℂ)) *
          w ^ k := by
      rw [show S w * S w = ∑' k : ℕ, ∑ i ∈ Finset.range (k + 1),
          ((largeSchroder i : ℂ) * w ^ i) * ((largeSchroder (k - i) : ℂ) * w ^ (k - i)) from
        tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsS_norm hsS_norm]
      refine tsum_congr fun k ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hik]
    have hsS_sq_norm : Summable (fun k : ℕ ↦
        (∑ i ∈ Finset.range (k + 1), (largeSchroder i : ℂ) * (largeSchroder (k - i) : ℂ)) *
          w ^ k) := by
      have h0 := summable_norm_sum_mul_range_of_summable_norm hsS_norm hsS_norm |>.of_norm
      refine h0.congr fun k ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hik]
    have hS_eq : S w = 1 + w * S w + w * (S w * S w) := by
      have hsucc : S w = 1 + ∑' k : ℕ, (largeSchroder (k + 1) : ℂ) * w ^ (k + 1) := by
        simpa [S] using hsS.tsum_eq_zero_add
      have h1 : w * S w = ∑' k : ℕ, (largeSchroder k : ℂ) * w ^ (k + 1) := by
        rw [← hsS.tsum_mul_left w]
        exact tsum_congr fun k ↦ by rw [pow_add, pow_one]; ring
      have h2 : w * (S w * S w) = ∑' k : ℕ,
          (∑ i ∈ Finset.range (k + 1), (largeSchroder i : ℂ) * (largeSchroder (k - i) : ℂ)) *
            w ^ (k + 1) := by
        rw [hS_sq, ← hsS_sq_norm.tsum_mul_left w]
        exact tsum_congr fun k ↦ by rw [pow_add, pow_one]; ring
      have hs1 : Summable (fun k : ℕ ↦ (largeSchroder k : ℂ) * w ^ (k + 1)) :=
        (hsS.mul_left w).congr fun k ↦ by rw [pow_add, pow_one]; ring
      have hs2 : Summable (fun k : ℕ ↦
          (∑ i ∈ Finset.range (k + 1), (largeSchroder i : ℂ) * (largeSchroder (k - i) : ℂ)) *
            w ^ (k + 1)) :=
        (hsS_sq_norm.mul_left w).congr fun k ↦ by rw [pow_add, pow_one]; ring
      have htail :
          (∑' k : ℕ, (largeSchroder (k + 1) : ℂ) * w ^ (k + 1)) =
            (∑' k : ℕ, (largeSchroder k : ℂ) * w ^ (k + 1)) +
            (∑' k : ℕ,
              (∑ i ∈ Finset.range (k + 1), (largeSchroder i : ℂ) * (largeSchroder (k - i) : ℂ)) *
                w ^ (k + 1)) := by
        rw [← hs1.tsum_add hs2]
        refine tsum_congr fun k ↦ ?_
        have hrec : largeSchroder (k + 1) =
            largeSchroder k + ∑ i ∈ Finset.range (k + 1),
              largeSchroder i * largeSchroder (k - i) := by
          rw [largeSchroder_succ, ← Nat.Iio_eq_range, Finset.Iio_add_one_eq_Iic]
        rw [hrec, Nat.cast_add, Nat.cast_sum, add_mul]
        simp [Nat.cast_mul]
      calc S w = 1 + ∑' k : ℕ, (largeSchroder (k + 1) : ℂ) * w ^ (k + 1) := hsucc
        _ = 1 + (w * S w + w * (S w * S w)) := by rw [htail, h1, h2]
        _ = 1 + w * S w + w * (S w * S w) := by ring
    rw [hTS]
    linear_combination -w * hS_eq
  have hev_eq : T =ᶠ[𝓝 (0 : ℂ)] schroderSplitFun := by
    have hT0 : T 0 = 0 := by
      dsimp only [T]
      convert tsum_zero with n
      rcases n with _ | n <;> simp [a]
    have hf0 : schroderSplitFun 0 = 0 := by simp [schroderSplitFun]
    have hT_cont : ContinuousAt T 0 :=
      hT_fps.continuousOn.continuousAt
        (Metric.eball_mem_nhds 0 (ENNReal.ofReal_pos.mpr (by norm_num)))
    have hf_diff : DifferentiableOn ℂ schroderSplitFun
        (Metric.ball (0 : ℂ) (3 - 2 * Real.sqrt 2)) :=
      schroderSplitFun_differentiableOn.mono ball_subset_schroderDelta
    have hf_cont : ContinuousAt schroderSplitFun 0 :=
      hf_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 schroderSingRadius_pos)
    have hsum_tend : Tendsto (fun w : ℂ ↦ T w + schroderSplitFun w - (1 - w))
        (𝓝 0) (𝓝 (-1)) := by
      have hc : ContinuousAt (fun w : ℂ ↦ T w + schroderSplitFun w - (1 - w)) 0 :=
        (hT_cont.add hf_cont).sub (continuousAt_const.sub continuousAt_id)
      simpa [hT0, hf0] using hc.tendsto
    have hne : ∀ᶠ w : ℂ in 𝓝 0, T w + schroderSplitFun w - (1 - w) ≠ 0 :=
      hsum_tend.eventually_ne (by norm_num)
    have hball_nhds : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < 1 / 6 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 6)] with w hw
      simpa [Metric.mem_ball, dist_zero_right] using hw
    filter_upwards [hne, hball_nhds] with w hne_w hw
    have hprod0 : (T w - schroderSplitFun w) * (T w + schroderSplitFun w - (1 - w)) = 0 := by
      linear_combination hT_sq w hw - schroderSplitFun_sq_eq w
    rcases _root_.mul_eq_zero.mp hprod0 with hzero | hne_contra
    · exact sub_eq_zero.mp hzero
    · exact absurd hne_contra hne_w
  have hf_ball : DifferentiableOn ℂ schroderSplitFun
      (Metric.ball (0 : ℂ) (3 - 2 * Real.sqrt 2)) :=
    schroderSplitFun_differentiableOn.mono ball_subset_schroderDelta
  have hid_eq : ∀ n : ℕ, iteratedDeriv n schroderSplitFun 0 / (n.factorial : ℂ) = a n := by
    intro n
    rw [hev_eq.symm.iteratedDeriv_eq n]
    have hfac := hT_fps.factorial_smul 1 n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
  have htaylor := Complex.hasSum_taylorSeries_on_ball hf_ball hz
  change HasSum (fun n : ℕ ↦ a n * z ^ n) (schroderSplitFun z)
  refine htaylor.congr_fun fun n ↦ ?_
  rw [← hid_eq n, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

/-- **Complex generating function on the disc of convergence (unshifted form).** For every
`z : ℂ` with `‖z‖ < 3 - 2 * √2`, the large Schröder series `∑_{n ≥ 0} L_n z^n` converges to
`2 / (1 - z + (1 - z / (3 - 2 * √2))^(1/2) * (1 - z / (3 + 2 * √2))^(1/2))`. -/
theorem hasSum_largeSchroder_succ_ball {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (3 - 2 * Real.sqrt 2)) :
    HasSum
      (fun n : ℕ ↦ (largeSchroder n : ℂ) * z ^ n)
      (2 / (1 - z +
        (1 - z / ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
        (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ))) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [sub_zero, zero_div, Complex.one_cpow, mul_one]
    norm_num
    have h0 : (fun n : ℕ ↦ (largeSchroder n : ℂ) * (0 : ℂ) ^ n) =
        (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0) := by
      ext n; rcases n with _ | n <;> simp
    rw [h0]
    exact hasSum_ite_eq 0 (1 : ℂ)
  · have hs := hasSum_largeSchroder_ball hz
    rw [← hasSum_nat_add_iff' 1] at hs
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel] at hs
    have hmul : HasSum (fun n : ℕ ↦ z * ((largeSchroder n : ℂ) * z ^ n))
        (z * (schroderSplitFun z / z)) := by
      rw [mul_div_cancel₀ _ hz0]
      refine hs.congr_fun fun n ↦ ?_
      rw [pow_add, pow_one]; ring
    have hdiv := (hasSum_mul_left_iff hz0).mp hmul
    have hsum_eq : schroderSplitFun z / z =
        2 / (1 - z +
          (1 - z / ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
          (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) := by
      let u :=
        (1 - z / ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
          (1 - z / ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
      have hden : 1 - z + u ≠ 0 := schroder_den_ne_zero z
      have hu_sq : u ^ 2 = (1 - z) ^ 2 - 4 * z := schroderRadical_sq z
      change ((1 - z - u) / 2) / z = 2 / (1 - z + u)
      field_simp [hz0, hden]
      linear_combination -hu_sq
    rwa [hsum_eq] at hdiv

/-! ### Singularity Transfer Asymptotics and Limit Laws -/

private lemma Gamma_neg_half : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by
  have h1 := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.Gamma_one_half_eq] at h1
  linarith

private lemma three_mul_sqrt2_sub_four_pos : 0 < 3 * Real.sqrt 2 - 4 := by
  have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma asympConst_div_growthRate_eq :
    largeSchroderAsympConst / largeSchroderGrowthRate =
      Real.sqrt (3 * Real.sqrt 2 - 4) / (2 * Real.sqrt Real.pi) := by
  have hlam : 0 < 3 + 2 * Real.sqrt 2 := largeSchroderGrowthRate_pos
  have hsq : (3 + 2 * Real.sqrt 2) * Real.sqrt (3 * Real.sqrt 2 - 4) =
      Real.sqrt (3 * Real.sqrt 2 + 4) := by
    have hsub := three_mul_sqrt2_sub_four_pos
    have hrhs_sq : ((3 + 2 * Real.sqrt 2) * Real.sqrt (3 * Real.sqrt 2 - 4)) ^ 2 =
        3 * Real.sqrt 2 + 4 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [mul_pow, Real.sq_sqrt hsub.le]
      calc (3 + 2 * Real.sqrt 2) ^ 2 * (3 * Real.sqrt 2 - 4)
          = (12 * Real.sqrt 2 + 20) * Real.sqrt 2 ^ 2 - 21 * Real.sqrt 2 - 36 := by ring
        _ = 3 * Real.sqrt 2 + 4 := by rw [h2]; ring
    rw [← hrhs_sq, Real.sqrt_sq (mul_nonneg hlam.le (Real.sqrt_nonneg _))]
  rw [largeSchroderAsympConst_def, largeSchroderGrowthRate_def, ← hsq]
  have hpi : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hlam.ne', hpi]

/-- **Shifted asymptotic equivalence for large Schröder numbers.** As `n → ∞`,
`(Nat.largeSchroder (n - 1) : ℝ) ~ (C / λ) * λ ^ n * n ^ (-(3 / 2))`, where
`C = Nat.largeSchroderAsympConst` and `λ = Nat.largeSchroderGrowthRate`. -/
theorem isEquivalent_largeSchroder_pred :
    (fun n : ℕ ↦ (largeSchroder (n - 1) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (largeSchroderAsympConst / largeSchroderGrowthRate) *
        largeSchroderGrowthRate ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  let ρ : ℝ := 3 - 2 * Real.sqrt 2
  let lam : ℝ := 3 + 2 * Real.sqrt 2
  let a₀ : ℝ := (1 - ρ) / 2
  let c : ℝ := -Real.sqrt (3 * Real.sqrt 2 - 4)
  let α : ℝ := -(1 / 2 : ℝ)
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (largeSchroder (n - 1) : ℝ)
  have hc : c ≠ 0 := neg_ne_zero.mpr (Real.sqrt_pos.mpr three_mul_sqrt2_sub_four_pos).ne'
  have hρ : 0 < ρ := schroderSingRadius_pos
  have hα : ∀ k : ℕ, α ≠ -(k : ℝ) := fun k hk ↦ by
    dsimp only [α] at hk
    have hk' : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    have hk_nat : 1 = 2 * k := by exact_mod_cast hk'
    omega
  have ha : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (schroderSplitFun z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz
    have hs := hasSum_largeSchroder_ball hz
    refine hs.congr_fun fun n ↦ ?_
    rcases n with _ | n
    · simp [a]
    · simp [a]
  have hf_exp :
      (fun z : ℂ ↦ schroderSplitFun z - (a₀ : ℂ) -
        (c : ℂ) * (1 - z / (ρ : ℂ)) ^ (-(α : ℂ)))
        =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) (Real.pi / 4) 2] (ρ : ℂ)]
        (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-α)) := by
    let v : ℂ → ℂ := fun z ↦ (1 - z / (lam : ℂ)) ^ (1 / 2 : ℂ)
    have h1ρlam : 1 - ρ / lam = 4 * (3 * Real.sqrt 2 - 4) := by
      have hρ_inv : ρ / lam = 17 - 12 * Real.sqrt 2 := by
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hlam_pos : 0 < lam := largeSchroderGrowthRate_pos
        rw [div_eq_iff hlam_pos.ne']
        dsimp only [ρ, lam]
        linear_combination 24 * hsq
      rw [hρ_inv]; ring
    have hvρ : v (ρ : ℂ) = (-2 * c : ℂ) := by
      have h4 : ((1 - (ρ : ℂ) / (lam : ℂ)) : ℂ) =
          ((4 * (3 * Real.sqrt 2 - 4) : ℝ) : ℂ) := by
        exact_mod_cast h1ρlam
      rw [show v (ρ : ℂ) = (1 - (ρ : ℂ) / (lam : ℂ)) ^ (1 / 2 : ℂ) by rfl, h4,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (mul_nonneg (by norm_num) three_mul_sqrt2_sub_four_pos.le),
        ← Real.sqrt_eq_rpow]
      have hsq4 : Real.sqrt (4 * (3 * Real.sqrt 2 - 4)) =
          2 * Real.sqrt (3 * Real.sqrt 2 - 4) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hsq4]
      simp only [c, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    have hrem_eq : ∀ z : ℂ,
        schroderSplitFun z - (a₀ : ℂ) - (c : ℂ) * (1 - z / (ρ : ℂ)) ^ (-(α : ℂ)) =
          ((ρ : ℂ) - z) / 2 -
            (1 / 2 : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ) * (v z - v (ρ : ℂ)) := by
      intro z
      have hα_neg : -(α : ℂ) = (1 / 2 : ℂ) := by simp [α]
      rw [hα_neg, hvρ]
      simp only [schroderSplitFun, a₀, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_ofNat, v, ρ, lam]
      ring
    simp_rw [hrem_eq]
    have h_lin :
        (fun z : ℂ ↦ ((ρ : ℂ) - z) / 2)
          =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) (Real.pi / 4) 2] (ρ : ℂ)]
          (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-α)) := by
      have hnegα : -α = (1 / 2 : ℝ) := by simp [α]
      rw [hnegα]
      have h_sqrt_o :
          (fun z : ℂ ↦ Real.sqrt ‖1 - z / (ρ : ℂ)‖)
            =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) (Real.pi / 4) 2] (ρ : ℂ)]
            (fun _ : ℂ ↦ (1 : ℝ)) := by
        rw [Asymptotics.isLittleO_one_iff]
        have hc0 : ContinuousAt (fun z : ℂ ↦ Real.sqrt ‖1 - z / (ρ : ℂ)‖) (ρ : ℂ) :=
          (continuous_const.sub (continuous_id.div_const (ρ : ℂ))).norm.sqrt.continuousAt
        have hval : Real.sqrt ‖1 - (ρ : ℂ) / (ρ : ℂ)‖ = 0 := by
          rw [div_self (Complex.ofReal_ne_zero.mpr hρ.ne'), sub_self, norm_zero, Real.sqrt_zero]
        simpa [hval] using hc0.mono_left nhdsWithin_le_nhds
      have h_norm_o :
          (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖)
            =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) (Real.pi / 4) 2] (ρ : ℂ)]
            (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
        have hmul := h_sqrt_o.mul_isBigO
          (Asymptotics.isBigO_refl (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ))
            (𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) (Real.pi / 4) 2] (ρ : ℂ)))
        refine hmul.congr' (Eventually.of_forall fun z ↦ ?_)
          (Eventually.of_forall fun z ↦ one_mul _)
        dsimp only
        rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (norm_nonneg _)]
      have h_O :
          (fun z : ℂ ↦ ((ρ : ℂ) - z) / 2)
            =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) (Real.pi / 4) 2] (ρ : ℂ)]
            (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖) := by
        refine Asymptotics.IsBigO.of_bound (ρ / 2) (Eventually.of_forall fun z ↦ ?_)
        have hrew : ((ρ : ℂ) - z) / 2 = ((ρ / 2 : ℝ) : ℂ) * (1 - z / (ρ : ℂ)) := by
          have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
          field_simp [hρc]
          push_cast
          ring
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ρ / 2),
          Real.norm_of_nonneg (norm_nonneg _)]
      exact h_O.trans_isLittleO h_norm_o
    have h_rad :
        (fun z : ℂ ↦ (1 / 2 : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ) * (v z - v (ρ : ℂ)))
          =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) (Real.pi / 4) 2] (ρ : ℂ)]
          (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (-α)) := by
      have hnegα : -α = (1 / 2 : ℝ) := by simp [α]
      rw [hnegα]
      have hO_u :
          (fun z : ℂ ↦ (1 / 2 : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ))
            =O[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) (Real.pi / 4) 2] (ρ : ℂ)]
            (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound (1 / 2) (Eventually.of_forall fun z ↦ ?_)
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by
            rw [norm_div, norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl,
              Complex.norm_real, Real.norm_of_nonneg (by norm_num)],
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hcp := Complex.norm_cpow_le (1 - z / (ρ : ℂ)) (1 / 2 : ℂ)
        rw [show (1 / 2 : ℂ).re = (1 / 2 : ℝ) by norm_num,
          show (1 / 2 : ℂ).im = 0 by norm_num, mul_zero, Real.exp_zero, div_one] at hcp
        exact hcp
      have ho_v :
          (fun z : ℂ ↦ v z - v (ρ : ℂ))
            =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (ρ : ℂ) (Real.pi / 4) 2] (ρ : ℂ)]
            (fun _ : ℂ ↦ (1 : ℝ)) := by
        rw [Asymptotics.isLittleO_one_iff]
        have hslit : 1 - (ρ : ℂ) / (lam : ℂ) ∈ Complex.slitPlane := by
          have h4 : ((1 - (ρ : ℂ) / (lam : ℂ)) : ℂ) =
              ((4 * (3 * Real.sqrt 2 - 4) : ℝ) : ℂ) := by
            exact_mod_cast h1ρlam
          rw [h4]
          have h4_pos : 0 < 4 * (3 * Real.sqrt 2 - 4) :=
            mul_pos (by norm_num) three_mul_sqrt2_sub_four_pos
          exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using h4_pos))
        have hv_cont : ContinuousAt v (ρ : ℂ) :=
          ((analyticAt_const.sub (analyticAt_id.div_const (c := (lam : ℂ)))).cpow
            analyticAt_const hslit).continuousAt
        have hc : ContinuousAt (fun z : ℂ ↦ v z - v (ρ : ℂ)) (ρ : ℂ) :=
          hv_cont.sub continuousAt_const
        simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_one] using hO_u.mul_isLittleO ho_v
    exact h_lin.sub h_rad
  have htr := Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real
    (by positivity : (0 : ℝ) < Real.pi / 4) (by linarith [Real.pi_pos])
    (by norm_num : (1 : ℝ) < 2) hc hρ hα ha schroderSplitFun_differentiableOn hf_exp
  refine (htr.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp [a, Nat.ne_of_gt hn]
  · filter_upwards with n
    have hinv : (ρ ^ n)⁻¹ = largeSchroderGrowthRate ^ n := by
      rw [← inv_pow, show ρ⁻¹ = largeSchroderGrowthRate by
        dsimp only [ρ]
        rw [← inv_largeSchroderGrowthRate, inv_inv]]
    have hcoeff : c / Real.Gamma α = largeSchroderAsympConst / largeSchroderGrowthRate := by
      rw [asympConst_div_growthRate_eq, show α = -(1 / 2 : ℝ) by rfl, Gamma_neg_half]
      dsimp only [c]
      ring
    rw [hcoeff, hinv, show α - 1 = -(3 / 2 : ℝ) by norm_num]
    ring

/-- **Asymptotic equivalence for large Schröder numbers.** As `n → ∞`,
`(Nat.largeSchroder n : ℝ) ~ C * λ ^ n * n ^ (-(3 / 2))`, where
`C = Nat.largeSchroderAsympConst` and `λ = Nat.largeSchroderGrowthRate`. -/
theorem isEquivalent_largeSchroder :
    (fun n : ℕ ↦ (largeSchroder n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ largeSchroderAsympConst * largeSchroderGrowthRate ^ n *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hshift := isEquivalent_largeSchroder_pred.comp_tendsto (tendsto_add_atTop_nat 1)
  have hrpow :
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    apply isEquivalent_of_tendsto_one
    have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    have hlim : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / (n : ℝ)) ^ (-(3 / 2 : ℝ))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using hcont.tendsto.comp hbase
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Pi.div_apply, ← Real.div_rpow (by positivity) hn_pos.le]
    congr 1
    push_cast
    field_simp [hn_pos.ne']
  have hpre :
      (fun n : ℕ ↦ (largeSchroderAsympConst / largeSchroderGrowthRate) *
          largeSchroderGrowthRate ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ~[atTop]
        (fun n : ℕ ↦ largeSchroderAsympConst * largeSchroderGrowthRate ^ n *
          (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have hmul := (IsEquivalent.refl (u := fun n : ℕ ↦
        largeSchroderAsympConst * largeSchroderGrowthRate ^ n)).mul hrpow
    refine hmul.congr_left (Eventually.of_forall fun n ↦ ?_)
    simp only [Pi.mul_apply, pow_add, pow_one]
    have hlam : largeSchroderGrowthRate ≠ 0 := largeSchroderGrowthRate_pos.ne'
    field_simp [hlam]
  exact (hshift.congr_left (Eventually.of_forall fun n ↦ by simp)).trans hpre

/-- **Ratio limit for large Schröder numbers.** As `n → ∞`,
`(Nat.largeSchroder n : ℝ) / (Nat.largeSchroder (n + 1) : ℝ) → 3 - 2 * √2`. -/
theorem tendsto_largeSchroder_ratio :
    Tendsto (fun n : ℕ ↦ (largeSchroder n : ℝ) / (largeSchroder (n + 1) : ℝ))
      atTop (𝓝 (3 - 2 * Real.sqrt 2)) := by
  let v : ℕ → ℝ := fun n ↦
    largeSchroderAsympConst * largeSchroderGrowthRate ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))
  have h0 : (fun n : ℕ ↦ (largeSchroder n : ℝ)) ~[atTop] v := isEquivalent_largeSchroder
  have h1 : (fun n : ℕ ↦ (largeSchroder (n + 1) : ℝ)) ~[atTop] (fun n : ℕ ↦ v (n + 1)) :=
    h0.comp_tendsto (tendsto_add_atTop_nat 1)
  have hdiv : (fun n : ℕ ↦ (largeSchroder n : ℝ) / (largeSchroder (n + 1) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ v n / v (n + 1)) := h0.div h1
  have hrpow : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / (n : ℝ)) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    simpa [Function.comp_def] using hcont.tendsto.comp hbase
  have hv_lim : Tendsto (fun n : ℕ ↦ v n / v (n + 1)) atTop (𝓝 (3 - 2 * Real.sqrt 2)) := by
    have hmul : Tendsto (fun n : ℕ ↦
        largeSchroderGrowthRate⁻¹ * ((1 : ℝ) + 1 / (n : ℝ)) ^ (3 / 2 : ℝ))
        atTop (𝓝 (3 - 2 * Real.sqrt 2)) := by
      simpa [inv_largeSchroderGrowthRate, mul_one] using tendsto_const_nhds.mul hrpow
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hC : largeSchroderAsympConst ≠ 0 := largeSchroderAsympConst_pos.ne'
    have hlam : largeSchroderGrowthRate ≠ 0 := largeSchroderGrowthRate_pos.ne'
    have hrpow_div : (n : ℝ) ^ (-(3 / 2 : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
        ((1 : ℝ) + 1 / (n : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg (by positivity), inv_div_inv,
        ← Real.div_rpow (by positivity) hn_pos.le]
      congr 1
      push_cast
      field_simp [hn_pos.ne']
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp only [v]
    calc largeSchroderGrowthRate⁻¹ * ((1 : ℝ) + 1 / (n : ℝ)) ^ (3 / 2 : ℝ)
        = largeSchroderGrowthRate⁻¹ *
            ((n : ℝ) ^ (-(3 / 2 : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
          rw [hrpow_div]
      _ = (largeSchroderAsympConst * largeSchroderGrowthRate ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) /
            (largeSchroderAsympConst * largeSchroderGrowthRate ^ (n + 1) *
              ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
          rw [pow_add, pow_one]
          field_simp [hC, pow_ne_zero n hlam, hlam,
            (Real.rpow_pos_of_pos hn_pos _).ne', (Real.rpow_pos_of_pos hn1_pos _).ne']
  have hconst : (fun n : ℕ ↦ v n / v (n + 1)) ~[atTop] (fun _ : ℕ ↦ 3 - 2 * Real.sqrt 2) :=
    (Asymptotics.isEquivalent_const_iff_tendsto schroderSingRadius_pos.ne').mpr hv_lim
  exact (Asymptotics.isEquivalent_const_iff_tendsto schroderSingRadius_pos.ne').mp
    (hdiv.trans hconst)

/-- **Root limit for large Schröder numbers.** As `n → ∞`,
`(Nat.largeSchroder n : ℝ) ^ (1 / (n : ℝ)) → Nat.largeSchroderGrowthRate`. -/
theorem tendsto_rpow_largeSchroder :
    Tendsto (fun n : ℕ ↦ (largeSchroder n : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 largeSchroderGrowthRate) := by
  let v : ℕ → ℝ := fun n ↦
    largeSchroderAsympConst * largeSchroderGrowthRate ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hv_ne : ∀ᶠ n : ℕ in atTop, v n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact mul_ne_zero (mul_ne_zero largeSchroderAsympConst_pos.ne'
      (pow_ne_zero n largeSchroderGrowthRate_pos.ne')) (Real.rpow_pos_of_pos hn_pos _).ne'
  have hratio : Tendsto (fun n : ℕ ↦ (largeSchroder n : ℝ) / v n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hv_ne).mp isEquivalent_largeSchroder
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log ((largeSchroder n : ℝ) / v n))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hterm1 : Tendsto (fun n : ℕ ↦ Real.log ((largeSchroder n : ℝ) / v n) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa using hlog_ratio.div_atTop tendsto_natCast_atTop_atTop
  have hterm2 : Tendsto (fun n : ℕ ↦ Real.log largeSchroderAsympConst / (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hterm3 : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
    have hln := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul hln
  have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log (largeSchroder n : ℝ) / (n : ℝ))
      atTop (𝓝 (Real.log largeSchroderGrowthRate)) := by
    have hsum : Tendsto (fun n : ℕ ↦
        Real.log largeSchroderGrowthRate +
          Real.log ((largeSchroder n : ℝ) / v n) / (n : ℝ) +
          Real.log largeSchroderAsympConst / (n : ℝ) -
          (3 / 2 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 (Real.log largeSchroderGrowthRate)) := by
      simpa using ((tendsto_const_nhds.add hterm1).add hterm2).sub hterm3
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hu_pos : (0 : ℝ) < (largeSchroder n : ℝ) := Nat.cast_pos.mpr (largeSchroder_pos n)
    have hC_pos : 0 < largeSchroderAsympConst := largeSchroderAsympConst_pos
    have hlam_pos : 0 < largeSchroderGrowthRate := largeSchroderGrowthRate_pos
    have hv_pos : 0 < v n := mul_pos (mul_pos hC_pos (pow_pos hlam_pos n))
      (Real.rpow_pos_of_pos hn_pos _)
    have hlog_v : Real.log (v n) =
        Real.log largeSchroderAsympConst + (n : ℝ) * Real.log largeSchroderGrowthRate -
          (3 / 2 : ℝ) * Real.log (n : ℝ) := by
      dsimp only [v]
      rw [Real.log_mul (mul_pos hC_pos (pow_pos hlam_pos n)).ne'
          (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_mul hC_pos.ne' (pow_pos hlam_pos n).ne',
        Real.log_pow, Real.log_rpow hn_pos]
      ring
    rw [Real.log_div hu_pos.ne' hv_pos.ne', hlog_v]
    field_simp [hn_pos.ne']
    ring
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (largeSchroder n : ℝ) / (n : ℝ)))
      atTop (𝓝 largeSchroderGrowthRate) := by
    simpa [Function.comp_def, Real.exp_log largeSchroderGrowthRate_pos] using
      Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
  refine hexp_lim.congr' ?_
  filter_upwards with n
  have hu_pos : (0 : ℝ) < (largeSchroder n : ℝ) := Nat.cast_pos.mpr (largeSchroder_pos n)
  rw [Real.rpow_def_of_pos hu_pos, mul_one_div]

end Nat
