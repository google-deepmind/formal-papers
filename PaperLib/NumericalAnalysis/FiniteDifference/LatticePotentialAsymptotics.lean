/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.LatticePotentialFourier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Push
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Logarithmic Asymptotics of the Two-Dimensional Lattice Potential Kernel

On `ℤ × ℤ`, the Fourier potential kernel `latticePotentialKernel` of the five-point discrete
negative Laplacian grows logarithmically at infinity with asymptotic slope `(2π)⁻¹`: there exists
a real constant `C₀` such that `latticePotentialKernel p - (2π)⁻¹ log √(p.1² + p.2²) → C₀` along
`Filter.cofinite` (McCrea and Whipple 1940; Stöhr 1950; Duffin 1953; Spitzer 1976).

## Main definitions

* `PaperLib.NumericalAnalysis.latticeLogModel`: the radial logarithmic grid model
  `L(p) = (2π)⁻¹ log √(p.1 ^ 2 + p.2 ^ 2)` (`0` at `(0, 0)`).
* `PaperLib.NumericalAnalysis.latticeLogDefect`: the five-point logarithmic truncation defect
  `r(p) = δ_{p, (0, 0)} + 4 L(p) - ∑_{|q - p|₁ = 1} L(q)`.

## Main results

* `PaperLib.NumericalAnalysis.abs_latticeLogDefect_le`: quartic decay
  `|latticeLogDefect p| ≤ 96 / (π * (p.1 ^ 2 + p.2 ^ 2) ^ 2)` for `max |p.1| |p.2| ≥ 2`.
* `PaperLib.NumericalAnalysis.summable_latticeLogDefect`,
  `PaperLib.NumericalAnalysis.summable_manhattan_mul_latticeLogDefect`: summability of
  `latticeLogDefect` and its first `ℓ¹` moment `(|p.1| + |p.2|) * |latticeLogDefect p|`.
* `PaperLib.NumericalAnalysis.tsum_latticeLogDefect_eq_zero`: exact vanishing total mass
  `∑' p, latticeLogDefect p = 0`.
* `PaperLib.NumericalAnalysis.exists_tendsto_latticePotentialKernel_sub_log`: Duffin's logarithmic
  asymptotic expansion `∃ C₀ : ℝ, Tendsto (fun p ↦ A(p) - L(p)) cofinite (𝓝 C₀)`.

## References

* W. H. McCrea and F. J. W. Whipple, *Random paths in two and three dimensions*, Proc. Roy. Soc.
  Edinburgh **60** (1940), 281–298.
* A. Stöhr, *Über einige lineare partielle Differenzengleichungen mit konstanten Koeffizienten III*,
  Math. Nachr. **3** (1950), 330–357.
* R. J. Duffin, *Discrete potential theory*, Duke Math. J. **20** (1953), 233–251.
* F. Spitzer, *Principles of Random Walk*, 2nd ed., Springer, 1976, ISBN 978-0-387-95154-6.
* Akif Ibragimov, Ernest Zakirov, Ilya Indrupskiy, Daniil Anikeev, *Fundamentals in Peaceman
  Model for Well-Block radius For Non-Linear Flows Near Well*, arXiv:2203.10140 (2022) (source
  licensed under CC BY 4.0).

## Tags

lattice potential kernel, discrete Green's function, logarithmic asymptotics, discrete Liouville
theorem
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Real

namespace PaperLib.NumericalAnalysis

/-! ### 1. Logarithmic Grid Model and Quartic Truncation Defect -/

/-- Radial logarithmic grid model `L(p) = (2π)⁻¹ log √(p.1 ^ 2 + p.2 ^ 2)` (`0` at `(0, 0)`). -/
@[expose]
def latticeLogModel (p : ℤ × ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.log (Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))

/-- Five-point truncation defect `r(p) = δ_{p, (0, 0)} + 4 L(p) - ∑_{|q - p|₁ = 1} L(q)`. -/
@[expose]
def latticeLogDefect (p : ℤ × ℤ) : ℝ :=
  (if p = (0, 0) then 1 else 0) + 4 * latticeLogModel p -
    (latticeLogModel (p.1 + 1, p.2) + latticeLogModel (p.1 - 1, p.2) +
      latticeLogModel (p.1, p.2 + 1) + latticeLogModel (p.1, p.2 - 1))

private lemma latticeLogModel_eq_quarter_log {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    latticeLogModel p = (4 * Real.pi)⁻¹ * Real.log ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
  have hr_pos : 0 < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    by_contra hle
    have h1 : (p.1 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
    have h2 : (p.2 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
    exact hp (Prod.ext (Int.cast_eq_zero.mp h1) (Int.cast_eq_zero.mp h2))
  rw [latticeLogModel, Real.log_sqrt hr_pos.le]
  ring

private lemma latticeLogModel_neg_fst (a b : ℤ) :
    latticeLogModel (-a, b) = latticeLogModel (a, b) := by
  simp [latticeLogModel]

private lemma latticeLogModel_neg_snd (a b : ℤ) :
    latticeLogModel (a, -b) = latticeLogModel (a, b) := by
  simp [latticeLogModel]

private lemma latticeLogModel_swap (a b : ℤ) :
    latticeLogModel (b, a) = latticeLogModel (a, b) := by
  simp [latticeLogModel, add_comm]

private lemma abs_log_one_add_sub_cubic_le {u : ℝ} (hu : -3 / 4 ≤ u) :
    |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| ≤ u ^ 4 := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hderiv : ∀ t : ℝ, 0 < 1 + t → HasDerivAt ψ (-t ^ 3 / (1 + t)) t := fun t ht ↦ by
    have hlog : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log ht.ne'
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
      have h2 := (hasDerivAt_pow 2 t).div_const 2
      have h3 := (hasDerivAt_pow 3 t).div_const 3
      convert (h1.sub h2).add h3 using 1
      ring
    convert hlog.sub hpoly using 1
    have hne : 1 + t ≠ 0 := ht.ne'
    field_simp
    ring
  rcases le_or_gt 0 u with hu0 | hu_neg
  · have hftc : (∫ t in (0 : ℝ)..u, -t ^ 3 / (1 + t)) = ψ u - ψ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
      · rw [uIcc_of_le hu0] at ht
        exact hderiv t (by linarith [ht.1])
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu0]
        intro t ht
        exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith [ht.1])).continuousWithinAt
    rw [hψ0, sub_zero] at hftc
    have hpt : ∀ t ∈ Ioc (0 : ℝ) u, ‖-t ^ 3 / (1 + t)‖ ≤ t ^ 3 := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (pow_nonneg ht.1.le 3),
        abs_of_pos (by linarith [ht.1])]
      exact div_le_self (pow_nonneg ht.1.le 3) (by linarith [ht.1])
    have hint_pow : (∫ t in (0 : ℝ)..u, t ^ 3) = u ^ 4 / 4 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) u, HasDerivAt (fun s ↦ s ^ 4 / 4) (t ^ 3) t := fun t _ ↦ by
        convert (hasDerivAt_pow 4 t).div_const 4 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    have hn := intervalIntegral.norm_integral_le_of_norm_le hu0
      (Eventually.of_forall hpt) (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    rw [hftc, Real.norm_eq_abs, hint_pow] at hn
    have hu4 : 0 ≤ u ^ 4 := by positivity
    exact hn.trans (by linarith)
  · have hftc : (∫ t in u..(0 : ℝ), -t ^ 3 / (1 + t)) = ψ 0 - ψ u := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
      · rw [uIcc_of_le hu_neg.le] at ht
        exact hderiv t (by linarith [ht.1])
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu_neg.le]
        intro t ht
        exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith [ht.1])).continuousWithinAt
    rw [hψ0, zero_sub] at hftc
    have hpt : ∀ t ∈ Ioc u (0 : ℝ), ‖-t ^ 3 / (1 + t)‖ ≤ 4 * (-t ^ 3) := fun t ht ↦ by
      have ht_nn : 0 ≤ -t ^ 3 := by
        have : t ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) ht.2
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg ht_nn, abs_of_pos (by linarith [ht.1])]
      rw [div_le_iff₀ (by linarith [ht.1])]
      nlinarith [ht.1]
    have hint_pow : (∫ t in u..(0 : ℝ), 4 * (-t ^ 3)) = u ^ 4 := by
      have hd : ∀ t ∈ uIcc u (0 : ℝ), HasDerivAt (fun s ↦ -s ^ 4) (4 * (-t ^ 3)) t :=
        fun t _ ↦ by
          convert (hasDerivAt_pow 4 t).neg using 1
          ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    have hn := intervalIntegral.norm_integral_le_of_norm_le hu_neg.le
      (Eventually.of_forall hpt) (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    rw [hftc, Real.norm_eq_abs, abs_neg, hint_pow] at hn
    exact hn

private lemma abs_defect_sum_le_aux {r2 l₁ l₂ l₃ l₄ p₁ p₂ p₃ p₄ : ℝ} (hr2 : 4 ≤ r2)
    (hp_sum : p₁ + p₂ + p₃ + p₄ = 6 / r2 ^ 2 + 4 / (3 * r2 ^ 3))
    (hb1 : |l₁ - p₁| ≤ 81 / r2 ^ 2) (hb2 : |l₂ - p₂| ≤ 81 / r2 ^ 2)
    (hb3 : |l₃ - p₃| ≤ 81 / r2 ^ 2) (hb4 : |l₄ - p₄| ≤ 81 / r2 ^ 2) :
    |l₁ + l₂ + l₃ + l₄| ≤ 384 / r2 ^ 2 := by
  have hr2_pos : 0 < r2 := by linarith
  have h43 : 4 / (3 * r2 ^ 3) ≤ 1 / r2 ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg r2]
  have hp_abs : |p₁ + p₂ + p₃ + p₄| ≤ 7 / r2 ^ 2 := by
    rw [hp_sum, abs_of_pos (by positivity)]
    calc 6 / r2 ^ 2 + 4 / (3 * r2 ^ 3)
        ≤ 6 / r2 ^ 2 + 1 / r2 ^ 2 := add_le_add le_rfl h43
      _ = 7 / r2 ^ 2 := by ring
  have hdecomp : l₁ + l₂ + l₃ + l₄ =
      ((l₁ - p₁) + (l₂ - p₂)) + ((l₃ - p₃) + (l₄ - p₄)) + (p₁ + p₂ + p₃ + p₄) := by ring
  rw [hdecomp]
  calc |((l₁ - p₁) + (l₂ - p₂)) + ((l₃ - p₃) + (l₄ - p₄)) + (p₁ + p₂ + p₃ + p₄)|
      ≤ ((|l₁ - p₁| + |l₂ - p₂|) + (|l₃ - p₃| + |l₄ - p₄|)) + |p₁ + p₂ + p₃ + p₄| :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))) le_rfl)
    _ ≤ ((81 / r2 ^ 2 + 81 / r2 ^ 2) + (81 / r2 ^ 2 + 81 / r2 ^ 2)) + 7 / r2 ^ 2 :=
        add_le_add (add_le_add (add_le_add hb1 hb2) (add_le_add hb3 hb4)) hp_abs
    _ = 331 / r2 ^ 2 := by ring
    _ ≤ 384 / r2 ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r2)

/-- Quartic decay of `latticeLogDefect`: for `max |p.1| |p.2| ≥ 2`,
`|latticeLogDefect p| ≤ 96 / (π * (p.1 ^ 2 + p.2 ^ 2) ^ 2)`. -/
theorem abs_latticeLogDefect_le {p : ℤ × ℤ} (hp : 2 ≤ max |p.1| |p.2|) :
    |latticeLogDefect p| ≤ 96 / (Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
  set a : ℝ := (p.1 : ℝ)
  set b : ℝ := (p.2 : ℝ)
  set r2 : ℝ := a ^ 2 + b ^ 2
  have hmax_cases : 2 ≤ |p.1| ∨ 2 ≤ |p.2| := by
    rcases le_total |p.1| |p.2| with h12 | h21
    · right; rwa [max_eq_right h12] at hp
    · left; rwa [max_eq_left h21] at hp
  have hr2_ge4 : 4 ≤ r2 := by
    rcases hmax_cases with ha2 | hb2
    · have ha_r : (2 : ℝ) ≤ |a| := by dsimp [a]; exact_mod_cast ha2
      have : (4 : ℝ) ≤ a ^ 2 := by rw [← sq_abs a]; nlinarith
      dsimp [r2]; linarith [sq_nonneg b]
    · have hb_r : (2 : ℝ) ≤ |b| := by dsimp [b]; exact_mod_cast hb2
      have : (4 : ℝ) ≤ b ^ 2 := by rw [← sq_abs b]; nlinarith
      dsimp [r2]; linarith [sq_nonneg a]
  have hr2_pos : 0 < r2 := by linarith
  have hp_ne : p ≠ (0, 0) := by rintro rfl; simp at hp
  have hnbr_ge : ∀ (s₁ s₂ : ℤ), |s₁| + |s₂| = 1 →
      r2 ≤ 4 * (((p.1 + s₁ : ℤ) : ℝ) ^ 2 + ((p.2 + s₂ : ℤ) : ℝ) ^ 2) := by
    intro s₁ s₂ hs
    have hsc : ((s₁ = 1 ∨ s₁ = -1) ∧ s₂ = 0) ∨ (s₁ = 0 ∧ (s₂ = 1 ∨ s₂ = -1)) := by
      have h1 : 0 ≤ |s₁| := abs_nonneg s₁
      have h2 : 0 ≤ |s₂| := abs_nonneg s₂
      by_cases h0 : s₁ = 0
      · subst h0; simp only [abs_zero, zero_add] at hs
        exact Or.inr ⟨rfl, (abs_eq (by norm_num)).mp hs⟩
      · have hs1 : |s₁| = 1 := by have := abs_ne_zero.mpr h0; omega
        exact Or.inl ⟨(abs_eq (by norm_num)).mp hs1, abs_eq_zero.mp (by omega)⟩
    rcases hmax_cases with ha2 | hb2
    · have ha_r : (2 : ℝ) ≤ |a| := by dsimp [a]; exact_mod_cast ha2
      have ha_sq : 0 ≤ 3 * a ^ 2 - 8 * |a| + 4 := by nlinarith [sq_abs a]
      rcases hsc with ⟨hs1 | hs1, hs2⟩ | ⟨hs1, hs2 | hs2⟩ <;> subst hs1 hs2 <;> push_cast
      · dsimp [a, b, r2]; nlinarith [le_abs_self a, sq_nonneg b]
      · dsimp [a, b, r2]; nlinarith [neg_le_abs a, sq_nonneg b]
      · dsimp [a, b, r2]; nlinarith [sq_nonneg (b + 1), sq_nonneg b, hr2_ge4]
      · dsimp [a, b, r2]; nlinarith [sq_nonneg (b - 1), sq_nonneg b, hr2_ge4]
    · have hb_r : (2 : ℝ) ≤ |b| := by dsimp [b]; exact_mod_cast hb2
      have hb_sq : 0 ≤ 3 * b ^ 2 - 8 * |b| + 4 := by nlinarith [sq_abs b]
      rcases hsc with ⟨hs1 | hs1, hs2⟩ | ⟨hs1, hs2 | hs2⟩ <;> subst hs1 hs2 <;> push_cast
      · dsimp [a, b, r2]; nlinarith [sq_nonneg (a + 1), sq_nonneg a, hr2_ge4]
      · dsimp [a, b, r2]; nlinarith [sq_nonneg (a - 1), sq_nonneg a, hr2_ge4]
      · dsimp [a, b, r2]; nlinarith [le_abs_self b, sq_nonneg a]
      · dsimp [a, b, r2]; nlinarith [neg_le_abs b, sq_nonneg a]
  have hne1 : (p.1 + 1, p.2) ≠ (0, 0) := by
    intro h0; have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    have hp1 : p.1 = -1 := by dsimp at h1; omega
    dsimp at h2; rw [hp1, h2] at hp; norm_num at hp
  have hne2 : (p.1 - 1, p.2) ≠ (0, 0) := by
    intro h0; have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    have hp1 : p.1 = 1 := by dsimp at h1; omega
    dsimp at h2; rw [hp1, h2] at hp; norm_num at hp
  have hne3 : (p.1, p.2 + 1) ≠ (0, 0) := by
    intro h0; have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    have hp2 : p.2 = -1 := by dsimp at h2; omega
    dsimp at h1; rw [h1, hp2] at hp; norm_num at hp
  have hne4 : (p.1, p.2 - 1) ≠ (0, 0) := by
    intro h0; have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    have hp2 : p.2 = 1 := by dsimp at h2; omega
    dsimp at h1; rw [h1, hp2] at hp; norm_num at hp
  set u₁ : ℝ := (2 * a + 1) / r2
  set u₂ : ℝ := (-2 * a + 1) / r2
  set u₃ : ℝ := (2 * b + 1) / r2
  set u₄ : ℝ := (-2 * b + 1) / r2
  have hu₁_one : 1 + u₁ = (((p.1 + 1 : ℤ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / r2 := by
    rw [eq_div_iff hr2_pos.ne']; dsimp only [u₁]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hr2_pos.ne']; dsimp only [r2, a, b]; push_cast; ring
  have hu₂_one : 1 + u₂ = (((p.1 - 1 : ℤ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / r2 := by
    rw [eq_div_iff hr2_pos.ne']; dsimp only [u₂]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hr2_pos.ne']; dsimp only [r2, a, b]; push_cast; ring
  have hu₃_one : 1 + u₃ = ((p.1 : ℝ) ^ 2 + ((p.2 + 1 : ℤ) : ℝ) ^ 2) / r2 := by
    rw [eq_div_iff hr2_pos.ne']; dsimp only [u₃]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hr2_pos.ne']; dsimp only [r2, a, b]; push_cast; ring
  have hu₄_one : 1 + u₄ = ((p.1 : ℝ) ^ 2 + ((p.2 - 1 : ℤ) : ℝ) ^ 2) / r2 := by
    rw [eq_div_iff hr2_pos.ne']; dsimp only [u₄]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hr2_pos.ne']; dsimp only [r2, a, b]; push_cast; ring
  have hu₁_ge : -3 / 4 ≤ u₁ := by
    have hdiv : 1 / 4 ≤ 1 + u₁ := by
      rw [hu₁_one, div_le_div_iff₀ four_pos hr2_pos]
      have h := hnbr_ge 1 0 (by norm_num); push_cast at h ⊢; linarith
    linarith
  have hu₂_ge : -3 / 4 ≤ u₂ := by
    have hdiv : 1 / 4 ≤ 1 + u₂ := by
      rw [hu₂_one, div_le_div_iff₀ four_pos hr2_pos]
      have h := hnbr_ge (-1) 0 (by norm_num)
      have hc : ((p.1 + -1 : ℤ) : ℝ) = ((p.1 - 1 : ℤ) : ℝ) := by push_cast; ring
      rw [hc] at h; push_cast at h ⊢; linarith
    linarith
  have hu₃_ge : -3 / 4 ≤ u₃ := by
    have hdiv : 1 / 4 ≤ 1 + u₃ := by
      rw [hu₃_one, div_le_div_iff₀ four_pos hr2_pos]
      have h := hnbr_ge 0 1 (by norm_num); push_cast at h ⊢; linarith
    linarith
  have hu₄_ge : -3 / 4 ≤ u₄ := by
    have hdiv : 1 / 4 ≤ 1 + u₄ := by
      rw [hu₄_one, div_le_div_iff₀ four_pos hr2_pos]
      have h := hnbr_ge 0 (-1) (by norm_num)
      have hc : ((p.2 + -1 : ℤ) : ℝ) = ((p.2 - 1 : ℤ) : ℝ) := by push_cast; ring
      rw [hc] at h; push_cast at h ⊢; linarith
    linarith
  have hdef_eq : latticeLogDefect p =
      -(4 * Real.pi)⁻¹ *
        (Real.log (1 + u₁) + Real.log (1 + u₂) + Real.log (1 + u₃) + Real.log (1 + u₄)) := by
    rw [latticeLogDefect]; simp only [hp_ne, ↓reduceIte, zero_add]
    rw [latticeLogModel_eq_quarter_log hp_ne, latticeLogModel_eq_quarter_log hne1,
      latticeLogModel_eq_quarter_log hne2, latticeLogModel_eq_quarter_log hne3,
      latticeLogModel_eq_quarter_log hne4]
    have hl1 : Real.log (((p.1 + 1 : ℤ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) =
        Real.log r2 + Real.log (1 + u₁) := by
      have : ((p.1 + 1 : ℤ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = r2 * (1 + u₁) := by
        rw [hu₁_one]; exact (mul_div_cancel₀ _ hr2_pos.ne').symm
      rw [this, Real.log_mul hr2_pos.ne' (by linarith)]
    have hl2 : Real.log (((p.1 - 1 : ℤ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) =
        Real.log r2 + Real.log (1 + u₂) := by
      have : ((p.1 - 1 : ℤ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = r2 * (1 + u₂) := by
        rw [hu₂_one]; exact (mul_div_cancel₀ _ hr2_pos.ne').symm
      rw [this, Real.log_mul hr2_pos.ne' (by linarith)]
    have hl3 : Real.log ((p.1 : ℝ) ^ 2 + ((p.2 + 1 : ℤ) : ℝ) ^ 2) =
        Real.log r2 + Real.log (1 + u₃) := by
      have : (p.1 : ℝ) ^ 2 + ((p.2 + 1 : ℤ) : ℝ) ^ 2 = r2 * (1 + u₃) := by
        rw [hu₃_one]; exact (mul_div_cancel₀ _ hr2_pos.ne').symm
      rw [this, Real.log_mul hr2_pos.ne' (by linarith)]
    have hl4 : Real.log ((p.1 : ℝ) ^ 2 + ((p.2 - 1 : ℤ) : ℝ) ^ 2) =
        Real.log r2 + Real.log (1 + u₄) := by
      have : (p.1 : ℝ) ^ 2 + ((p.2 - 1 : ℤ) : ℝ) ^ 2 = r2 * (1 + u₄) := by
        rw [hu₄_one]; exact (mul_div_cancel₀ _ hr2_pos.ne').symm
      rw [this, Real.log_mul hr2_pos.ne' (by linarith)]
    rw [hl1, hl2, hl3, hl4]; dsimp [r2, a, b]; ring
  let P : ℝ → ℝ := fun u ↦ u - u ^ 2 / 2 + u ^ 3 / 3
  have hpoly_sum : P u₁ + P u₂ + P u₃ + P u₄ = 6 / r2 ^ 2 + 4 / (3 * r2 ^ 3) := by
    have hmul : (3 * r2 ^ 3) * (P u₁ + P u₂ + P u₃ + P u₄) =
        (3 * r2 ^ 3) * (6 / r2 ^ 2 + 4 / (3 * r2 ^ 3)) := by
      have hr_ne : r2 ≠ 0 := hr2_pos.ne'
      have expP : ∀ x : ℝ, (3 * r2 ^ 3) * P (x / r2) =
          3 * r2 ^ 2 * x - (3 / 2) * r2 * x ^ 2 + x ^ 3 := fun x ↦ by
        dsimp only [P]; field_simp
      have hrhs : (3 * r2 ^ 3) * (6 / r2 ^ 2 + 4 / (3 * r2 ^ 3)) = 18 * r2 + 4 := by
        field_simp; ring
      rw [mul_add, mul_add, mul_add, expP, expP, expP, expP, hrhs]
      dsimp only [r2, a, b]; ring
    exact mul_left_cancel₀ (mul_ne_zero three_ne_zero (pow_ne_zero 3 hr2_pos.ne')) hmul
  have hu_pow4 : ∀ c d : ℝ, 4 ≤ c ^ 2 + d ^ 2 →
      ((2 * c + 1) / (c ^ 2 + d ^ 2)) ^ 4 ≤ 81 / (c ^ 2 + d ^ 2) ^ 2 := by
    intro c d hcd
    have hpos : 0 < c ^ 2 + d ^ 2 := lt_of_lt_of_le four_pos hcd
    have hnum_le : (2 * c + 1) ^ 2 ≤ 9 * (c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (2 * c - 1), sq_nonneg d]
    have hsq_le : ((2 * c + 1) / (c ^ 2 + d ^ 2)) ^ 2 ≤ 9 / (c ^ 2 + d ^ 2) := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]; nlinarith
    calc ((2 * c + 1) / (c ^ 2 + d ^ 2)) ^ 4
        = (((2 * c + 1) / (c ^ 2 + d ^ 2)) ^ 2) ^ 2 := by ring
      _ ≤ (9 / (c ^ 2 + d ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hsq_le 2
      _ = 81 / (c ^ 2 + d ^ 2) ^ 2 := by rw [div_pow]; norm_num
  have hu₁_4 : u₁ ^ 4 ≤ 81 / r2 ^ 2 := hu_pow4 a b hr2_ge4
  have hu₂_4 : u₂ ^ 4 ≤ 81 / r2 ^ 2 := by
    have e2 : (-a) ^ 2 + b ^ 2 = r2 := by dsimp only [r2]; ring
    have e1 : (2 * -a + 1) / ((-a) ^ 2 + b ^ 2) = u₂ := by dsimp only [u₂, r2]; ring
    have h := hu_pow4 (-a) b (by rw [e2]; exact hr2_ge4); rwa [e1, e2] at h
  have hu₃_4 : u₃ ^ 4 ≤ 81 / r2 ^ 2 := by
    have e2 : b ^ 2 + a ^ 2 = r2 := by dsimp only [r2]; ring
    have e1 : (2 * b + 1) / (b ^ 2 + a ^ 2) = u₃ := by dsimp only [u₃, r2]; ring
    have h := hu_pow4 b a (by rw [e2]; exact hr2_ge4); rwa [e1, e2] at h
  have hu₄_4 : u₄ ^ 4 ≤ 81 / r2 ^ 2 := by
    have e2 : (-b) ^ 2 + a ^ 2 = r2 := by dsimp only [r2]; ring
    have e1 : (2 * -b + 1) / ((-b) ^ 2 + a ^ 2) = u₄ := by dsimp only [u₄, r2]; ring
    have h := hu_pow4 (-b) a (by rw [e2]; exact hr2_ge4); rwa [e1, e2] at h
  have hb1 : |Real.log (1 + u₁) - P u₁| ≤ 81 / r2 ^ 2 :=
    (abs_log_one_add_sub_cubic_le hu₁_ge).trans hu₁_4
  have hb2 : |Real.log (1 + u₂) - P u₂| ≤ 81 / r2 ^ 2 :=
    (abs_log_one_add_sub_cubic_le hu₂_ge).trans hu₂_4
  have hb3 : |Real.log (1 + u₃) - P u₃| ≤ 81 / r2 ^ 2 :=
    (abs_log_one_add_sub_cubic_le hu₃_ge).trans hu₃_4
  have hb4 : |Real.log (1 + u₄) - P u₄| ≤ 81 / r2 ^ 2 :=
    (abs_log_one_add_sub_cubic_le hu₄_ge).trans hu₄_4
  have hsum_log := abs_defect_sum_le_aux hr2_ge4 hpoly_sum hb1 hb2 hb3 hb4
  have h4pi : 0 < (4 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos four_pos Real.pi_pos)
  rw [hdef_eq, abs_mul, abs_neg, abs_of_pos h4pi]
  calc (4 * Real.pi)⁻¹ *
        |Real.log (1 + u₁) + Real.log (1 + u₂) + Real.log (1 + u₃) + Real.log (1 + u₄)|
      ≤ (4 * Real.pi)⁻¹ * (384 / r2 ^ 2) := mul_le_mul_of_nonneg_left hsum_log h4pi.le
    _ = 96 / (Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hr_ne : r2 ≠ 0 := hr2_pos.ne'
        have heq : (4 * Real.pi)⁻¹ * (384 / r2 ^ 2) = 96 / (Real.pi * r2 ^ 2) := by field_simp; ring
        exact heq

/-! ### 2. Chebyshev Shells, Moment Summability, and Vanishing Total Mass -/

private def gridSquare (k : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k

private lemma mem_gridSquare {k : ℕ} {p : ℤ × ℤ} :
    p ∈ gridSquare k ↔ |p.1| ≤ (k : ℤ) ∧ |p.2| ≤ (k : ℤ) := by
  simp [gridSquare, abs_le]

private lemma gridSquare_subset {j k : ℕ} (h : j ≤ k) : gridSquare j ⊆ gridSquare k := by
  intro p hp
  rw [mem_gridSquare] at hp ⊢
  exact ⟨hp.1.trans (by exact_mod_cast h), hp.2.trans (by exact_mod_cast h)⟩

private lemma card_gridSquare (k : ℕ) : (gridSquare k).card = (2 * k + 1) ^ 2 := by
  have hIcc : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
    rw [Int.card_Icc]
    omega
  rw [gridSquare, Finset.card_product, hIcc, sq]

private lemma card_gridShell {k : ℕ} (hk : 1 ≤ k) :
    (gridSquare k \ gridSquare (k - 1)).card = 8 * k := by
  have hdisj : Disjoint (gridSquare (k - 1)) (gridSquare k \ gridSquare (k - 1)) :=
    disjoint_sdiff_self_right
  have hunion : gridSquare (k - 1) ∪ (gridSquare k \ gridSquare (k - 1)) = gridSquare k :=
    Finset.union_sdiff_of_subset (gridSquare_subset (Nat.sub_le k 1))
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_gridSquare, card_gridSquare] at hcard
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  nlinarith

/-- Summability of the first `ℓ¹` moment `(|p.1| + |p.2|) * |latticeLogDefect p|` over `ℤ × ℤ`. -/
theorem summable_manhattan_mul_latticeLogDefect :
    Summable (fun p : ℤ × ℤ ↦ ((|p.1| : ℝ) + (|p.2| : ℝ)) * |latticeLogDefect p|) := by
  let w : ℤ × ℤ → ℝ := fun p ↦ ((|p.1| : ℝ) + (|p.2| : ℝ)) * |latticeLogDefect p|
  have hw_nn : ∀ p, 0 ≤ w p := fun p ↦
    mul_nonneg (add_nonneg (by positivity) (by positivity)) (abs_nonneg _)
  let B₁ : ℝ := ∑ p ∈ gridSquare 1, w p
  have hshell_le : ∀ m : ℕ,
      ∑ p ∈ gridSquare (m + 1), w p ≤
        B₁ + (1536 / Real.pi) * (1 - 1 / ((m + 1 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp [B₁]
    | succ m ih =>
      set k : ℕ := m + 2
      have hk2 : 2 ≤ k := by omega
      have hk1 : 1 ≤ k := by omega
      have hsub_eq : k - 1 = m + 1 := by omega
      have hdisj : Disjoint (gridSquare (m + 1)) (gridSquare k \ gridSquare (m + 1)) :=
        disjoint_sdiff_self_right
      have hunion : gridSquare (m + 1) ∪ (gridSquare k \ gridSquare (m + 1)) = gridSquare k :=
        Finset.union_sdiff_of_subset (gridSquare_subset (by omega))
      have hsum_split : ∑ p ∈ gridSquare k, w p =
          (∑ p ∈ gridSquare (m + 1), w p) + ∑ p ∈ gridSquare k \ gridSquare (m + 1), w p := by
        calc ∑ p ∈ gridSquare k, w p
            = ∑ p ∈ gridSquare (m + 1) ∪ (gridSquare k \ gridSquare (m + 1)), w p := by
                rw [hunion]
          _ = (∑ p ∈ gridSquare (m + 1), w p) +
                ∑ p ∈ gridSquare k \ gridSquare (m + 1), w p := Finset.sum_union hdisj
      have hterm_le : ∀ p ∈ gridSquare k \ gridSquare (m + 1),
          w p ≤ 192 / (Real.pi * (k : ℝ) ^ 3) := by
        intro p hp
        have hp_in : p ∈ gridSquare k := (Finset.mem_sdiff.mp hp).1
        have hp_out : p ∉ gridSquare (m + 1) := (Finset.mem_sdiff.mp hp).2
        rw [mem_gridSquare] at hp_in hp_out
        have hmax_k : max |p.1| |p.2| = (k : ℤ) := by
          apply le_antisymm (max_le hp_in.1 hp_in.2)
          by_contra hlt
          push Not at hlt
          have h1 : |p.1| < (k : ℤ) := (le_max_left _ _).trans_lt hlt
          have h2 : |p.2| < (k : ℤ) := (le_max_right _ _).trans_lt hlt
          exact hp_out ⟨by omega, by omega⟩
        have hmax_ge2 : 2 ≤ max |p.1| |p.2| := by rw [hmax_k]; exact_mod_cast hk2
        have hr_ge : (k : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
          rcases le_total |p.1| |p.2| with h12 | h21
          · rw [max_eq_right h12] at hmax_k
            have hp2_abs : |(p.2 : ℝ)| = (k : ℝ) := by exact_mod_cast hmax_k
            have hp2_sq : (p.2 : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
              rw [← sq_abs (p.2 : ℝ), hp2_abs]
            linarith [sq_nonneg (p.1 : ℝ)]
          · rw [max_eq_left h21] at hmax_k
            have hp1_abs : |(p.1 : ℝ)| = (k : ℝ) := by exact_mod_cast hmax_k
            have hp1_sq : (p.1 : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
              rw [← sq_abs (p.1 : ℝ), hp1_abs]
            linarith [sq_nonneg (p.2 : ℝ)]
        have hman_le : (|p.1| : ℝ) + (|p.2| : ℝ) ≤ 2 * (k : ℝ) := by
          have h1 : (|p.1| : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp_in.1
          have h2 : (|p.2| : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp_in.2
          linarith
        have hdef := abs_latticeLogDefect_le hmax_ge2
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hdef_k : |latticeLogDefect p| ≤ 96 / (Real.pi * (k : ℝ) ^ 4) := by
          refine hdef.trans ?_
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have hsq2 : ((k : ℝ) ^ 2) ^ 2 ≤ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hr_ge 2
          calc Real.pi * (k : ℝ) ^ 4 = Real.pi * ((k : ℝ) ^ 2) ^ 2 := by ring
            _ ≤ Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq2 Real.pi_pos.le
        calc w p = ((|p.1| : ℝ) + (|p.2| : ℝ)) * |latticeLogDefect p| := rfl
          _ ≤ (2 * (k : ℝ)) * (96 / (Real.pi * (k : ℝ) ^ 4)) :=
              mul_le_mul hman_le hdef_k (abs_nonneg _) (by positivity)
          _ = 192 / (Real.pi * (k : ℝ) ^ 3) := by
              have : Real.pi ≠ 0 := Real.pi_ne_zero
              have : (k : ℝ) ≠ 0 := hk_pos.ne'
              field_simp; ring
      have hcard_eq : (gridSquare k \ gridSquare (m + 1)).card = 8 * k := by
        rw [← hsub_eq]; exact card_gridShell hk1
      have hshell_sum : ∑ p ∈ gridSquare k \ gridSquare (m + 1), w p ≤
          (1536 / Real.pi) * (1 / ((m + 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        have h1 := Finset.sum_le_card_nsmul (gridSquare k \ gridSquare (m + 1)) w
          (192 / (Real.pi * (k : ℝ) ^ 3)) hterm_le
        rw [hcard_eq, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h1
        refine h1.trans ?_
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hkm : ((m + 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by dsimp [k]; push_cast; ring
        have htele : 1 / (k : ℝ) ^ 2 ≤ 1 / ((m + 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
          have hrhs : 1 / ((m + 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
              1 / (((m + 1 : ℕ) : ℝ) * (k : ℝ)) := by
            field_simp
            linarith
          rw [hrhs]
          exact one_div_le_one_div_of_le (mul_pos hm_pos hk_pos) (by nlinarith)
        calc 8 * (k : ℝ) * (192 / (Real.pi * (k : ℝ) ^ 3))
            = (1536 / Real.pi) * (1 / (k : ℝ) ^ 2) := by
                have : Real.pi ≠ 0 := Real.pi_ne_zero
                field_simp; ring
          _ ≤ (1536 / Real.pi) * (1 / ((m + 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_left htele (by positivity)
      rw [hsum_split]
      linarith
  refine summable_of_sum_le hw_nn (c := B₁ + 1536 / Real.pi) fun s ↦ ?_
  let M : ℕ := s.sup fun p ↦ max p.1.natAbs p.2.natAbs
  have hs_sub : s ⊆ gridSquare (M + 1) := by
    intro p hp
    rw [mem_gridSquare]
    have hsup : max p.1.natAbs p.2.natAbs ≤ M :=
      Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp
    have h1 : p.1.natAbs ≤ M + 1 := ((le_max_left _ _).trans hsup).trans (Nat.le_succ M)
    have h2 : p.2.natAbs ≤ M + 1 := ((le_max_right _ _).trans hsup).trans (Nat.le_succ M)
    exact ⟨by exact_mod_cast (Int.abs_eq_natAbs p.1 ▸ Int.ofNat_le.mpr h1),
      by exact_mod_cast (Int.abs_eq_natAbs p.2 ▸ Int.ofNat_le.mpr h2)⟩
  calc ∑ p ∈ s, w p
      ≤ ∑ p ∈ gridSquare (M + 1), w p :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun p _ _ ↦ hw_nn p)
    _ ≤ B₁ + (1536 / Real.pi) * (1 - 1 / ((M + 1 : ℕ) : ℝ)) := hshell_le M
    _ ≤ B₁ + 1536 / Real.pi := by
        have hpos : 0 ≤ (1536 / Real.pi) * (1 / ((M + 1 : ℕ) : ℝ)) := by positivity
        linarith

/-- Summability of `latticeLogDefect` over `ℤ × ℤ`. -/
theorem summable_latticeLogDefect : Summable latticeLogDefect := by
  refine Summable.of_norm ?_
  have hmom := summable_manhattan_mul_latticeLogDefect
  let C_tot : ℝ := |latticeLogDefect (0, 0)| +
    ∑' p : ℤ × ℤ, ((|p.1| : ℝ) + (|p.2| : ℝ)) * |latticeLogDefect p|
  refine summable_of_sum_le (fun p ↦ norm_nonneg _) (c := C_tot) fun s ↦ ?_
  have hpt : ∀ p : ℤ × ℤ, ‖latticeLogDefect p‖ ≤
      (if p = (0, 0) then |latticeLogDefect (0, 0)| else 0) +
        ((|p.1| : ℝ) + (|p.2| : ℝ)) * |latticeLogDefect p| := fun p ↦ by
    rw [Real.norm_eq_abs]
    by_cases hp0 : p = (0, 0)
    · subst hp0; simp
    · simp only [hp0, ↓reduceIte, zero_add]
      have hge1 : 1 ≤ |p.1| + |p.2| := by
        by_contra hlt
        have hnn1 : 0 ≤ |p.1| := abs_nonneg p.1
        have hnn2 : 0 ≤ |p.2| := abs_nonneg p.2
        have h1 : p.1 = 0 := abs_eq_zero.mp (by omega)
        have h2 : p.2 = 0 := abs_eq_zero.mp (by omega)
        exact hp0 (Prod.ext h1 h2)
      have hge1_r : (1 : ℝ) ≤ (|p.1| : ℝ) + (|p.2| : ℝ) := by exact_mod_cast hge1
      nlinarith [abs_nonneg (latticeLogDefect p)]
  calc ∑ p ∈ s, ‖latticeLogDefect p‖
      ≤ ∑ p ∈ s, ((if p = (0, 0) then |latticeLogDefect (0, 0)| else 0) +
          ((|p.1| : ℝ) + (|p.2| : ℝ)) * |latticeLogDefect p|) :=
        Finset.sum_le_sum fun p _ ↦ hpt p
    _ = (∑ p ∈ s, if p = (0, 0) then |latticeLogDefect (0, 0)| else 0) +
          ∑ p ∈ s, ((|p.1| : ℝ) + (|p.2| : ℝ)) * |latticeLogDefect p| :=
        Finset.sum_add_distrib
    _ ≤ |latticeLogDefect (0, 0)| +
          ∑' p : ℤ × ℤ, ((|p.1| : ℝ) + (|p.2| : ℝ)) * |latticeLogDefect p| := by
        refine add_le_add ?_ (hmom.sum_le_tsum s fun p _ ↦ by positivity)
        by_cases h0 : (0, 0) ∈ s
        · simp [h0]
        · simp [h0]

private lemma sum_Icc_second_diff (g : ℤ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (2 * g i - g (i + 1) - g (i - 1))) =
      (g (-(N : ℤ)) - g (-(N : ℤ) - 1)) + (g (N : ℤ) - g ((N : ℤ) + 1)) := by
  induction N with
  | zero =>
    simp
    ring
  | succ n ih =>
    have hsplit1 : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ))
          (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hnot1 : -((n + 1 : ℕ) : ℤ) ∉
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      push_cast; omega
    have hnot2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]; push_cast; omega
    rw [hsplit1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
    have ha1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
    have ha2 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    have ha3 : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have ha4 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [ha1, ha2, ha3, ha4]
    ring

private lemma log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  refine ⟨?_, ?_⟩
  · let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) u, HasDerivAt φ (t ^ 2 / (1 + t)) t := fun t ht ↦ by
      rw [uIcc_of_le hu] at ht
      have ht_pos : 0 < 1 + t := by linarith [ht.1]
      have hlog : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
        ((hasDerivAt_id t).const_add 1).log ht_pos.ne'
      have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
        convert (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      convert hlog.sub hpoly using 1
      have : 1 + t ≠ 0 := ht_pos.ne'
      field_simp; ring
    have hint : IntervalIntegrable (fun t ↦ t ^ 2 / (1 + t)) volume 0 u := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hu]
      intro t ht
      exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith [ht.1])).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..u, t ^ 2 / (1 + t) :=
      intervalIntegral.integral_nonneg hu fun t ht ↦
        div_nonneg (sq_nonneg t) (by linarith [ht.1])
    rw [hftc, hφ0, sub_zero] at hnn
    dsimp [φ] at hnn
    linarith
  · have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith

private lemma abs_sum_riemann_arctan_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)) - Real.pi / 2| ≤
      2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  -- Step 1: Sandwich `∑_{k=0}^{N-1} N/(N²+(k+1)²) ≤ π/4 ≤ ∑_{k=0}^{N-1} N/(N²+k²)`.
  have hstep : ∀ k : ℕ,
      (N : ℝ) / ((N : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.arctan (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - Real.arctan ((k : ℝ) / (N : ℝ)) ∧
      Real.arctan (((k + 1 : ℕ) / (N : ℝ) : ℝ)) - Real.arctan ((k : ℝ) / (N : ℝ)) ≤
        (N : ℝ) / ((N : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
    intro k
    let a : ℝ := (k : ℝ) / (N : ℝ)
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have hab : a ≤ b := by
      dsimp [a, b]; gcongr; exact_mod_cast Nat.le_succ k
    have ha_nn : 0 ≤ a := by dsimp [a]; positivity
    have hcont_inv : Continuous (fun t : ℝ ↦ 1 / (1 + t ^ 2)) :=
      continuous_const.div (by fun_prop) (fun _ ↦ by positivity)
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) volume a b :=
      hcont_inv.intervalIntegrable _ _
    have hftc : (∫ t in a..b, 1 / (1 + t ^ 2)) = Real.arctan b - Real.arctan a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_arctan t) hint_inv
    have hlo := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (μ := volume)) hint_inv
      fun t ht ↦ by
        have ht_le : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (ha_nn.trans ht.1) ht.2 2
        exact one_div_le_one_div_of_le (by positivity) (by linarith : 1 + t ^ 2 ≤ 1 + b ^ 2)
    have hhi := intervalIntegral.integral_mono_on hab hint_inv
      (intervalIntegrable_const (μ := volume))
      fun t ht ↦ by
        have ha_le : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha_nn ht.1 2
        exact one_div_le_one_div_of_le (by positivity) (by linarith : 1 + a ^ 2 ≤ 1 + t ^ 2)
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    have hb_ba : b - a = 1 / (N : ℝ) := by dsimp [a, b]; push_cast; field_simp; ring
    have h1 : (b - a) * (1 / (1 + b ^ 2)) = (N : ℝ) / ((N : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [hb_ba]; dsimp [b]; field_simp
    have h2 : (b - a) * (1 / (1 + a ^ 2)) = (N : ℝ) / ((N : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
      rw [hb_ba]; dsimp [a]; field_simp
    rw [h1] at hlo
    rw [h2] at hhi
    exact ⟨hlo, hhi⟩
  have htele : (∑ k ∈ Finset.range N,
      (Real.arctan (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - Real.arctan ((k : ℝ) / (N : ℝ)))) =
      Real.pi / 4 := by
    rw [Finset.sum_range_sub (fun k ↦ Real.arctan ((k : ℝ) / (N : ℝ))) N,
      div_self hN_ne, Nat.cast_zero, zero_div, Real.arctan_one, Real.arctan_zero, sub_zero]
  have hsum_lo : ∑ k ∈ Finset.range N, (N : ℝ) / ((N : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      Real.pi / 4 := by
    rw [← htele]
    exact Finset.sum_le_sum fun k _ ↦ (hstep k).1
  have hsum_hi : Real.pi / 4 ≤ ∑ k ∈ Finset.range N, (N : ℝ) / ((N : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
    rw [← htele]
    exact Finset.sum_le_sum fun k _ ↦ (hstep k).2
  -- Relate `∑_{k=0}^{N-1} N/(N²+k²)` and `∑_{k=0}^{N-1} N/(N²+(k+1)²)`:
  have hshift_diff :
      (∑ k ∈ Finset.range N, (N : ℝ) / ((N : ℝ) ^ 2 + (k : ℝ) ^ 2)) -
        (∑ k ∈ Finset.range N, (N : ℝ) / ((N : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2)) =
      (1 / 2 : ℝ) * (1 / (N : ℝ)) := by
    have h1 := Finset.sum_range_sub
      (fun k : ℕ ↦ (N : ℝ) / ((N : ℝ) ^ 2 + (k : ℝ) ^ 2)) N
    have h0 : (N : ℝ) / ((N : ℝ) ^ 2 + ((0 : ℕ) : ℝ) ^ 2) = 1 / (N : ℝ) := by
      field_simp; ring
    have hN' : (N : ℝ) / ((N : ℝ) ^ 2 + (N : ℝ) ^ 2) = (1 / 2 : ℝ) * (1 / (N : ℝ)) := by
      field_simp; ring
    linarith [Finset.sum_sub_distrib (s := Finset.range N)
      (f := fun k : ℕ ↦ (N : ℝ) / ((N : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2))
      (g := fun k : ℕ ↦ (N : ℝ) / ((N : ℝ) ^ 2 + (k : ℝ) ^ 2))]
  -- Relate `∑_{j=-N}^N N/(N²+j²)` to `1/N + 2 * ∑_{k=0}^{N-1} N/(N²+(k+1)²)`:
  have hsym_sum :
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)) =
      1 / (N : ℝ) +
        2 * ∑ k ∈ Finset.range N, (N : ℝ) / ((N : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have haux : ∀ m : ℕ,
        (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)) =
        1 / (N : ℝ) +
          2 * ∑ k ∈ Finset.range m, (N : ℝ) / ((N : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero,
          Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        field_simp; ring
      | succ m ih =>
        have hsp : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
            insert (-((m + 1 : ℕ) : ℤ))
              (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
        have hn1 : -((m + 1 : ℕ) : ℤ) ∉
            insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
        have hn2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
          simp only [Finset.mem_Icc]; push_cast; omega
        rw [hsp, Finset.sum_insert hn1, Finset.sum_insert hn2, ih, Finset.sum_range_succ]
        push_cast
        ring
    exact haux N
  have h2N : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
  have h1N_nn : 0 ≤ 1 / (N : ℝ) := by positivity
  rw [hsym_sum, h2N, abs_le]
  constructor <;> linarith

/-- **Zero total mass** of `latticeLogDefect` over `ℤ × ℤ`: `∑' p, latticeLogDefect p = 0`. -/
theorem tsum_latticeLogDefect_eq_zero : (∑' p : ℤ × ℤ, latticeLogDefect p) = 0 := by
  -- Step 1: Partial sums on `gridSquare N` converge to `∑' p, latticeLogDefect p`.
  have hconv_tsum : Tendsto (fun N : ℕ ↦ ∑ p ∈ gridSquare N, latticeLogDefect p)
      atTop (𝓝 (∑' p : ℤ × ℤ, latticeLogDefect p)) := by
    have hhas : HasSum latticeLogDefect (∑' p : ℤ × ℤ, latticeLogDefect p) :=
      summable_latticeLogDefect.hasSum
    refine hhas.comp (tendsto_atTop_atTop.mpr fun s ↦ ?_)
    let M : ℕ := s.sup fun p ↦ max p.1.natAbs p.2.natAbs
    refine ⟨M, fun N hN p hp ↦ ?_⟩
    rw [mem_gridSquare]
    have hsup : max p.1.natAbs p.2.natAbs ≤ N :=
      (Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp).trans hN
    have h1 : p.1.natAbs ≤ N := (le_max_left _ _).trans hsup
    have h2 : p.2.natAbs ≤ N := (le_max_right _ _).trans hsup
    exact ⟨by exact_mod_cast (Int.abs_eq_natAbs p.1 ▸ Int.ofNat_le.mpr h1),
      by exact_mod_cast (Int.abs_eq_natAbs p.2 ▸ Int.ofNat_le.mpr h2)⟩
  -- Step 2: Explicit bound `|∑_{p ∈ gridSquare N} latticeLogDefect p| ≤ 20 / N` for `N ≥ 1`.
  have hsq_est : ∀ N : ℕ, 1 ≤ N →
      |∑ p ∈ gridSquare N, latticeLogDefect p| ≤ 20 / (N : ℝ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have h0_mem : ((0 : ℤ), (0 : ℤ)) ∈ gridSquare N := by simp [mem_gridSquare]
    have htele_sq : ∑ p ∈ gridSquare N, latticeLogDefect p =
        1 + 4 * ∑ j ∈ S, (latticeLogModel ((N : ℤ), j) - latticeLogModel ((N : ℤ) + 1, j)) := by
      have hdecomp : ∀ p : ℤ × ℤ, latticeLogDefect p =
          (if p = (0, 0) then 1 else 0) +
            (2 * latticeLogModel (p.1, p.2) - latticeLogModel (p.1 + 1, p.2) -
              latticeLogModel (p.1 - 1, p.2)) +
            (2 * latticeLogModel (p.1, p.2) - latticeLogModel (p.1, p.2 + 1) -
              latticeLogModel (p.1, p.2 - 1)) := fun p ↦ by
        unfold latticeLogDefect; ring
      simp_rw [hdecomp, Finset.sum_add_distrib]
      have hdelta : (∑ p ∈ gridSquare N, if p = ((0 : ℤ), (0 : ℤ)) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_ite_eq' (gridSquare N) ((0 : ℤ), (0 : ℤ))]; simp [h0_mem]
      have hrow : (∑ p ∈ gridSquare N,
            (2 * latticeLogModel (p.1, p.2) - latticeLogModel (p.1 + 1, p.2) -
              latticeLogModel (p.1 - 1, p.2))) =
          2 * ∑ j ∈ S, (latticeLogModel ((N : ℤ), j) - latticeLogModel ((N : ℤ) + 1, j)) := by
        rw [gridSquare, Finset.sum_product_right]
        have hin : ∀ j : ℤ,
            (∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (2 * latticeLogModel (i, j) - latticeLogModel (i + 1, j) -
                latticeLogModel (i - 1, j))) =
            2 * (latticeLogModel ((N : ℤ), j) - latticeLogModel ((N : ℤ) + 1, j)) := fun j ↦ by
          rw [sum_Icc_second_diff (fun i ↦ latticeLogModel (i, j)) N]
          have hs1 : latticeLogModel (-(N : ℤ), j) = latticeLogModel ((N : ℤ), j) :=
            latticeLogModel_neg_fst (N : ℤ) j
          have hs2 : latticeLogModel (-(N : ℤ) - 1, j) = latticeLogModel ((N : ℤ) + 1, j) := by
            have : -(N : ℤ) - 1 = -((N : ℤ) + 1) := by ring
            rw [this, latticeLogModel_neg_fst ((N : ℤ) + 1) j]
          rw [hs1, hs2]; ring
        simp_rw [hin, ← Finset.mul_sum]; rfl
      have hcol : (∑ p ∈ gridSquare N,
            (2 * latticeLogModel (p.1, p.2) - latticeLogModel (p.1, p.2 + 1) -
              latticeLogModel (p.1, p.2 - 1))) =
          2 * ∑ i ∈ S, (latticeLogModel ((N : ℤ), i) - latticeLogModel ((N : ℤ) + 1, i)) := by
        rw [gridSquare, Finset.sum_product]
        have hin : ∀ i : ℤ,
            (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (2 * latticeLogModel (i, j) - latticeLogModel (i, j + 1) -
                latticeLogModel (i, j - 1))) =
            2 * (latticeLogModel ((N : ℤ), i) - latticeLogModel ((N : ℤ) + 1, i)) := fun i ↦ by
          rw [sum_Icc_second_diff (fun j ↦ latticeLogModel (i, j)) N]
          have hs1 : latticeLogModel (i, -(N : ℤ)) = latticeLogModel ((N : ℤ), i) := by
            rw [latticeLogModel_neg_snd i (N : ℤ), latticeLogModel_swap (N : ℤ) i]
          have hs2 : latticeLogModel (i, -(N : ℤ) - 1) = latticeLogModel ((N : ℤ) + 1, i) := by
            have : -(N : ℤ) - 1 = -((N : ℤ) + 1) := by ring
            rw [this, latticeLogModel_neg_snd i ((N : ℤ) + 1),
              latticeLogModel_swap ((N : ℤ) + 1) i]
          have hs3 : latticeLogModel (i, (N : ℤ)) = latticeLogModel ((N : ℤ), i) :=
            latticeLogModel_swap (N : ℤ) i
          have hs4 : latticeLogModel (i, (N : ℤ) + 1) = latticeLogModel ((N : ℤ) + 1, i) :=
            latticeLogModel_swap ((N : ℤ) + 1) i
          rw [hs1, hs2, hs3, hs4]; ring
        simp_rw [hin, ← Finset.mul_sum]; rfl
      rw [hdelta, hrow, hcol]
      ring
    rw [htele_sq]
    let u_fn : ℤ → ℝ := fun j ↦ (2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)
    have hlog_edge : ∀ j : ℤ,
        4 * (latticeLogModel ((N : ℤ), j) - latticeLogModel ((N : ℤ) + 1, j)) =
          -Real.pi⁻¹ * Real.log (1 + u_fn j) := fun j ↦ by
      have hne1 : ((N : ℤ), j) ≠ (0, 0) := by
        intro h0; have : (N : ℤ) = 0 := congrArg Prod.fst h0; omega
      have hne2 : ((N : ℤ) + 1, j) ≠ (0, 0) := by
        intro h0; have : (N : ℤ) + 1 = 0 := congrArg Prod.fst h0; omega
      rw [latticeLogModel_eq_quarter_log hne1, latticeLogModel_eq_quarter_log hne2]
      have hd1 : 0 < (N : ℝ) ^ 2 + (j : ℝ) ^ 2 := by positivity
      have heq_r : (((N : ℤ) + 1 : ℤ) : ℝ) ^ 2 + (j : ℝ) ^ 2 =
          ((N : ℝ) ^ 2 + (j : ℝ) ^ 2) * (1 + u_fn j) := by
        dsimp only [u_fn]
        rw [mul_add, mul_one, mul_div_cancel₀ _ hd1.ne']
        push_cast; ring
      have hu_pos : 0 < 1 + u_fn j := by dsimp [u_fn]; positivity
      have hcast_N : ((N : ℤ) : ℝ) = (N : ℝ) := Int.cast_natCast N
      rw [hcast_N, heq_r, Real.log_mul hd1.ne' hu_pos.ne']
      have hpi_inv : (4 * Real.pi)⁻¹ = (1 / 4 : ℝ) * Real.pi⁻¹ := by
        rw [mul_inv]; ring
      rw [hpi_inv]; ring
    have hsum_edge :
        1 + 4 * ∑ j ∈ S, (latticeLogModel ((N : ℤ), j) - latticeLogModel ((N : ℤ) + 1, j)) =
        1 - Real.pi⁻¹ * ∑ j ∈ S, Real.log (1 + u_fn j) := by
      rw [Finset.mul_sum]
      simp_rw [hlog_edge, ← Finset.mul_sum]
      ring
    rw [hsum_edge]
    have hcard_S : (S.card : ℝ) = 2 * (N : ℝ) + 1 := by
      have : S.card = 2 * N + 1 := by dsimp [S]; rw [Int.card_Icc]; omega
      rw [this]; push_cast; ring
    have hu_nn : ∀ j : ℤ, 0 ≤ u_fn j := fun j ↦ by dsimp [u_fn]; positivity
    have hu_hi : ∀ j : ℤ, u_fn j ≤ 3 / (N : ℝ) := fun j ↦ by
      dsimp [u_fn]
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith [sq_nonneg (j : ℝ)]
    have hlog_sub_u : |∑ j ∈ S, (Real.log (1 + u_fn j) - u_fn j)| ≤ 27 / (2 * (N : ℝ)) := by
      have hpt : ∀ j ∈ S, |Real.log (1 + u_fn j) - u_fn j| ≤ 9 / (2 * (N : ℝ) ^ 2) :=
        fun j _ ↦ by
          obtain ⟨hlo, hhi⟩ := log_one_add_bounds (hu_nn j)
          have h1 : |Real.log (1 + u_fn j) - u_fn j| ≤ (u_fn j) ^ 2 / 2 :=
            abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (u_fn j)]⟩
          have h2 : (u_fn j) ^ 2 ≤ (3 / (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (hu_nn j) (hu_hi j) 2
          calc |Real.log (1 + u_fn j) - u_fn j| ≤ (u_fn j) ^ 2 / 2 := h1
            _ ≤ (3 / (N : ℝ)) ^ 2 / 2 := by linarith
            _ = 9 / (2 * (N : ℝ) ^ 2) := by ring
      calc |∑ j ∈ S, (Real.log (1 + u_fn j) - u_fn j)|
          ≤ ∑ j ∈ S, |Real.log (1 + u_fn j) - u_fn j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ S.card • (9 / (2 * (N : ℝ) ^ 2)) := Finset.sum_le_card_nsmul S _ _ hpt
        _ = (2 * (N : ℝ) + 1) * (9 / (2 * (N : ℝ) ^ 2)) := by rw [nsmul_eq_mul, hcard_S]
        _ ≤ (3 * (N : ℝ)) * (9 / (2 * (N : ℝ) ^ 2)) := by gcongr; linarith
        _ = 27 / (2 * (N : ℝ)) := by field_simp; norm_num
    have hu_sub_main :
        |(∑ j ∈ S, u_fn j) - 2 * ∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)| ≤
          3 / (N : ℝ) := by
      have hrew : (∑ j ∈ S, u_fn j) - 2 * ∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2) =
          ∑ j ∈ S, 1 / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [u_fn]; ring
      rw [hrew, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity)]
      have hpt : ∀ j ∈ S, 1 / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2) ≤ 1 / (N : ℝ) ^ 2 := fun j _ ↦
        one_div_le_one_div_of_le (by positivity) (by linarith [sq_nonneg (j : ℝ)])
      calc ∑ j ∈ S, 1 / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)
          ≤ S.card • (1 / (N : ℝ) ^ 2) := Finset.sum_le_card_nsmul S _ _ hpt
        _ = (2 * (N : ℝ) + 1) * (1 / (N : ℝ) ^ 2) := by rw [nsmul_eq_mul, hcard_S]
        _ ≤ (3 * (N : ℝ)) * (1 / (N : ℝ) ^ 2) := by gcongr; linarith
        _ = 3 / (N : ℝ) := by field_simp
    have harc := abs_sum_riemann_arctan_le hN
    have hsum_pi : |(∑ j ∈ S, Real.log (1 + u_fn j)) - Real.pi| ≤ 41 / (2 * (N : ℝ)) := by
      have h1 : (∑ j ∈ S, Real.log (1 + u_fn j)) - Real.pi =
          (∑ j ∈ S, (Real.log (1 + u_fn j) - u_fn j)) +
            ((∑ j ∈ S, u_fn j) - 2 * ∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)) +
            2 * ((∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)) - Real.pi / 2) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [h1]
      have htri :
          |(∑ j ∈ S, (Real.log (1 + u_fn j) - u_fn j)) +
              ((∑ j ∈ S, u_fn j) - 2 * ∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)) +
              2 * ((∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)) - Real.pi / 2)| ≤
            |∑ j ∈ S, (Real.log (1 + u_fn j) - u_fn j)| +
              |(∑ j ∈ S, u_fn j) - 2 * ∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)| +
              2 * |(∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)) - Real.pi / 2| := by
        have ha := abs_add_le
          ((∑ j ∈ S, (Real.log (1 + u_fn j) - u_fn j)) +
            ((∑ j ∈ S, u_fn j) - 2 * ∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)))
          (2 * ((∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2)) - Real.pi / 2))
        have hb := abs_add_le
          (∑ j ∈ S, (Real.log (1 + u_fn j) - u_fn j))
          ((∑ j ∈ S, u_fn j) - 2 * ∑ j ∈ S, (N : ℝ) / ((N : ℝ) ^ 2 + (j : ℝ) ^ 2))
        rw [abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos] at ha
        linarith
      have hrhs_eq : 27 / (2 * (N : ℝ)) + 3 / (N : ℝ) + 2 * (2 / (N : ℝ)) =
          41 / (2 * (N : ℝ)) := by field_simp; ring
      linarith
    have hid : 1 - Real.pi⁻¹ * ∑ j ∈ S, Real.log (1 + u_fn j) =
        -Real.pi⁻¹ * ((∑ j ∈ S, Real.log (1 + u_fn j)) - Real.pi) := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp; ring
    rw [hid, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    have hpi_gt2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    calc Real.pi⁻¹ * |(∑ j ∈ S, Real.log (1 + u_fn j)) - Real.pi|
        ≤ Real.pi⁻¹ * (41 / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_pi (inv_nonneg.mpr Real.pi_pos.le)
      _ ≤ (1 / 2 : ℝ) * (41 / (2 * (N : ℝ))) := by
          gcongr
          rw [← one_div]
          exact one_div_le_one_div_of_le two_pos hpi_gt2
      _ ≤ 20 / (N : ℝ) := by
          rw [show (1 / 2 : ℝ) * (41 / (2 * (N : ℝ))) = (41 / 4) / (N : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le
  -- Step 3: Squeeze to `0` as `N → ∞`.
  have hconv_zero : Tendsto (fun N : ℕ ↦ ∑ p ∈ gridSquare N, latticeLogDefect p)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let N₀ : ℕ := max 1 (⌈20 / ε⌉₊ + 1)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hN_gt : 20 / ε < (N : ℝ) := by
      have h2 : ⌈20 / ε⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
      calc 20 / ε ≤ (⌈20 / ε⌉₊ : ℝ) := Nat.le_ceil _
        _ < ((⌈20 / ε⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (N : ℝ) := by exact_mod_cast h2
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    rw [Real.dist_eq, sub_zero]
    exact (hsq_est N hN1).trans_lt
      ((div_lt_iff₀ hN_pos).mpr (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hN_gt))
  exact tendsto_nhds_unique hconv_tsum hconv_zero

/-! ### 3. Defect Potential, Discrete Liouville Theorem, and Duffin's Asymptotic Formula -/

private lemma tendsto_cofinite_add_const (e : ℤ × ℤ) :
    Tendsto (fun p : ℤ × ℤ ↦ p + e) cofinite cofinite :=
  (add_left_injective e).tendsto_cofinite

private lemma tendsto_latticePotentialKernel_sub_shift (q : ℤ × ℤ) :
    Tendsto (fun p : ℤ × ℤ ↦ latticePotentialKernel p - latticePotentialKernel (p - q))
      cofinite (𝓝 0) := by
  have hstep_x : ∀ a : ℤ,
      Tendsto (fun p : ℤ × ℤ ↦ latticePotentialKernel (p.1 + a, p.2) - latticePotentialKernel p)
        cofinite (𝓝 0) := by
    have hnat : ∀ n : ℕ,
        Tendsto (fun p : ℤ × ℤ ↦
          latticePotentialKernel (p.1 + (n : ℤ), p.2) - latticePotentialKernel p)
          cofinite (𝓝 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hsh := tendsto_latticePotentialKernel_add_fst_sub.comp
          (tendsto_cofinite_add_const ((n : ℤ), 0))
        have hsum := hsh.add ih
        rw [add_zero] at hsum
        refine hsum.congr fun p ↦ ?_
        dsimp only [Function.comp]
        have hp_sh : p + ((n : ℤ), (0 : ℤ)) = (p.1 + (n : ℤ), p.2) := by ext <;> simp
        have heq : p.1 + ((n + 1 : ℕ) : ℤ) = p.1 + (n : ℤ) + 1 := by push_cast; ring
        rw [hp_sh, heq]; dsimp only; ring
    intro a
    rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
    · exact hnat n
    · have hcomp := ((hnat n).comp (tendsto_cofinite_add_const (-(n : ℤ), 0))).neg
      rw [neg_zero] at hcomp
      refine hcomp.congr fun p ↦ ?_
      dsimp only [Function.comp]
      have hp_sh : p + (-(n : ℤ), (0 : ℤ)) = (p.1 + -(n : ℤ), p.2) := by ext <;> simp
      have h1 : p.1 + -(n : ℤ) + (n : ℤ) = p.1 := by ring
      rw [hp_sh]; dsimp only; rw [h1]; ring
  have hstep_y : ∀ b : ℤ,
      Tendsto (fun p : ℤ × ℤ ↦ latticePotentialKernel (p.1, p.2 + b) - latticePotentialKernel p)
        cofinite (𝓝 0) := by
    intro b
    have hcomp := (hstep_x b).comp (Equiv.prodComm ℤ ℤ).injective.tendsto_cofinite
    refine hcomp.congr fun p ↦ ?_
    dsimp only [Function.comp, Equiv.prodComm, Equiv.coe_fn_mk]
    have hsw : p.swap = (p.2, p.1) := rfl
    rw [hsw]; dsimp only
    rw [latticePotentialKernel_swap (p.1, p.2 + b), latticePotentialKernel_swap p]
  have hx := (hstep_x (-q.1)).neg
  have hy := ((hstep_y (-q.2)).comp (tendsto_cofinite_add_const (-q.1, 0))).neg
  have hcomb := hx.add hy
  rw [neg_zero, add_zero] at hcomb
  refine hcomb.congr fun p ↦ ?_
  dsimp only [Function.comp]
  have hp_sh : p + (-q.1, (0 : ℤ)) = (p.1 + -q.1, p.2) := by ext <;> simp
  have h1 : p - q = (p.1 + -q.1, p.2 + -q.2) := by ext <;> simp [sub_eq_add_neg]
  rw [hp_sh, h1]; dsimp only; ring

private lemma tendsto_latticeLogModel_add_fst_sub :
    Tendsto (fun p : ℤ × ℤ ↦ latticeLogModel (p.1 + 1, p.2) - latticeLogModel p)
      cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let N : ℕ := max 2 (⌈3 / (Real.pi * ε)⌉₊ + 1)
  have hmem_cof : ((gridSquare N : Set (ℤ × ℤ)))ᶜ ∈ cofinite :=
    Filter.mem_cofinite.mpr (by rw [compl_compl]; exact (gridSquare N).finite_toSet)
  refine Filter.mem_of_superset hmem_cof fun p hp ↦ ?_
  rw [Set.mem_compl_iff, Finset.mem_coe, mem_gridSquare] at hp
  have hmax_gt : (N : ℤ) < max |p.1| |p.2| := by
    by_contra hle; push Not at hle
    exact hp ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  have hmax_ge2 : 2 ≤ max |p.1| |p.2| := by
    have : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast (le_max_left 2 _)
    omega
  set r2 : ℝ := (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2
  have hr2_ge : (N : ℝ) ^ 2 ≤ r2 := by
    rcases le_total |p.1| |p.2| with h12 | h21
    · rw [max_eq_right h12] at hmax_gt
      have hp2 : (N : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast hmax_gt.le
      have : (N : ℝ) ^ 2 ≤ (p.2 : ℝ) ^ 2 := by rw [← sq_abs (p.2 : ℝ)]; gcongr
      dsimp [r2]; linarith [sq_nonneg (p.1 : ℝ)]
    · rw [max_eq_left h21] at hmax_gt
      have hp1 : (N : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast hmax_gt.le
      have : (N : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 := by rw [← sq_abs (p.1 : ℝ)]; gcongr
      dsimp [r2]; linarith [sq_nonneg (p.2 : ℝ)]
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 2 _)
  have hr2_ge4 : 4 ≤ r2 := by nlinarith
  have hp_ne : p ≠ (0, 0) := by rintro rfl; simp at hmax_ge2
  have hp1_ne : (p.1 + 1, p.2) ≠ (0, 0) := by
    intro h0
    have ha : p.1 = -1 := by have := congrArg Prod.fst h0; omega
    have hb : p.2 = 0 := congrArg Prod.snd h0
    rw [ha, hb] at hmax_ge2; norm_num at hmax_ge2
  let u : ℝ := (2 * (p.1 : ℝ) + 1) / r2
  have hr2_pos : 0 < r2 := by linarith
  have hu_eq : 1 + u = (((p.1 + 1 : ℤ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / r2 := by
    rw [eq_div_iff hr2_pos.ne']; dsimp only [u]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hr2_pos.ne']; dsimp only [r2]; push_cast; ring
  have hu_abs : |u| ≤ 3 / (N : ℝ) := by
    dsimp [u]; rw [abs_div, abs_of_pos hr2_pos]
    have hnum_sq : (2 * (p.1 : ℝ) + 1) ^ 2 ≤ 9 * r2 := by
      dsimp [r2]; nlinarith [sq_nonneg (2 * (p.1 : ℝ) - 1), sq_nonneg (p.2 : ℝ)]
    have hnum_abs : |2 * (p.1 : ℝ) + 1| ≤ 3 * Real.sqrt r2 := by
      rw [← Real.sqrt_sq_eq_abs]
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc Real.sqrt ((2 * (p.1 : ℝ) + 1) ^ 2)
          ≤ Real.sqrt (9 * r2) := Real.sqrt_le_sqrt hnum_sq
        _ = 3 * Real.sqrt r2 := by rw [Real.sqrt_mul (by norm_num), h9]
    have hsqrt_ge : (N : ℝ) ≤ Real.sqrt r2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (N : ℝ))]; exact Real.sqrt_le_sqrt hr2_ge
    calc |2 * (p.1 : ℝ) + 1| / r2
        ≤ (3 * Real.sqrt r2) / (Real.sqrt r2 * Real.sqrt r2) := by
          rw [Real.mul_self_sqrt hr2_pos.le]; exact div_le_div_of_nonneg_right hnum_abs hr2_pos.le
      _ = 3 / Real.sqrt r2 := by
          have : Real.sqrt r2 ≠ 0 := (Real.sqrt_pos.mpr hr2_pos).ne'; field_simp
      _ ≤ 3 / (N : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
  have hu_one_pos : 0 < 1 + u := by
    rw [hu_eq]; refine div_pos ?_ hr2_pos
    by_contra hle
    have hx0 : ((p.1 + 1 : ℤ) : ℝ) = 0 := by
      nlinarith [sq_nonneg ((p.1 + 1 : ℤ) : ℝ), sq_nonneg (p.2 : ℝ)]
    have hy0 : (p.2 : ℝ) = 0 := by
      nlinarith [sq_nonneg ((p.1 + 1 : ℤ) : ℝ), sq_nonneg (p.2 : ℝ)]
    exact hp1_ne (Prod.ext (Int.cast_eq_zero.mp hx0) (Int.cast_eq_zero.mp hy0))
  have hlog_le : |Real.log (1 + u)| ≤ 4 * |u| := by
    rcases le_or_gt 0 u with hu0 | huneg
    · have h1 : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
      have h2 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_one_pos]
      rw [abs_of_nonneg h1, abs_of_nonneg hu0]; linarith
    · have hu_ge_q : 1 / 4 ≤ 1 + u := by
        rw [hu_eq, div_le_div_iff₀ four_pos hr2_pos]
        rcases le_total |p.1| |p.2| with h12 | h21
        · rw [max_eq_right h12] at hmax_ge2
          have hb2 : (2 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast hmax_ge2
          have : (4 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by rw [← sq_abs (p.2 : ℝ)]; nlinarith
          push_cast; dsimp [r2]; nlinarith [sq_nonneg ((p.1 : ℝ) + 1)]
        · rw [max_eq_left h21] at hmax_ge2
          have ha2 : (2 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast hmax_ge2
          have : 0 ≤ 3 * (p.1 : ℝ) ^ 2 - 8 * |(p.1 : ℝ)| + 4 := by nlinarith [sq_abs (p.1 : ℝ)]
          push_cast; dsimp [r2]; nlinarith [neg_le_abs (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
      have hneg_log : -Real.log (1 + u) ≤ 4 * (-u) := by
        rw [← Real.log_inv]
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_one_pos)
        have h2 : (1 + u)⁻¹ - 1 = (-u) / (1 + u) := by
          have : 1 + u ≠ 0 := hu_one_pos.ne'; field_simp; ring
        rw [h2] at h1
        have h3 : (-u) / (1 + u) ≤ 4 * (-u) :=
          (div_le_iff₀ hu_one_pos).mpr (by nlinarith [hu_ge_q])
        linarith
      rw [abs_of_nonpos (Real.log_nonpos hu_one_pos.le (by linarith)), abs_of_neg huneg]
      exact hneg_log
  have hdiff_eq : latticeLogModel (p.1 + 1, p.2) - latticeLogModel p =
      (4 * Real.pi)⁻¹ * Real.log (1 + u) := by
    rw [latticeLogModel_eq_quarter_log hp1_ne, latticeLogModel_eq_quarter_log hp_ne]
    have heq_r : ((p.1 + 1 : ℤ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = r2 * (1 + u) := by
      rw [hu_eq, mul_div_cancel₀ _ hr2_pos.ne']
    rw [heq_r, Real.log_mul hr2_pos.ne' hu_one_pos.ne']; dsimp only [r2]; ring
  change dist (latticeLogModel (p.1 + 1, p.2) - latticeLogModel p) 0 < ε
  rw [Real.dist_eq, sub_zero, hdiff_eq, abs_mul, abs_of_pos (by positivity)]
  have hN_gt : 3 / (Real.pi * ε) < (N : ℝ) := by
    have h2 : ⌈3 / (Real.pi * ε)⌉₊ + 1 ≤ N := le_max_right _ _
    calc 3 / (Real.pi * ε) ≤ (⌈3 / (Real.pi * ε)⌉₊ : ℝ) := Nat.le_ceil _
      _ < ((⌈3 / (Real.pi * ε)⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ (N : ℝ) := by exact_mod_cast h2
  calc (4 * Real.pi)⁻¹ * |Real.log (1 + u)|
      ≤ (4 * Real.pi)⁻¹ * (4 * (3 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hlog_le.trans (mul_le_mul_of_nonneg_left hu_abs four_pos.le))
          (by positivity)
    _ = 3 / (Real.pi * (N : ℝ)) := by have : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
    _ < ε := (div_lt_iff₀ (by positivity)).mpr
        (by linarith [(div_lt_iff₀ (mul_pos Real.pi_pos hε)).mp hN_gt])

private lemma tendsto_latticeLogModel_add_snd_sub :
    Tendsto (fun p : ℤ × ℤ ↦ latticeLogModel (p.1, p.2 + 1) - latticeLogModel p)
      cofinite (𝓝 0) := by
  have hcomp := tendsto_latticeLogModel_add_fst_sub.comp
    (Equiv.prodComm ℤ ℤ).injective.tendsto_cofinite
  refine hcomp.congr fun p ↦ ?_
  dsimp only [Function.comp, Equiv.prodComm, Equiv.coe_fn_mk]
  have hsw : p.swap = (p.2, p.1) := rfl
  rw [hsw]; dsimp only; rw [latticeLogModel_swap p.1 (p.2 + 1), latticeLogModel_swap p.1 p.2]

private lemma finite_grid_min_principle (S : Finset (ℤ × ℤ)) {v : ℤ × ℤ → ℝ}
    (hL : ∀ p ∈ S,
      0 ≤ 4 * v p - (v (p.1 + 1, p.2) + v (p.1 - 1, p.2) + v (p.1, p.2 + 1) + v (p.1, p.2 - 1)))
    (hout : ∀ q ∉ S, 0 ≤ v q) :
    ∀ p ∈ S, 0 ≤ v p := by
  by_contra hneg
  push Not at hneg
  obtain ⟨p₀, hp₀S, hp₀_neg⟩ := hneg
  obtain ⟨m_pt, hmS, hm_min⟩ := S.exists_min_image v ⟨p₀, hp₀S⟩
  set m : ℝ := v m_pt
  have hm_neg : m < 0 := (hm_min p₀ hp₀S).trans_lt hp₀_neg
  let T : Finset (ℤ × ℤ) := S.filter fun p ↦ v p = m
  have hT_ne : T.Nonempty := ⟨m_pt, Finset.mem_filter.mpr ⟨hmS, rfl⟩⟩
  obtain ⟨p, hpT, hp_max⟩ := T.exists_max_image Prod.fst hT_ne
  have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
  have hvp : v p = m := (Finset.mem_filter.mp hpT).2
  have hall_ge : ∀ q : ℤ × ℤ, m ≤ v q := fun q ↦ by
    by_cases hqS : q ∈ S
    · exact hm_min q hqS
    · exact hm_neg.le.trans (hout q hqS)
  have hright_gt : m < v (p.1 + 1, p.2) := by
    by_cases hr : (p.1 + 1, p.2) ∈ S
    · have hnotT : (p.1 + 1, p.2) ∉ T := fun hmem ↦ by
        have := hp_max (p.1 + 1, p.2) hmem
        omega
      have hne : v (p.1 + 1, p.2) ≠ m := fun heq ↦
        hnotT (Finset.mem_filter.mpr ⟨hr, heq⟩)
      exact lt_of_le_of_ne (hm_min _ hr) (Ne.symm hne)
    · exact hm_neg.trans_le (hout _ hr)
  have hLp := hL p hpS
  linarith [hall_ge (p.1 - 1, p.2), hall_ge (p.1, p.2 + 1), hall_ge (p.1, p.2 - 1)]

private lemma discreteHarmonic_eq_zero_of_tendsto_cofinite {d : ℤ × ℤ → ℝ}
    (hd_harm : ∀ p : ℤ × ℤ,
      4 * d p - (d (p.1 + 1, p.2) + d (p.1 - 1, p.2) + d (p.1, p.2 + 1) + d (p.1, p.2 - 1)) = 0)
    (hd_zero : Tendsto d cofinite (𝓝 0)) (p₀ : ℤ × ℤ) : d p₀ = 0 := by
  have habs_le : ∀ ε > 0, |d p₀| ≤ ε := by
    intro ε hε
    have hev := (Metric.tendsto_nhds.mp hd_zero) ε hε
    have hfin : {q : ℤ × ℤ | ¬ dist (d q) 0 < ε}.Finite := Filter.mem_cofinite.mp hev
    let B : Finset (ℤ × ℤ) := hfin.toFinset
    let K : ℕ := max (max p₀.1.natAbs p₀.2.natAbs) (B.sup fun q ↦ max q.1.natAbs q.2.natAbs)
    let S : Finset (ℤ × ℤ) := gridSquare K
    have hp₀S : p₀ ∈ S := by
      rw [mem_gridSquare]
      have h1 : p₀.1.natAbs ≤ K := (le_max_left _ _).trans (le_max_left _ _)
      have h2 : p₀.2.natAbs ≤ K := (le_max_right _ _).trans (le_max_left _ _)
      exact ⟨by exact_mod_cast (Int.abs_eq_natAbs p₀.1 ▸ Int.ofNat_le.mpr h1),
        by exact_mod_cast (Int.abs_eq_natAbs p₀.2 ▸ Int.ofNat_le.mpr h2)⟩
    have hout_abs : ∀ q ∉ S, |d q| < ε := by
      intro q hqS
      have hnotB : q ∉ B := by
        intro hqB
        apply hqS
        rw [mem_gridSquare]
        have hsup : max q.1.natAbs q.2.natAbs ≤ K :=
          (Finset.le_sup (f := fun r : ℤ × ℤ ↦ max r.1.natAbs r.2.natAbs) hqB).trans
            (le_max_right _ _)
        have h1 : q.1.natAbs ≤ K := (le_max_left _ _).trans hsup
        have h2 : q.2.natAbs ≤ K := (le_max_right _ _).trans hsup
        exact ⟨by exact_mod_cast (Int.abs_eq_natAbs q.1 ▸ Int.ofNat_le.mpr h1),
          by exact_mod_cast (Int.abs_eq_natAbs q.2 ▸ Int.ofNat_le.mpr h2)⟩
      have hlt : dist (d q) 0 < ε := by
        by_contra hge
        exact hnotB (hfin.mem_toFinset.mpr hge)
      simpa [Real.dist_eq] using hlt
    have h1 : 0 ≤ ε - d p₀ :=
      finite_grid_min_principle (v := fun q ↦ ε - d q) S
        (fun p _ ↦ by linarith [hd_harm p])
        (fun q hq ↦ by linarith [(abs_lt.mp (hout_abs q hq)).2]) p₀ hp₀S
    have h2 : 0 ≤ ε + d p₀ :=
      finite_grid_min_principle (v := fun q ↦ ε + d q) S
        (fun p _ ↦ by linarith [hd_harm p])
        (fun q hq ↦ by linarith [(abs_lt.mp (hout_abs q hq)).1]) p₀ hp₀S
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h0 : |d p₀| ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by simpa using habs_le ε hε
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))

/-- **Duffin's logarithmic asymptotic expansion** of `latticePotentialKernel` on `ℤ × ℤ`:
there exists `C₀ : ℝ` such that `latticePotentialKernel p - latticeLogModel p → C₀` along
`Filter.cofinite`. -/
theorem exists_tendsto_latticePotentialKernel_sub_log :
    ∃ C₀ : ℝ,
      Tendsto
        (fun p : ℤ × ℤ ↦
          latticePotentialKernel p -
            (2 * Real.pi)⁻¹ * Real.log (Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))
        cofinite (𝓝 C₀) := by
  let f : ℤ × ℤ → ℤ × ℤ → ℝ := fun p q ↦
    (latticePotentialKernel p - latticePotentialKernel (p - q)) * latticeLogDefect q
  let maj : ℤ × ℤ → ℝ := fun q ↦
    (Real.pi ^ 2 / 8) * (((|q.1| : ℝ) + (|q.2| : ℝ)) * |latticeLogDefect q|)
  have hmaj_nn : ∀ q, 0 ≤ maj q := fun q ↦
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (abs_nonneg _))
  have hmaj_sum : Summable maj :=
    summable_manhattan_mul_latticeLogDefect.mul_left (Real.pi ^ 2 / 8)
  have hf_le : ∀ p q : ℤ × ℤ, ‖f p q‖ ≤ maj q := fun p q ↦ by
    rw [Real.norm_eq_abs]
    dsimp [f, maj]
    rw [abs_mul]
    have hlip := abs_latticePotentialKernel_sub_le p (p - q)
    have h1 : (p.1 : ℝ) - ((p - q).1 : ℝ) = (q.1 : ℝ) := by simp
    have h2 : (p.2 : ℝ) - ((p - q).2 : ℝ) = (q.2 : ℝ) := by simp
    rw [h1, h2] at hlip
    calc |latticePotentialKernel p - latticePotentialKernel (p - q)| * |latticeLogDefect q|
        ≤ ((Real.pi ^ 2 / 8) * ((|q.1| : ℝ) + (|q.2| : ℝ))) * |latticeLogDefect q| :=
          mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
      _ = (Real.pi ^ 2 / 8) * (((|q.1| : ℝ) + (|q.2| : ℝ)) * |latticeLogDefect q|) := by ring
  have hf_sum : ∀ p : ℤ × ℤ, Summable (f p) := fun p ↦
    Summable.of_norm_bounded hmaj_sum (hf_le p)
  let v : ℤ × ℤ → ℝ := fun p ↦ ∑' q : ℤ × ℤ, f p q
  -- Step 1: `v p → 0` along `cofinite`.
  have hv_zero : Tendsto v cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev_F := (Metric.tendsto_nhds.mp hmaj_sum.hasSum) (ε / 2) (half_pos hε)
    obtain ⟨F, hF⟩ := Filter.mem_atTop_sets.mp hev_F
    have hF_self : dist (∑ b ∈ F, maj b) (∑' b : ℤ × ℤ, maj b) < ε / 2 := hF F le_rfl
    rw [Real.dist_eq] at hF_self
    let maj_tail : ℤ × ℤ → ℝ := fun q ↦ if q ∈ F then 0 else maj q
    have hmaj_tail_sum : Summable maj_tail :=
      Summable.of_norm_bounded hmaj_sum fun q ↦ by
        dsimp [maj_tail]; split_ifs
        · rw [abs_zero]; exact hmaj_nn q
        · rw [abs_of_nonneg (hmaj_nn q)]
    have hmaj_split : (∑ q ∈ F, maj q) + (∑' q, maj_tail q) = ∑' q, maj q := by
      have h1 : (∑ q ∈ F, maj q) = ∑' q : ℤ × ℤ, if q ∈ F then maj q else 0 := by
        refine (Finset.sum_congr rfl (g := fun q : ℤ × ℤ ↦ if q ∈ F then maj q else 0)
          fun q hq ↦ by simp [hq]).trans ?_
        exact (tsum_eq_sum (s := F) fun q hq ↦ by simp [hq]).symm
      have h2 : Summable (fun q : ℤ × ℤ ↦ if q ∈ F then maj q else 0) :=
        summable_of_ne_finset_zero (f := fun q : ℤ × ℤ ↦ if q ∈ F then maj q else 0) (s := F)
          fun q hq ↦ by simp [hq]
      rw [h1, ← h2.tsum_add hmaj_tail_sum]
      refine tsum_congr fun q ↦ ?_
      dsimp [maj_tail]; split_ifs <;> ring
    have htail_lt : (∑' q, maj_tail q) < ε / 2 := by
      linarith [(abs_lt.mp hF_self).1]
    have hfin_zero : ∀ G : Finset (ℤ × ℤ),
        Tendsto (fun p : ℤ × ℤ ↦ ∑ q ∈ G, f p q) cofinite (𝓝 0) := fun G ↦ by
      induction G using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        simp_rw [Finset.sum_cons]
        have ha : Tendsto (fun p : ℤ × ℤ ↦ f p a) cofinite (𝓝 0) := by
          simpa [f] using
            (tendsto_latticePotentialKernel_sub_shift a).mul_const (latticeLogDefect a)
        simpa using ha.add ih
    filter_upwards [(Metric.tendsto_nhds.mp (hfin_zero F)) (ε / 2) (half_pos hε)] with p hp_fin
    rw [Real.dist_eq, sub_zero] at hp_fin ⊢
    let f_tail : ℤ × ℤ → ℝ := fun q ↦ if q ∈ F then 0 else f p q
    have hf_tail_sum : Summable f_tail :=
      Summable.of_norm_bounded hmaj_tail_sum fun q ↦ by
        dsimp [f_tail, maj_tail]; split_ifs
        · simp
        · exact hf_le p q
    have hv_split : v p = (∑ q ∈ F, f p q) + ∑' q, f_tail q := by
      have h1 : (∑ q ∈ F, f p q) = ∑' q : ℤ × ℤ, if q ∈ F then f p q else 0 := by
        refine (Finset.sum_congr rfl (g := fun q : ℤ × ℤ ↦ if q ∈ F then f p q else 0)
          fun q hq ↦ by simp [hq]).trans ?_
        exact (tsum_eq_sum (s := F) fun q hq ↦ by simp [hq]).symm
      have h2 : Summable (fun q : ℤ × ℤ ↦ if q ∈ F then f p q else 0) :=
        summable_of_ne_finset_zero (f := fun q : ℤ × ℤ ↦ if q ∈ F then f p q else 0) (s := F)
          fun q hq ↦ by simp [hq]
      dsimp [v]
      rw [h1, ← h2.tsum_add hf_tail_sum]
      refine tsum_congr fun q ↦ ?_
      dsimp [f_tail]; split_ifs <;> ring
    have hftail_le : |∑' q, f_tail q| ≤ ∑' q, maj_tail q := by
      have h1 : ‖∑' q, f_tail q‖ ≤ ∑' q, ‖f_tail q‖ := norm_tsum_le_tsum_norm hf_tail_sum.norm
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (hf_tail_sum.norm.tsum_le_tsum (fun q ↦ ?_) hmaj_tail_sum)
      dsimp [f_tail, maj_tail]
      split_ifs
      · simp
      · exact hf_le p q
    rw [hv_split]
    calc |(∑ q ∈ F, f p q) + ∑' q, f_tail q|
        ≤ |∑ q ∈ F, f p q| + |∑' q, f_tail q| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hp_fin (hftail_le.trans htail_lt.le)
      _ = ε := add_halves ε
  -- Step 2: Five-point stencil of `v` equals `latticeLogDefect`.
  have hv_pde : ∀ p : ℤ × ℤ,
      4 * v p - (v (p.1 + 1, p.2) + v (p.1 - 1, p.2) + v (p.1, p.2 + 1) + v (p.1, p.2 - 1)) =
        latticeLogDefect p := by
    intro p
    have hs4 : Summable (fun q ↦ 4 * f p q) := (hf_sum p).mul_left 4
    have hs12 : Summable (fun q ↦ f (p.1 + 1, p.2) q + f (p.1 - 1, p.2) q) :=
      (hf_sum (p.1 + 1, p.2)).add (hf_sum (p.1 - 1, p.2))
    have hs34 : Summable (fun q ↦ f (p.1, p.2 + 1) q + f (p.1, p.2 - 1) q) :=
      (hf_sum (p.1, p.2 + 1)).add (hf_sum (p.1, p.2 - 1))
    have hs_nbr : Summable (fun q ↦
        (f (p.1 + 1, p.2) q + f (p.1 - 1, p.2) q) +
          (f (p.1, p.2 + 1) q + f (p.1, p.2 - 1) q)) := hs12.add hs34
    have hcomb :
        4 * v p - (v (p.1 + 1, p.2) + v (p.1 - 1, p.2) + v (p.1, p.2 + 1) + v (p.1, p.2 - 1)) =
        ∑' q : ℤ × ℤ,
          (4 * f p q -
            ((f (p.1 + 1, p.2) q + f (p.1 - 1, p.2) q) +
              (f (p.1, p.2 + 1) q + f (p.1, p.2 - 1) q))) := by
      have t1 : 4 * v p = ∑' q, 4 * f p q := (tsum_mul_left (a := (4 : ℝ))).symm
      have t2 := ((hf_sum (p.1 + 1, p.2)).tsum_add (hf_sum (p.1 - 1, p.2))).symm
      have t3 := ((hf_sum (p.1, p.2 + 1)).tsum_add (hf_sum (p.1, p.2 - 1))).symm
      have t4 := (hs12.tsum_add hs34).symm
      have t5 := (hs4.tsum_sub hs_nbr).symm
      dsimp [v] at t1 ⊢
      linarith
    rw [hcomb]
    have hterm : ∀ q : ℤ × ℤ,
        4 * f p q -
          ((f (p.1 + 1, p.2) q + f (p.1 - 1, p.2) q) +
            (f (p.1, p.2 + 1) q + f (p.1, p.2 - 1) q)) =
        (if q = p then latticeLogDefect q else 0) -
          (if p = (0, 0) then 1 else 0) * latticeLogDefect q := fun q ↦ by
      have hn1 : (p.1 + 1, p.2) - q = ((p - q).1 + 1, (p - q).2) := by ext <;> simp; ring
      have hn2 : (p.1 - 1, p.2) - q = ((p - q).1 - 1, (p - q).2) := by ext <;> simp; ring
      have hn3 : (p.1, p.2 + 1) - q = ((p - q).1, (p - q).2 + 1) := by ext <;> simp; ring
      have hn4 : (p.1, p.2 - 1) - q = ((p - q).1, (p - q).2 - 1) := by ext <;> simp; ring
      have hfactor :
          4 * f p q -
            ((f (p.1 + 1, p.2) q + f (p.1 - 1, p.2) q) +
              (f (p.1, p.2 + 1) q + f (p.1, p.2 - 1) q)) =
          ((4 * latticePotentialKernel p -
              (latticePotentialKernel (p.1 + 1, p.2) + latticePotentialKernel (p.1 - 1, p.2) +
                latticePotentialKernel (p.1, p.2 + 1) + latticePotentialKernel (p.1, p.2 - 1))) -
            (4 * latticePotentialKernel (p - q) -
              (latticePotentialKernel ((p - q).1 + 1, (p - q).2) +
                latticePotentialKernel ((p - q).1 - 1, (p - q).2) +
                latticePotentialKernel ((p - q).1, (p - q).2 + 1) +
                latticePotentialKernel ((p - q).1, (p - q).2 - 1)))) * latticeLogDefect q := by
        dsimp only [f]
        rw [hn1, hn2, hn3, hn4]
        ring
      rw [hfactor, latticePotentialKernel_fivePoint_eq p,
        latticePotentialKernel_fivePoint_eq (p - q)]
      have hpq_iff : p - q = (0, 0) ↔ q = p := by
        rw [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, sub_eq_zero, eq_comm]
      simp only [hpq_iff]
      split_ifs <;> ring
    simp_rw [hterm]
    have hs_ite : Summable (fun q : ℤ × ℤ ↦ if q = p then latticeLogDefect q else 0) :=
      summable_of_ne_finset_zero (s := {p}) fun q hq ↦
        by simp [show q ≠ p from fun h ↦ hq (Finset.mem_singleton.mpr h)]
    have hs_c : Summable (fun q : ℤ × ℤ ↦ (if p = (0, 0) then (1 : ℝ) else 0) *
        latticeLogDefect q) := summable_latticeLogDefect.mul_left _
    rw [hs_ite.tsum_sub hs_c, tsum_ite_eq, tsum_mul_left, tsum_latticeLogDefect_eq_zero,
      mul_zero, sub_zero]
  -- Step 3: Discrete Liouville theorem on `u = A - L + v`.
  let u : ℤ × ℤ → ℝ := fun p ↦ latticePotentialKernel p - latticeLogModel p + v p
  have hu_harm : ∀ p : ℤ × ℤ,
      4 * u p - (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1)) =
        0 := by
    intro p
    have hA := latticePotentialKernel_fivePoint_eq p
    have hv' := hv_pde p
    have hL : 4 * latticeLogModel p -
        (latticeLogModel (p.1 + 1, p.2) + latticeLogModel (p.1 - 1, p.2) +
          latticeLogModel (p.1, p.2 + 1) + latticeLogModel (p.1, p.2 - 1)) =
        latticeLogDefect p - (if p = (0, 0) then 1 else 0) := by
      unfold latticeLogDefect; ring
    have hexp :
        4 * u p - (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1)) =
        (4 * latticePotentialKernel p -
          (latticePotentialKernel (p.1 + 1, p.2) + latticePotentialKernel (p.1 - 1, p.2) +
            latticePotentialKernel (p.1, p.2 + 1) + latticePotentialKernel (p.1, p.2 - 1))) -
        (4 * latticeLogModel p -
          (latticeLogModel (p.1 + 1, p.2) + latticeLogModel (p.1 - 1, p.2) +
            latticeLogModel (p.1, p.2 + 1) + latticeLogModel (p.1, p.2 - 1))) +
        (4 * v p - (v (p.1 + 1, p.2) + v (p.1 - 1, p.2) +
          v (p.1, p.2 + 1) + v (p.1, p.2 - 1))) := by
      dsimp [u]; ring
    rw [hexp, hA, hL, hv']
    split_ifs <;> ring
  let d₁ : ℤ × ℤ → ℝ := fun p ↦ u (p.1 + 1, p.2) - u p
  let d₂ : ℤ × ℤ → ℝ := fun p ↦ u (p.1, p.2 + 1) - u p
  have hd₁_harm : ∀ p : ℤ × ℤ,
      4 * d₁ p -
        (d₁ (p.1 + 1, p.2) + d₁ (p.1 - 1, p.2) + d₁ (p.1, p.2 + 1) + d₁ (p.1, p.2 - 1)) = 0 :=
    fun p ↦ by
      have h1 := hu_harm (p.1 + 1, p.2); have h2 := hu_harm p
      have e1 : (p.1 + 1 - 1, p.2) = p := by ext <;> simp
      have e2 : (p.1 - 1 + 1, p.2) = p := by ext <;> simp
      dsimp [d₁]; rw [e1] at h1; rw [e2]; linarith
  have hd₂_harm : ∀ p : ℤ × ℤ,
      4 * d₂ p -
        (d₂ (p.1 + 1, p.2) + d₂ (p.1 - 1, p.2) + d₂ (p.1, p.2 + 1) + d₂ (p.1, p.2 - 1)) = 0 :=
    fun p ↦ by
      have h1 := hu_harm (p.1, p.2 + 1); have h2 := hu_harm p
      have e1 : (p.1, p.2 + 1 - 1) = p := by ext <;> simp
      have e2 : (p.1, p.2 - 1 + 1) = p := by ext <;> simp
      dsimp [d₂]; rw [e1] at h1; rw [e2]; linarith
  have hd₁_zero : Tendsto d₁ cofinite (𝓝 0) := by
    have hv_sh : Tendsto (fun p : ℤ × ℤ ↦ v (p.1 + 1, p.2)) cofinite (𝓝 0) :=
      (hv_zero.comp (tendsto_cofinite_add_const (1, 0))).congr fun p ↦ by
        have : p + ((1 : ℤ), (0 : ℤ)) = (p.1 + 1, p.2) := by ext <;> simp
        simp [Function.comp, this]
    have ht := ((tendsto_latticePotentialKernel_add_fst_sub.sub
      tendsto_latticeLogModel_add_fst_sub).add hv_sh).sub hv_zero
    simp only [sub_zero, add_zero] at ht
    exact ht.congr fun p ↦ by dsimp [d₁, u]; ring
  have hd₂_zero : Tendsto d₂ cofinite (𝓝 0) := by
    have hv_sh : Tendsto (fun p : ℤ × ℤ ↦ v (p.1, p.2 + 1)) cofinite (𝓝 0) :=
      (hv_zero.comp (tendsto_cofinite_add_const (0, 1))).congr fun p ↦ by
        have : p + ((0 : ℤ), (1 : ℤ)) = (p.1, p.2 + 1) := by ext <;> simp
        simp [Function.comp, this]
    have ht := ((tendsto_latticePotentialKernel_add_snd_sub.sub
      tendsto_latticeLogModel_add_snd_sub).add hv_sh).sub hv_zero
    simp only [sub_zero, add_zero] at ht
    exact ht.congr fun p ↦ by dsimp [d₂, u]; ring
  have hu_step_x : ∀ p : ℤ × ℤ, u (p.1 + 1, p.2) = u p := fun p ↦
    sub_eq_zero.mp (discreteHarmonic_eq_zero_of_tendsto_cofinite hd₁_harm hd₁_zero p)
  have hu_step_y : ∀ p : ℤ × ℤ, u (p.1, p.2 + 1) = u p := fun p ↦
    sub_eq_zero.mp (discreteHarmonic_eq_zero_of_tendsto_cofinite hd₂_harm hd₂_zero p)
  have hu_const : ∀ p : ℤ × ℤ, u p = u (0, 0) := by
    have hx_nat : ∀ (a b : ℤ) (n : ℕ), u (a + (n : ℤ), b) = u (a, b) := fun a b n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by push_cast; ring
        rw [this, hu_step_x (a + (n : ℤ), b), ih]
    have hy_nat : ∀ (a b : ℤ) (n : ℕ), u (a, b + (n : ℤ)) = u (a, b) := fun a b n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have : b + ((n + 1 : ℕ) : ℤ) = b + (n : ℤ) + 1 := by push_cast; ring
        rw [this, hu_step_y (a, b + (n : ℤ)), ih]
    have hx_int : ∀ a b : ℤ, u (a, b) = u (0, b) := fun a b ↦ by
      rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
      · simpa using hx_nat 0 b n
      · symm; simpa using hx_nat (-(n : ℤ)) b n
    have hy_int : ∀ b : ℤ, u (0, b) = u (0, 0) := fun b ↦ by
      rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
      · simpa using hy_nat 0 0 n
      · symm; simpa using hy_nat 0 (-(n : ℤ)) n
    exact fun p ↦ (hx_int p.1 p.2).trans (hy_int p.2)
  refine ⟨u (0, 0), ?_⟩
  have hlim : Tendsto (fun p : ℤ × ℤ ↦ u (0, 0) - v p) cofinite (𝓝 (u (0, 0) - 0)) :=
    tendsto_const_nhds.sub hv_zero
  rw [sub_zero] at hlim
  refine hlim.congr fun p ↦ ?_
  have hc := hu_const p
  dsimp [u, latticeLogModel] at hc ⊢; linarith

end PaperLib.NumericalAnalysis

end
