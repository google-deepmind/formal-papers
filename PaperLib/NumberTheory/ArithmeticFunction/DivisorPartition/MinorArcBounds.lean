module

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.GeneratingSeries
public import PaperLib.NumberTheory.Additive.BinaryPartition.GeneratingAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.PeriodicFactor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minor-Arc Integral Bounds for Divisor-Chain Generating Series

This module establishes uniform minor-arc decay for `Nat.divisorChainGen` along the circle
`z = exp (-t + I * θ)` as `t → 0⁺`, showing that the integral over the minor arcs
`t * (log (1 / t)) ^ (-3 / 8) ≤ |θ| ≤ π` is `o((t / √(log (1 / t))) * Re B(exp (-t)))`,
where `B = PaperLib.Nat.binaryPartitionGen`.

## Main Results

* `Nat.exists_divisorChainGen_minor_arc_integral_bound`: uniform minor-arc integral decay for
  `divisorChainGen (exp (-t + I * θ))` on `t * (log (1 / t)) ^ (-3 / 8) ≤ |θ| ≤ π`.

All proofs use standard Lean axioms.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat

open PaperLib.Nat

private noncomputable abbrev arcZ (u ψ : ℝ) : ℂ := Complex.exp (-(u : ℂ) + Complex.I * ψ)

private noncomputable abbrev realZ (u : ℝ) : ℂ := Complex.exp (-(u : ℂ))

private noncomputable abbrev bre (u : ℝ) : ℝ := (binaryPartitionGen (realZ u)).re

/-! ### Part 1: Elementary Trigonometric and Exponential Bounds -/

private lemma norm_one_sub_arcZ_sq (u ψ : ℝ) :
    ‖1 - arcZ u ψ‖ ^ 2 = (1 - Real.exp (-u)) ^ 2 + 4 * Real.exp (-u) * Real.sin (ψ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [arcZ, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.exp_re,
    Complex.exp_im, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.neg_im, Complex.mul_im,
    mul_zero, one_mul, zero_mul, sub_zero, add_zero, zero_add, neg_zero, zero_sub]
  have hsc := Real.cos_sq_add_sin_sq ψ
  have hcos : Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (ψ / 2); rw [show 2 * (ψ / 2) = ψ by ring] at h
    nlinarith [Real.cos_sq_add_sin_sq (ψ / 2)]
  calc (1 - Real.exp (-u) * Real.cos ψ) * (1 - Real.exp (-u) * Real.cos ψ) +
        -(Real.exp (-u) * Real.sin ψ) * -(Real.exp (-u) * Real.sin ψ)
      = 1 - 2 * Real.exp (-u) * Real.cos ψ +
          Real.exp (-u) ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
    _ = (1 - Real.exp (-u)) ^ 2 + 4 * Real.exp (-u) * Real.sin (ψ / 2) ^ 2 := by
        rw [hsc, hcos]; ring

private lemma one_sub_exp_le_norm_one_sub_arcZ {u : ℝ} (hu : 0 ≤ u) (ψ : ℝ) :
    1 - Real.exp (-u) ≤ ‖1 - arcZ u ψ‖ := by
  have h1 : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hsq : (1 - Real.exp (-u)) ^ 2 ≤ ‖1 - arcZ u ψ‖ ^ 2 := by
    rw [norm_one_sub_arcZ_sq]; linarith [show 0 ≤ 4 * Real.exp (-u) * Real.sin (ψ / 2) ^ 2 by
      positivity]
  nlinarith [norm_nonneg (1 - arcZ u ψ)]

private lemma abs_div_pi_le_abs_sin_half {ψ : ℝ} (hψ : |ψ| ≤ Real.pi) :
    |ψ| / Real.pi ≤ |Real.sin (ψ / 2)| := by
  have hsin := Real.mul_le_sin (by positivity : 0 ≤ |ψ| / 2) (by linarith : |ψ| / 2 ≤ Real.pi / 2)
  have habs : |Real.sin (ψ / 2)| = Real.sin (|ψ| / 2) := by
    rcases le_total 0 ψ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg h]))]
    · rw [abs_of_nonpos h, show -ψ / 2 = -(ψ / 2) by ring, Real.sin_neg, abs_of_nonpos]
      have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(ψ / 2))
        (by linarith [abs_of_nonpos h])
      rw [Real.sin_neg] at hpos; linarith
  rw [habs]
  calc |ψ| / Real.pi = 2 / Real.pi * (|ψ| / 2) := by ring
    _ ≤ Real.sin (|ψ| / 2) := hsin

private lemma one_third_le_exp_neg {u : ℝ} (hu : u ≤ 1) : (1 / 3 : ℝ) ≤ Real.exp (-u) := by
  have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))

private lemma quarter_abs_le_norm_one_sub_arcZ {u ψ : ℝ} (hu1 : u ≤ 1) (hψ : |ψ| ≤ Real.pi) :
    (1 / 4 : ℝ) * |ψ| ≤ ‖1 - arcZ u ψ‖ := by
  have hsq_sin : (|ψ| / Real.pi) ^ 2 ≤ Real.sin (ψ / 2) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (by positivity) (abs_div_pi_le_abs_sin_half hψ) 2
  have hexp := one_third_le_exp_neg hu1
  have hpi := Real.pi_lt_d2; have hpi0 := Real.pi_pos
  have hcoeff : (1 / 16 : ℝ) ≤ 4 / (3 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hsq : ((1 / 4 : ℝ) * |ψ|) ^ 2 ≤ ‖1 - arcZ u ψ‖ ^ 2 := by
    rw [norm_one_sub_arcZ_sq]
    have h2 : 4 / (3 * Real.pi ^ 2) * |ψ| ^ 2 ≤ 4 * Real.exp (-u) * Real.sin (ψ / 2) ^ 2 := by
      rw [show 4 / (3 * Real.pi ^ 2) * |ψ| ^ 2 = 4 * (1 / 3 : ℝ) * (|ψ| / Real.pi) ^ 2 by ring]
      nlinarith [sq_nonneg (|ψ| / Real.pi), Real.exp_pos (-u)]
    nlinarith [sq_nonneg (1 - Real.exp (-u)), sq_nonneg |ψ|]
  nlinarith [norm_nonneg (1 - arcZ u ψ), abs_nonneg ψ]

private lemma one_sub_exp_div_norm_le_exp {u ψ x : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hψ : |ψ| ≤ Real.pi) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : x ≤ 4 / (3 * Real.pi ^ 2) * (ψ / u) ^ 2) :
    (1 - Real.exp (-u)) / ‖1 - arcZ u ψ‖ ≤ Real.exp (-x / 4) := by
  have h1u_pos : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1u_le : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
  have hnorm_pos : 0 < ‖1 - arcZ u ψ‖ :=
    lt_of_lt_of_le h1u_pos (one_sub_exp_le_norm_one_sub_arcZ hu0.le ψ)
  have hsq_sin : (|ψ| / Real.pi) ^ 2 ≤ Real.sin (ψ / 2) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (by positivity) (abs_div_pi_le_abs_sin_half hψ) 2
  have hexp := one_third_le_exp_neg hu1
  have hbound1 : (1 + x) * (1 - Real.exp (-u)) ^ 2 ≤ ‖1 - arcZ u ψ‖ ^ 2 := by
    rw [norm_one_sub_arcZ_sq]
    have ha : x * (1 - Real.exp (-u)) ^ 2 ≤ 4 / (3 * Real.pi ^ 2) * (ψ / u) ^ 2 * u ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hb : 4 / (3 * Real.pi ^ 2) * (ψ / u) ^ 2 * u ^ 2 =
        4 * (1 / 3 : ℝ) * (|ψ| / Real.pi) ^ 2 := by
      simp only [div_pow, sq_abs]; field_simp [hu0.ne']
    have hc : 4 * (1 / 3 : ℝ) * (|ψ| / Real.pi) ^ 2 ≤
        4 * Real.exp (-u) * Real.sin (ψ / 2) ^ 2 := by
      nlinarith [sq_nonneg (|ψ| / Real.pi), Real.exp_pos (-u)]
    linarith
  have hexp_le : Real.exp (x / 2) ≤ 1 + x := by
    have hpos : 0 < 1 - x / 2 := by linarith
    have hinv : Real.exp (x / 2) ≤ (1 - x / 2)⁻¹ := by
      calc Real.exp (x / 2) = (Real.exp (-(x / 2)))⁻¹ := by rw [Real.exp_neg, inv_inv]
        _ ≤ (1 - x / 2)⁻¹ := inv_anti₀ hpos (by linarith [Real.add_one_le_exp (-(x / 2))])
    exact le_trans hinv ((inv_le_iff_one_le_mul₀' hpos).mpr (by nlinarith))
  have hsq_main : ((1 - Real.exp (-u)) / ‖1 - arcZ u ψ‖) ^ 2 ≤ (Real.exp (-x / 4)) ^ 2 := by
    rw [div_pow, ← Real.exp_natCast_mul, show (2 : ℕ) * (-x / 4) = -(x / 2) by push_cast; ring,
      Real.exp_neg (x / 2), div_le_iff₀ (by positivity)]
    have h1 : Real.exp (x / 2) * (1 - Real.exp (-u)) ^ 2 ≤ ‖1 - arcZ u ψ‖ ^ 2 := by
      nlinarith [sq_nonneg (1 - Real.exp (-u))]
    have h2 : (1 - Real.exp (-u)) ^ 2 ≤ (Real.exp (x / 2))⁻¹ * ‖1 - arcZ u ψ‖ ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]; linarith
    linarith
  nlinarith [div_nonneg h1u_pos.le hnorm_pos.le, Real.exp_pos (-x / 4)]

private lemma one_le_norm_one_sub_arcZ_of_pi_div_two_le {u ψ : ℝ}
    (hψ1 : Real.pi / 2 ≤ |ψ|) (hψ2 : |ψ| ≤ Real.pi) : 1 ≤ ‖1 - arcZ u ψ‖ := by
  have hcos : Real.cos ψ ≤ 0 := by
    rw [← Real.cos_abs]; exact Real.cos_nonpos_of_pi_div_two_le_of_le hψ1 (by linarith)
  have hre : 1 ≤ (1 - arcZ u ψ).re := by
    simp only [arcZ, Complex.sub_re, Complex.one_re, Complex.exp_re, Complex.add_re,
      Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.neg_im, Complex.mul_im, mul_zero,
      one_mul, zero_mul, sub_zero, add_zero, zero_add, neg_zero]
    nlinarith [Real.exp_pos (-u)]
  exact le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))

private lemma t_le_one_sub_exp_neg_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t ≤ 1 - Real.exp (-(2 * t)) := by
  have hpos : 0 < 1 + 2 * t := by linarith
  have hexp : Real.exp (-(2 * t)) ≤ (1 + 2 * t)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (2 * t)])
  linarith [(inv_le_iff_one_le_mul₀' hpos).mpr (by nlinarith : 1 ≤ (1 + 2 * t) * (1 - t))]

private lemma norm_one_sub_arcZ_two_mul_ge {t θ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (hθ1 : Real.pi / 2 ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    (1 / 4 : ℝ) * (t + (Real.pi - |θ|)) ≤ ‖1 - arcZ (2 * t) (2 * θ)‖ := by
  have ht_sub := t_le_one_sub_exp_neg_two_mul ht0.le (by linarith)
  have hexp := one_third_le_exp_neg (u := 2 * t) (by linarith)
  have hsin_ge : 2 / Real.pi * (Real.pi - |θ|) ≤ |Real.sin θ| := by
    have h1 := Real.mul_le_sin (by linarith : 0 ≤ Real.pi - |θ|)
      (by linarith : Real.pi - |θ| ≤ Real.pi / 2)
    have h2 : Real.sin (Real.pi - |θ|) = |Real.sin θ| := by
      rw [Real.sin_pi_sub]
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [abs_of_nonneg h]))]
      · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
        have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -θ)
          (by linarith [abs_of_nonpos h])
        rw [Real.sin_neg] at hpos; linarith
    linarith
  have hsq_sin : (2 / Real.pi * (Real.pi - |θ|)) ^ 2 ≤ Real.sin θ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hsin_ge 2
  have hpi := Real.pi_lt_d2; have hpi0 := Real.pi_pos
  have hcoeff : (1 / 2 : ℝ) ≤ 16 / (3 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hsq : ((1 / 4 : ℝ) * (t + (Real.pi - |θ|))) ^ 2 ≤ ‖1 - arcZ (2 * t) (2 * θ)‖ ^ 2 := by
    rw [norm_one_sub_arcZ_sq, show 2 * θ / 2 = θ by ring]
    have hb : 16 / (3 * Real.pi ^ 2) * (Real.pi - |θ|) ^ 2 ≤
        4 * Real.exp (-(2 * t)) * Real.sin θ ^ 2 := by
      rw [show 16 / (3 * Real.pi ^ 2) * (Real.pi - |θ|) ^ 2 =
        4 * (1 / 3 : ℝ) * (2 / Real.pi * (Real.pi - |θ|)) ^ 2 by ring]
      nlinarith [sq_nonneg (2 / Real.pi * (Real.pi - |θ|)), Real.exp_pos (-(2 * t))]
    nlinarith [sq_nonneg (Real.pi - |θ|), sq_nonneg (t - (Real.pi - |θ|))]
  nlinarith [norm_nonneg (1 - arcZ (2 * t) (2 * θ))]

/-! ### Part 2: Continuity, Product Identity, and Unfolding Norm Bound -/

private lemma arcZ_pow (t θ : ℝ) (k : ℕ) : arcZ t θ ^ k = arcZ ((k : ℝ) * t) ((k : ℝ) * θ) := by
  simp only [arcZ, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

private lemma norm_arcZ (t θ : ℝ) : ‖arcZ t θ‖ = Real.exp (-t) := by simp [arcZ, Complex.norm_exp]

private lemma continuous_divisorChainGen_arcZ {t : ℝ} (ht : 0 < t) :
    Continuous fun θ : ℝ ↦ divisorChainGen (arcZ t θ) := by
  have heq : (fun θ : ℝ ↦ divisorChainGen (arcZ t θ)) =
      fun θ : ℝ ↦ ∑' n : ℕ, (divisorChainCount n : ℂ) * arcZ t θ ^ n := by
    ext θ; exact divisorChainGen_def _
  rw [heq]
  have hz : ‖realZ t‖ < 1 := by simp [realZ, Complex.norm_exp, Real.exp_lt_one_iff, ht]
  have hsum_real : Summable fun n : ℕ ↦ (divisorChainCount n : ℝ) * Real.exp (-t) ^ n := by
    refine (Complex.reCLM.summable (summable_divisorChainCount_mul_pow hz)).congr fun n ↦ ?_
    change ((divisorChainCount n : ℂ) * realZ t ^ n).re = _
    rw [show realZ t = (Real.exp (-t) : ℂ) by
      simp only [realZ, show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp],
      ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact continuous_tsum (fun n ↦ by fun_prop) hsum_real fun n θ ↦ by
    rw [norm_mul, Complex.norm_natCast, norm_pow, norm_arcZ]

private lemma prod_one_sub_exp_mul_bre {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (∏ j ∈ Finset.range m, (1 - Real.exp (-((2 : ℝ) ^ j * t)))) * bre t =
      bre ((2 : ℝ) ^ m * t) := by
  have hz : ‖realZ t‖ < 1 := by simp [realZ, Complex.norm_exp, Real.exp_lt_one_iff, ht]
  have h := congrArg Complex.re (binaryPartitionGen_eq_mul_prod hz m)
  have hpow : ∀ k : ℕ, realZ t ^ (2 ^ k) = realZ ((2 : ℝ) ^ k * t) := fun k ↦ by
    simp only [realZ, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hprod : (∏ j ∈ Finset.range m, (1 - realZ t ^ (2 ^ j))) =
      ((∏ j ∈ Finset.range m, (1 - Real.exp (-((2 : ℝ) ^ j * t))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hpow j]; simp only [realZ, show -(((2 : ℝ) ^ j * t : ℝ) : ℂ) =
      ((-((2 : ℝ) ^ j * t) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]; push_cast; rfl
  rwa [hprod, hpow m, Complex.re_ofReal_mul] at h

private lemma norm_divisorChainGen_unfold_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) (θ : ℝ)
    (m : ℕ) :
    ‖divisorChainGen (arcZ t θ)‖ ≤
      3 * ((∑ r ∈ Finset.range m,
          (1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re) /
            ∏ j ∈ Finset.range (r + 1), ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖) +
        (divisorChainGen (realZ ((2 : ℝ) ^ m * t))).re /
          ∏ j ∈ Finset.range m, ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖) := by
  set z : ℂ := arcZ t θ
  have hz : ‖z‖ < 1 := by rw [norm_arcZ, Real.exp_lt_one_iff]; linarith
  have hz_pow : ∀ k : ℕ, z ^ (2 ^ k) = arcZ ((2 : ℝ) ^ k * t) ((2 : ℝ) ^ k * θ) := fun k ↦ by
    rw [arcZ_pow]; push_cast; rfl
  have hz_norm : ∀ k : ℕ, ‖z ^ (2 ^ k)‖ = Real.exp (-((2 : ℝ) ^ k * t)) := fun k ↦ by
    rw [hz_pow k, norm_arcZ]
  have hz_lt : ∀ k : ℕ, ‖z ^ (2 ^ k)‖ < 1 := fun k ↦ by
    rw [hz_norm k, Real.exp_lt_one_iff]; exact neg_lt_zero.mpr (by positivity)
  have hz2 : (1 / 3 : ℝ) ≤ ‖z ^ 2‖ := by
    rw [norm_pow, norm_arcZ, ← Real.exp_natCast_mul, show (2 : ℕ) * (-t) =
        -(2 * t) by push_cast; ring]
    exact one_third_le_exp_neg (by linarith)
  have h3 : ‖divisorChainGen z‖ ≤ 3 * ‖z ^ 2 * divisorChainGen z‖ := by
    rw [norm_mul]; nlinarith [norm_nonneg (divisorChainGen z)]
  have hsum : ‖∑ r ∈ Finset.range m, z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
        ∏ j ∈ Finset.range (r + 1), (1 - z ^ (2 ^ j))‖ ≤
      ∑ r ∈ Finset.range m, (1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re) /
        ∏ j ∈ Finset.range (r + 1), ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_div, norm_mul, norm_prod]; simp only [hz_pow]
    refine div_le_div_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have htail : ‖1 + divisorChainTailGen (z ^ (2 ^ r))‖ ≤
        1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re := by
      calc ‖1 + divisorChainTailGen (z ^ (2 ^ r))‖
          ≤ 1 + (divisorChainTailGen (‖z ^ (2 ^ r)‖ : ℂ)).re := by
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_one]; gcongr; exact norm_divisorChainTailGen_le (hz_lt r)
        _ = 1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re := by
            rw [hz_norm r, Complex.ofReal_exp]; simp only [realZ]; push_cast; rfl
    rw [← hz_pow (r + 1), ← hz_pow r]
    exact le_trans (mul_le_mul (hz_lt (r +
      1)).le htail (norm_nonneg _) zero_le_one) (by rw [one_mul])
  have hrem : ‖z ^ (2 ^ (m + 1)) * divisorChainGen (z ^ (2 ^ m)) /
        ∏ j ∈ Finset.range m, (1 - z ^ (2 ^ j))‖ ≤
      (divisorChainGen (realZ ((2 : ℝ) ^ m * t))).re /
        ∏ j ∈ Finset.range m, ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖ := by
    rw [norm_div, norm_mul, norm_prod]; simp only [hz_pow]
    refine div_le_div_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hgen : ‖divisorChainGen (z ^ (2 ^ m))‖ ≤
        (divisorChainGen (realZ ((2 : ℝ) ^ m * t))).re := by
      calc ‖divisorChainGen (z ^ (2 ^ m))‖
          ≤ (divisorChainGen (‖z ^ (2 ^ m)‖ : ℂ)).re := norm_divisorChainGen_le (hz_lt m)
        _ = (divisorChainGen (realZ ((2 : ℝ) ^ m * t))).re := by
            rw [hz_norm m, Complex.ofReal_exp]; simp only [realZ]; push_cast; rfl
    rw [← hz_pow (m + 1), ← hz_pow m]
    exact le_trans (mul_le_mul (hz_lt (m +
      1)).le hgen (norm_nonneg _) zero_le_one) (by rw [one_mul])
  have htri : ‖z ^ 2 * divisorChainGen z‖ ≤
      (∑ r ∈ Finset.range m, (1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re) /
        ∏ j ∈ Finset.range (r + 1), ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖) +
      (divisorChainGen (realZ ((2 : ℝ) ^ m * t))).re /
        ∏ j ∈ Finset.range m, ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖ := by
    rw [divisorChainGen_unfold hz m]
    linarith [norm_add_le
      (∑ r ∈ Finset.range m, z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
        ∏ j ∈ Finset.range (r + 1), (1 - z ^ (2 ^ j)))
      (z ^ (2 ^ (m + 1)) * divisorChainGen (z ^ (2 ^ m)) /
        ∏ j ∈ Finset.range m, (1 - z ^ (2 ^ j)))]
  linarith

/-! ### Part 3: Pointwise Bounds on Intermediate and Outer Minor Arcs -/

private lemma exp_neg_mul_pow_le {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) * x ^ k ≤ ((k + 1).factorial : ℝ) / x := by
  have h := Real.pow_div_factorial_le_exp x hx.le (k + 1)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 1).factorial : ℝ))] at h
  rw [Real.exp_neg, le_div_iff₀ hx]
  calc (Real.exp x)⁻¹ * x ^ k * x = x ^ (k + 1) / Real.exp x := by rw [pow_succ]; ring
    _ ≤ ((k + 1).factorial : ℝ) := (div_le_iff₀ (Real.exp_pos x)).mpr (by linarith)

private lemma sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

private lemma exists_nat_dyadic_scale {t : ℝ} (ht : 0 < t)
    (hL : 256 ≤ Real.log (1 / t)) (htL : t * (Real.log (1 / t)) ^ 4 ≤ 1 / 4) :
    ∃ J₁ : ℕ, (2 : ℝ) ^ J₁ * t ≤ 1 / (Real.log (1 / t)) ^ 4 ∧
      Real.log (1 / t) / 2 ≤ (J₁ : ℝ) + 1 := by
  set L : ℝ := Real.log (1 / t); have hL0 : 0 < L := by linarith
  set M : ℕ := ⌊1 / (t * L ^ 4)⌋₊
  have hM_ge : 4 ≤ M := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by push_cast; linarith))
  set J₁ : ℕ := Nat.log 2 M
  refine ⟨J₁, ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ J₁ ≤ (M : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
    calc (2 : ℝ) ^ J₁ * t ≤ (1 / (t * L ^ 4)) * t :=
          mul_le_mul_of_nonneg_right (le_trans h1 (Nat.floor_le (by positivity))) ht.le
      _ = 1 / L ^ 4 := by field_simp [ht.ne']
  · have hle_pow : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (J₁ + 1) := by
      have : M + 1 ≤ 2 ^ (J₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
      exact_mod_cast this
    have hlog := Real.log_lt_log (by positivity) (lt_of_lt_of_le (Nat.lt_floor_add_one _) hle_pow)
    rw [Real.log_pow, show (1 : ℝ) / (t * L ^ 4) = (1 / t) / L ^ 4 by ring,
      Real.log_div (by positivity) (by positivity), Real.log_pow] at hlog
    have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
      conv_lhs => rw [(Real.sq_sqrt hL0.le).symm]
      rw [Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL0)]
    have hsqrt : 16 ≤ Real.sqrt L := by
      rw [show (16 : ℝ) = Real.sqrt 256 by rw [show (256 : ℝ) = 16 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hL
    have h8sqrt : 8 * Real.sqrt L ≤ L / 2 := by nlinarith [Real.mul_self_sqrt hL0.le]
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    push_cast at hlog; nlinarith [Real.log_pos one_lt_two]

private lemma sum_sqrt_two_pow_le (J₁ : ℕ) :
    ∑ r ∈ Finset.range (J₁ + 1), (Real.sqrt 2) ^ r ≤ 4 * (Real.sqrt 2) ^ J₁ := by
  set q : ℝ := Real.sqrt 2
  have hq_sq : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr zero_lt_two
  have hq_gt : 1 < q := by nlinarith
  rw [geom_sum_eq hq_gt.ne' (J₁ + 1), div_le_iff₀ (by linarith), pow_succ]
  nlinarith [pow_nonneg hq_pos.le J₁]

private lemma intermediate_sum_bound {C_low t θ : ℝ} {J₁ : ℕ} (hC_low : 0 < C_low) (ht : 0 < t)
    (hL : 480 ≤ Real.log (1 / t)) (hJ₁_ub : (2 : ℝ) ^ J₁ * t ≤ 1 / (Real.log (1 / t)) ^ 4)
    (hlow : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (1 + (divisorChainTailGen (realZ u)).re) / bre (2 * u) ≤ C_low * u ^ (1 / 2 : ℝ)) :
    (∑ r ∈ Finset.range (J₁ + 1),
        (1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re) /
          ∏ j ∈ Finset.range (r + 1), ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖) ≤
      (4 * C_low / (Real.log (1 / t)) ^ 2) * bre t := by
  set L : ℝ := Real.log (1 / t); have hL0 : 0 < L := by linarith
  have hB0 : 0 < bre t := lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal ht).2
  have hterm : ∀ r ∈ Finset.range (J₁ + 1),
      (1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re) /
        ∏ j ∈ Finset.range (r + 1), ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖ ≤
        C_low * Real.sqrt t * bre t * (Real.sqrt 2) ^ r := by
    intro r hr
    have hr_le : r ≤ J₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hur0 : 0 < (2 : ℝ) ^ r * t := by positivity
    have hur1 : (2 : ℝ) ^ r * t ≤ 1 :=
      le_trans (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hr_le) ht.le)
        hJ₁_ub) (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    have hprod_le : ∏ j ∈ Finset.range (r + 1), (1 - Real.exp (-((2 : ℝ) ^ j * t))) ≤
        ∏ j ∈ Finset.range (r + 1), ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖ :=
      Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (by positivity)))) (fun j _ ↦ one_sub_exp_le_norm_one_sub_arcZ
        (by positivity) _)
    have hprod0 : 0 < ∏ j ∈ Finset.range (r + 1), (1 - Real.exp (-((2 : ℝ) ^ j * t))) :=
      Finset.prod_pos fun j _ ↦
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
    have htail_nn : 0 ≤ 1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re := by
      linarith [(divisorChainTailGen_exp_neg_ofReal hur0).2]
    have hratio : (1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re) /
        ∏ j ∈ Finset.range (r + 1), (1 - Real.exp (-((2 : ℝ) ^ j * t))) =
        ((1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re) / bre ((2 : ℝ) ^ (r + 1) * t)) *
          bre t := by rw [← prod_one_sub_exp_mul_bre ht (r + 1)]; field_simp [hprod0.ne', hB0.ne']
    have hlow_r := hlow ((2 : ℝ) ^ r * t) ⟨hur0, hur1⟩
    rw [show 2 * ((2 : ℝ) ^ r * t) = (2 : ℝ) ^ (r + 1) * t by rw [pow_succ]; ring,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), sqrt_two_pow] at hlow_r
    calc (1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re) / _
        ≤ ((1 + (divisorChainTailGen (realZ ((2 : ℝ) ^ r * t))).re) / bre ((2 : ℝ) ^ (r + 1) * t)) *
            bre t := by rw [← hratio]; exact div_le_div_of_nonneg_left htail_nn hprod0 hprod_le
      _ ≤ (C_low * ((Real.sqrt 2) ^ r * Real.sqrt t)) * bre t :=
          mul_le_mul_of_nonneg_right hlow_r hB0.le
      _ = C_low * Real.sqrt t * bre t * (Real.sqrt 2) ^ r := by ring
  calc (∑ r ∈ Finset.range (J₁ + 1), _)
      ≤ C_low * Real.sqrt t * bre t * ∑ r ∈ Finset.range (J₁ + 1), (Real.sqrt 2) ^ r := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ C_low * Real.sqrt t * bre t * (4 * (Real.sqrt 2) ^ J₁) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_two_pow_le J₁) (by positivity)
    _ = 4 * C_low * Real.sqrt ((2 : ℝ) ^ J₁ * t) * bre t := by
        rw [Real.sqrt_mul (by positivity), sqrt_two_pow]; ring
    _ ≤ 4 * C_low * Real.sqrt (1 / L ^ 4) * bre t := by gcongr
    _ = (4 * C_low / L ^ 2) * bre t := by
        rw [show (1 : ℝ) / L ^ 4 = (1 / L ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring

private lemma intermediate_rem_bound {c₂ t θ : ℝ} {J₁ : ℕ} (hc₂ : 0 < c₂) (ht : 0 < t)
    (hL : 480 ≤ Real.log (1 / t)) (hJ₁_ub : (2 : ℝ) ^ J₁ * t ≤ 1 / (Real.log (1 / t)) ^ 4)
    (hJ₁_lb : Real.log (1 / t) / 2 ≤ (J₁ : ℝ) + 1)
    (hθ_lo : t * (Real.log (1 / t)) ^ (-(3 / 8 : ℝ)) ≤ |θ|) (hθ_hi : |θ| ≤ t * Real.log (1 / t))
    (hasymp : ∀ u ∈ Set.Ioc (0 : ℝ) 1, (divisorChainGen (realZ u)).re ≤ c₂ * bre u) :
    (divisorChainGen (realZ ((2 : ℝ) ^ (J₁ + 1) * t))).re /
        ∏ j ∈ Finset.range (J₁ + 1), ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖ ≤
      (c₂ * ((Nat.factorial 8 : ℝ) * (6 * Real.pi ^ 2) ^ 8) / (Real.log (1 / t)) ^ 2) * bre t := by
  set L : ℝ := Real.log (1 / t); have hL0 : 0 < L := by linarith
  have hB0 : 0 < bre t := lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal ht).2
  set c₀ : ℝ := 4 / (3 * Real.pi ^ 2); have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le1 : c₀ ≤ 1 := by
    rw [show c₀ = 4 / (3 * Real.pi ^ 2) from rfl, div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  set x : ℝ := c₀ * L ^ (-(3 / 4 : ℝ)); have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤
      L) (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    nlinarith
  have hfac : ∀ j ∈ Finset.range (J₁ + 1),
      (1 - Real.exp (-((2 : ℝ) ^ j * t))) / ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖ ≤
        Real.exp (-x / 4) := by
    intro j hj
    have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J₁ :=
      pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hu1 : (2 : ℝ) ^ j * t ≤ 1 :=
      le_trans (le_trans (mul_le_mul_of_nonneg_right hpow_le ht.le) hJ₁_ub)
        (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    have hψ : |(2 : ℝ) ^ j * θ| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
      have h1 : (2 : ℝ) ^ j * |θ| ≤ 1 / L ^ 3 := by
        calc (2 : ℝ) ^ j * |θ| ≤ (2 : ℝ) ^ J₁ * (t * L) :=
              mul_le_mul hpow_le hθ_hi (abs_nonneg θ) (by positivity)
          _ = ((2 : ℝ) ^ J₁ * t) * L := by ring
          _ ≤ (1 / L ^ 4) * L := mul_le_mul_of_nonneg_right hJ₁_ub hL0.le
          _ = 1 / L ^ 3 := by field_simp [hL0.ne']
      linarith [Real.pi_gt_three, div_le_one_of_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L) (n :=
        3))
        (by positivity : (0 : ℝ) ≤ L ^ 3)]
    have hx_le : x ≤ 4 / (3 * Real.pi ^ 2) * (((2 : ℝ) ^ j * θ) / ((2 : ℝ) ^ j * t)) ^ 2 := by
      rw [show ((2 : ℝ) ^ j * θ) / ((2 : ℝ) ^ j * t) = θ / t by
        field_simp [(by positivity : (2 : ℝ) ^ j ≠ 0)]]
      have hdiv_le : L ^ (-(3 / 8 : ℝ)) ≤ |θ| / t :=
        (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hθ_lo)
      have h1 := pow_le_pow_left₀ (by positivity) hdiv_le 2
      rw [div_pow, sq_abs, ← div_pow, ← Real.rpow_natCast (L ^ (-(3 / 8 : ℝ))) 2,
        ← Real.rpow_mul hL0.le] at h1
      norm_num at h1; exact mul_le_mul_of_nonneg_left h1 hc₀_pos.le
    exact one_sub_exp_div_norm_le_exp (by positivity) hu1 hψ hx0 hx1 hx_le
  have hu_le1 : (2 : ℝ) ^ (J₁ + 1) * t ≤ 1 := by
    have hL2 : (16 : ℝ) ≤ L ^ 2 := by nlinarith
    have hL4 : (16 : ℝ) ≤ L ^ 4 := by nlinarith [show L ^ 4 = L ^ 2 * L ^ 2 by ring]
    have h2L : 2 / L ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc (2 : ℝ) ^ (J₁ + 1) * t = 2 * ((2 : ℝ) ^ J₁ * t) := by rw [pow_succ]; ring
      _ ≤ 2 * (1 / L ^ 4) := by linarith
      _ = 2 / L ^ 4 := by ring
      _ ≤ 1 := h2L
  have hden0 : 0 < ∏ j ∈ Finset.range (J₁ + 1), ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖ :=
    Finset.prod_pos fun j _ ↦ lt_of_lt_of_le (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (by positivity)))) (one_sub_exp_le_norm_one_sub_arcZ (by positivity) _)
  set y : ℝ := (c₀ / 8) * L ^ (1 / 4 : ℝ)
  have hprod_exp : (∏ j ∈ Finset.range (J₁ + 1),
      (1 - Real.exp (-((2 : ℝ) ^ j * t))) / ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖) ≤
      Real.exp (-y) := by
    calc (∏ j ∈ Finset.range (J₁ + 1), _)
        ≤ ∏ _j ∈ Finset.range (J₁ + 1), Real.exp (-x / 4) :=
          Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg (sub_nonneg.mpr
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (norm_nonneg _)) hfac
      _ = Real.exp (((J₁ + 1 : ℕ) : ℝ) * (-x / 4)) := by
          rw [Finset.prod_const, Finset.card_range, ← Real.exp_natCast_mul]
      _ ≤ Real.exp (-y) := by
          apply Real.exp_le_exp.mpr
          have hL14 : L * L ^ (-(3 / 4 : ℝ)) = L ^ (1 / 4 : ℝ) := by
            calc L * L ^ (-(3 / 4 : ℝ)) = L ^ (1 : ℝ) * L ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
              _ = L ^ (1 + -(3 / 4 : ℝ)) := (Real.rpow_add hL0 _ _).symm
              _ = L ^ (1 / 4 : ℝ) := by norm_num
          have hstep : (L / 2) * (x / 4) = y := by
            simp only [x, y]; rw [show L / 2 * (c₀ * L ^ (-(3 / 4 : ℝ)) / 4) =
              (c₀ / 8) * (L * L ^ (-(3 / 4 : ℝ))) by ring, hL14]
          push_cast; nlinarith
  have hexp_y : Real.exp (-y) ≤ ((Nat.factorial 8 : ℝ) * (6 * Real.pi ^ 2) ^ 8) / L ^ 2 := by
    have h8 := Real.pow_div_factorial_le_exp y (by positivity) 8
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial 8 : ℝ))] at h8
    have hy8 : y ^ 8 = ((6 * Real.pi ^ 2) ^ 8)⁻¹ * L ^ 2 := by
      have hc8 : c₀ / 8 = (6 * Real.pi ^ 2)⁻¹ := by simp only [c₀]; ring
      rw [show y = (6 * Real.pi ^ 2)⁻¹ * L ^ (1 / 4 : ℝ) by rw [← hc8], mul_pow, inv_pow,
        ← Real.rpow_natCast (L ^ (1 / 4 : ℝ)) 8, ← Real.rpow_mul hL0.le]; norm_num
    have hinv : (Real.exp y)⁻¹ * (((6 * Real.pi ^ 2) ^ 8)⁻¹ * L ^ 2) ≤ (Nat.factorial 8 : ℝ) := by
      rw [← hy8, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos y)]; linarith
    have hp0 : 0 < (6 * Real.pi ^ 2) ^ 8 := by positivity
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    calc (Real.exp y)⁻¹ * L ^ 2
        = (Real.exp y)⁻¹ * (((6 * Real.pi ^ 2) ^ 8)⁻¹ * L ^ 2) * (6 * Real.pi ^ 2) ^ 8 := by
          field_simp [hp0.ne']
      _ ≤ (Nat.factorial 8 : ℝ) * (6 * Real.pi ^ 2) ^ 8 := mul_le_mul_of_nonneg_right hinv hp0.le
  have hrewrite : bre ((2 : ℝ) ^ (J₁ + 1) * t) /
      ∏ j ∈ Finset.range (J₁ + 1), ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖ =
      (∏ j ∈ Finset.range (J₁ + 1), (1 - Real.exp (-((2 : ℝ) ^ j * t))) /
        ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖) * bre t := by
    rw [← prod_one_sub_exp_mul_bre ht (J₁ + 1), Finset.prod_div_distrib]; ring
  set den : ℝ := ∏ j ∈ Finset.range (J₁ + 1), ‖1 - arcZ ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ j * θ)‖
  calc (divisorChainGen (realZ ((2 : ℝ) ^ (J₁ + 1) * t))).re / den
      ≤ (c₂ * bre ((2 : ℝ) ^ (J₁ + 1) * t)) / den :=
        div_le_div_of_nonneg_right (hasymp _ ⟨by positivity, hu_le1⟩) hden0.le
    _ = c₂ * (bre ((2 : ℝ) ^ (J₁ + 1) * t) / den) := by ring
    _ ≤ c₂ * (((Nat.factorial 8 : ℝ) * (6 * Real.pi ^ 2) ^ 8 / L ^ 2) * bre t) := by
        rw [hrewrite]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_trans hprod_exp hexp_y) hB0.le) hc₂.le
    _ = (c₂ * ((Nat.factorial 8 : ℝ) * (6 * Real.pi ^ 2) ^ 8) / L ^ 2) * bre t := by ring

private lemma outer_unfold_two_le {C_low c₂ : ℝ} (hC_low : 0 < C_low) (hc₂ : 0 < c₂)
    (hlow : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (1 + (divisorChainTailGen (realZ u)).re) / bre (2 * u) ≤ C_low * u ^ (1 / 2 : ℝ))
    (hasymp : ∀ u ∈ Set.Ioc (0 : ℝ) 1, (divisorChainGen (realZ u)).re ≤ c₂ * bre u)
    {t θ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    ‖divisorChainGen (arcZ t θ)‖ ≤
      (3 * C_low * t * Real.sqrt t / ‖1 - arcZ t θ‖ +
        12 * C_low * t ^ 2 * Real.sqrt t / (‖1 - arcZ t θ‖ * ‖1 - arcZ (2 * t) (2 * θ)‖) +
        6 * c₂ * t ^ 2 / (‖1 - arcZ t θ‖ * ‖1 - arcZ (2 * t) (2 * θ)‖)) * bre t := by
  have hunfold := norm_divisorChainGen_unfold_le ht0 ht1 θ 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, zero_add, one_mul, pow_zero, pow_one, show (2 : ℝ) ^ 2 * t = 4 * t by
    ring] at hunfold
  have hB0 : 0 < bre t := lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal ht0).2
  have hB2_eq := prod_one_sub_exp_mul_bre ht0 1
  simp only [Finset.prod_range_one, pow_zero, pow_one, one_mul] at hB2_eq
  have hB4_eq := prod_one_sub_exp_mul_bre ht0 2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one,
    show (2 : ℝ) ^ 2 * t = 4 * t by ring] at hB4_eq
  have h1t : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have h12t : 1 - Real.exp (-(2 * t)) ≤ 2 * t := by linarith [Real.add_one_le_exp (-(2 * t))]
  have h1t_nn : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h12t_nn : 0 ≤ 1 - Real.exp (-(2 * t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hB2_le : bre (2 * t) ≤ t * bre t := by rw [← hB2_eq]; nlinarith
  have hB4_le : bre (4 * t) ≤ 2 * t ^ 2 * bre t := by
    rw [← hB4_eq]; have : (1 - Real.exp (-t)) * (1 - Real.exp (-(2 * t))) ≤ 2 * t ^ 2 := by
      nlinarith
    nlinarith
  have hG1 : 1 + (divisorChainTailGen (realZ t)).re ≤ C_low * t * Real.sqrt t * bre t := by
    have h1 := hlow t ⟨ht0, by linarith⟩
    have hB2p : 0 < bre (2 * t) :=
      lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal (by positivity)).2
    rw [div_le_iff₀ hB2p, ← Real.sqrt_eq_rpow] at h1
    calc 1 + (divisorChainTailGen (realZ t)).re ≤ C_low * Real.sqrt t * bre (2 * t) := h1
      _ ≤ C_low * Real.sqrt t * (t * bre t) := mul_le_mul_of_nonneg_left hB2_le (by positivity)
      _ = C_low * t * Real.sqrt t * bre t := by ring
  have hG2 : 1 + (divisorChainTailGen (realZ (2 * t))).re ≤
      4 * C_low * t ^ 2 * Real.sqrt t * bre t := by
    have h1 := hlow (2 * t) ⟨by positivity, by linarith⟩
    have hB4p : 0 < bre (4 * t) :=
      lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal (by positivity)).2
    rw [show 2 * (2 * t) = 4 * t by ring, div_le_iff₀ hB4p, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num)] at h1
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hleft : C_low * (Real.sqrt 2 * Real.sqrt t) ≤ 2 * C_low * Real.sqrt t := by
      nlinarith [mul_nonneg hC_low.le (Real.sqrt_nonneg t)]
    have h4 := mul_le_mul hleft hB4_le hB4p.le (by positivity)
    linarith
  have hF4 : (divisorChainGen (realZ (4 * t))).re ≤ 2 * c₂ * t ^ 2 * bre t := by
    have h1 := hasymp (4 * t) ⟨by positivity, by linarith⟩; nlinarith
  have hd1 := div_le_div_of_nonneg_right hG1 (norm_nonneg (1 - arcZ t θ))
  have hd2 := div_le_div_of_nonneg_right hG2
    (mul_nonneg (norm_nonneg (1 - arcZ t θ)) (norm_nonneg (1 - arcZ (2 * t) (2 * θ))))
  have hd3 := div_le_div_of_nonneg_right hF4
    (mul_nonneg (norm_nonneg (1 - arcZ t θ)) (norm_nonneg (1 - arcZ (2 * t) (2 * θ))))
  have hcomb : 3 * (C_low * t * Real.sqrt t * bre t / ‖1 - arcZ t θ‖ +
      4 * C_low * t ^ 2 * Real.sqrt t * bre t / (‖1 - arcZ t θ‖ * ‖1 - arcZ (2 * t) (2 * θ)‖) +
      2 * c₂ * t ^ 2 * bre t / (‖1 - arcZ t θ‖ * ‖1 - arcZ (2 * t) (2 * θ)‖)) =
      (3 * C_low * t * Real.sqrt t / ‖1 - arcZ t θ‖ +
        12 * C_low * t ^ 2 * Real.sqrt t / (‖1 - arcZ t θ‖ * ‖1 - arcZ (2 * t) (2 * θ)‖) +
        6 * c₂ * t ^ 2 / (‖1 - arcZ t θ‖ * ‖1 - arcZ (2 * t) (2 * θ)‖)) * bre t := by ring
  linarith

private lemma outer_minor_arc_pointwise_inner {C_low c₂ : ℝ} (hC_low : 0 < C_low) (hc₂ : 0 < c₂)
    (hlow : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (1 + (divisorChainTailGen (realZ u)).re) / bre (2 * u) ≤ C_low * u ^ (1 / 2 : ℝ))
    (hasymp : ∀ u ∈ Set.Ioc (0 : ℝ) 1, (divisorChainGen (realZ u)).re ≤ c₂ * bre u)
    {t θ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) (hθ0 : 0 < |θ|) (hθ_hi : |θ| ≤ Real.pi / 2) :
    ‖divisorChainGen (arcZ t θ)‖ ≤
      (60 * C_low * t * Real.sqrt t * |θ|⁻¹ + 48 * c₂ * t ^ 2 * (|θ| ^ 2)⁻¹) * bre t := by
  have hbase := outer_unfold_two_le hC_low hc₂ hlow hasymp ht0 ht1 (θ := θ)
  have hB0 : 0 < bre t := lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal ht0).2
  have hn1 : (1 / 4 : ℝ) * |θ| ≤ ‖1 - arcZ t θ‖ :=
    quarter_abs_le_norm_one_sub_arcZ (by linarith) (by linarith [Real.pi_pos])
  have hn2_t : t ≤ ‖1 - arcZ (2 * t) (2 * θ)‖ :=
    le_trans (t_le_one_sub_exp_neg_two_mul ht0.le (by linarith))
      (one_sub_exp_le_norm_one_sub_arcZ (by positivity) _)
  have hn2_θ : (1 / 2 : ℝ) * |θ| ≤ ‖1 - arcZ (2 * t) (2 * θ)‖ := by
    have h := quarter_abs_le_norm_one_sub_arcZ (u := 2 * t) (ψ := 2 * θ) (by linarith)
      (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
    rw [abs_mul, abs_of_pos zero_lt_two] at h; linarith
  have hd1 : 3 * C_low * t * Real.sqrt t / ‖1 - arcZ t θ‖ ≤ 12 * C_low * t * Real.sqrt t * |θ|⁻¹ :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hn1)
      (le_of_eq (by field_simp [hθ0.ne']; ring))
  have hd2 : 12 * C_low * t ^ 2 * Real.sqrt t / (‖1 - arcZ t θ‖ * ‖1 - arcZ (2 * t) (2 * θ)‖) ≤
      48 * C_low * t * Real.sqrt t * |θ|⁻¹ :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul hn1 hn2_t ht0.le (by positivity)))
      (le_of_eq (by field_simp [ht0.ne', hθ0.ne']; ring))
  have hd3 : 6 * c₂ * t ^ 2 / (‖1 - arcZ t θ‖ * ‖1 - arcZ (2 * t) (2 * θ)‖) ≤
      48 * c₂ * t ^ 2 * (|θ| ^ 2)⁻¹ :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul hn1 hn2_θ (by positivity) (by positivity)))
      (le_of_eq (by field_simp [hθ0.ne']; ring))
  exact le_trans hbase (mul_le_mul_of_nonneg_right (by linarith) hB0.le)

private lemma outer_minor_arc_pointwise_outer {C_low c₂ : ℝ} (hC_low : 0 < C_low) (hc₂ : 0 < c₂)
    (hlow : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (1 + (divisorChainTailGen (realZ u)).re) / bre (2 * u) ≤ C_low * u ^ (1 / 2 : ℝ))
    (hasymp : ∀ u ∈ Set.Ioc (0 : ℝ) 1, (divisorChainGen (realZ u)).re ≤ c₂ * bre u)
    {t θ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (hθ1 : Real.pi / 2 ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    ‖divisorChainGen (arcZ t θ)‖ ≤
      (15 * C_low * t * Real.sqrt t + 24 * c₂ * t ^ 2 * (t + (Real.pi - |θ|))⁻¹) * bre t := by
  have hbase := outer_unfold_two_le hC_low hc₂ hlow hasymp ht0 ht1 (θ := θ)
  have hB0 : 0 < bre t := lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal ht0).2
  have hn1 : (1 : ℝ) ≤ ‖1 - arcZ t θ‖ := one_le_norm_one_sub_arcZ_of_pi_div_two_le hθ1 hθ2
  have hn2_t : t ≤ ‖1 - arcZ (2 * t) (2 * θ)‖ :=
    le_trans (t_le_one_sub_exp_neg_two_mul ht0.le (by linarith))
      (one_sub_exp_le_norm_one_sub_arcZ (by positivity) _)
  have hn2_s : (1 / 4 : ℝ) * (t + (Real.pi - |θ|)) ≤ ‖1 - arcZ (2 * t) (2 * θ)‖ :=
    norm_one_sub_arcZ_two_mul_ge ht0 ht1 hθ1 hθ2
  have hs0 : 0 < t + (Real.pi - |θ|) := by linarith
  have hd1 : 3 * C_low * t * Real.sqrt t / ‖1 - arcZ t θ‖ ≤ 3 * C_low * t * Real.sqrt t := by
    simpa [div_one] using div_le_div_of_nonneg_left (by positivity) zero_lt_one hn1
  have hd2 : 12 * C_low * t ^ 2 * Real.sqrt t / (‖1 - arcZ t θ‖ * ‖1 - arcZ (2 * t) (2 * θ)‖) ≤
      12 * C_low * t * Real.sqrt t :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul hn1 hn2_t ht0.le (by positivity))) (le_of_eq (by field_simp [ht0.ne']))
  have hd3 : 6 * c₂ * t ^ 2 / (‖1 - arcZ t θ‖ * ‖1 - arcZ (2 * t) (2 * θ)‖) ≤
      24 * c₂ * t ^ 2 * (t + (Real.pi - |θ|))⁻¹ :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul hn1 hn2_s (by positivity) (by positivity)))
      (le_of_eq (by field_simp [hs0.ne']; ring))
  exact le_trans hbase (mul_le_mul_of_nonneg_right (by linarith) hB0.le)

/-! ### Part 4: Elementary 1D Integrals and Minor-Arc Splitting -/

private lemma integral_inv_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ θ in a..b, θ⁻¹ = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log)
    (fun x hx ↦ Real.hasDerivAt_log (by rw [Set.uIcc_of_le hab] at hx; linarith [hx.1]))
    (ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; linarith [hx.1])),
    Real.log_div hb.ne' ha.ne']

private lemma integral_inv_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ θ in a..b, (θ ^ 2)⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ ↦ -y⁻¹) (x ^ 2)⁻¹ x := fun x hx ↦ by
    have hx0 : 0 < x := by rw [Set.uIcc_of_le hab] at hx; linarith [hx.1]
    simpa [neg_neg] using (hasDerivAt_inv hx0.ne').fun_neg
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (θ ^ 2)⁻¹) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; have hx0 : 0 < x := by linarith [hx.1]
      exact pow_ne_zero 2 hx0.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  linarith [show (0 : ℝ) ≤ b⁻¹ by positivity]

private lemma integral_inv_shift {t : ℝ} (ht : 0 < t) :
    ∫ θ in (Real.pi / 2)..Real.pi, (t + (Real.pi - θ))⁻¹ = Real.log ((t + Real.pi / 2) / t) := by
  have hle : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hpos : ∀ x ∈ Set.uIcc (Real.pi / 2) Real.pi, 0 < t + (Real.pi - x) := fun x hx ↦ by
    rw [Set.uIcc_of_le hle] at hx; linarith [hx.2]
  have hderiv : ∀ x ∈ Set.uIcc (Real.pi / 2) Real.pi,
      HasDerivAt (fun y : ℝ ↦ -Real.log (t + (Real.pi - y))) (t + (Real.pi - x))⁻¹ x :=
        fun x hx ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ t + (Real.pi - y)) (-1) x := by
      simpa using ((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x)).const_add t
    simpa [neg_neg] using ((Real.hasDerivAt_log (hpos x hx).ne').comp x h1).fun_neg
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (t + (Real.pi - θ))⁻¹) MeasureTheory.volume
      (Real.pi / 2) Real.pi :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀
      (continuousOn_const.add (continuousOn_const.sub continuousOn_id)) fun x hx ↦ (hpos x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_self, add_zero,
    show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
    Real.log_div (by linarith [Real.pi_pos]) ht.ne']; ring

private lemma integral_minor_arc_piece_pos {g : ℝ → ℝ} (hg : Continuous g) {δ p q : ℝ}
    (hp : δ ≤ p) (hpq : p ≤ q) :
    IntervalIntegrable (fun θ ↦ if δ ≤ |θ| then g θ else 0) MeasureTheory.volume p q ∧
      (∫ θ in p..q, if δ ≤ |θ| then g θ else 0) = ∫ θ in p..q, g θ := by
  have hcongr : ∀ θ ∈ Set.uIcc p q, (if δ ≤ |θ| then g θ else 0) = g θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hpq] at hθ
    exact ite_eq_left_iff.mpr fun hn ↦ absurd (le_trans hp (le_trans hθ.1 (le_abs_self θ))) hn
  exact ⟨(hg.intervalIntegrable p q).congr_ae (MeasureTheory.ae_restrict_of_forall_mem
    measurableSet_uIoc fun θ hθ ↦ (hcongr θ (Set.uIoc_subset_uIcc hθ)).symm),
    intervalIntegral.integral_congr hcongr⟩

private lemma integral_minor_arc_piece_neg {g : ℝ → ℝ} (hg : Continuous g) {δ p q : ℝ}
    (hp : δ ≤ p) (hpq : p ≤ q) :
    IntervalIntegrable (fun θ ↦ if δ ≤ |θ| then g θ else 0) MeasureTheory.volume (-q) (-p) ∧
      (∫ θ in (-q)..(-p), if δ ≤ |θ| then g θ else 0) = ∫ θ in p..q, g (-θ) := by
  have hcongr : ∀ θ ∈ Set.uIcc (-q) (-p), (if δ ≤ |θ| then g θ else 0) = g θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hθ
    exact ite_eq_left_iff.mpr fun hn ↦ absurd (le_trans hp (le_trans (by linarith [hθ.2])
      (neg_le_abs θ))) hn
  rw [intervalIntegral.integral_congr hcongr]
  exact ⟨(hg.intervalIntegrable (-q) (-p)).congr_ae (MeasureTheory.ae_restrict_of_forall_mem
    measurableSet_uIoc fun θ hθ ↦ (hcongr θ (Set.uIoc_subset_uIcc hθ)).symm),
    by simp [intervalIntegral.integral_comp_neg]⟩

private lemma integral_minor_arc_center {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable (fun θ ↦ if δ ≤ |θ| then g θ else 0) MeasureTheory.volume (-δ) δ ∧
      (∫ θ in (-δ)..δ, if δ ≤ |θ| then g θ else 0) = 0 := by
  have hae : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (-δ) δ →
      (if δ ≤ |θ| then g θ else 0) = 0 := by
    have hne : ∀ᵐ θ ∂MeasureTheory.volume, θ ≠ δ := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne] with θ hθ_ne hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    exact ite_eq_right_iff.mpr fun hc ↦
      False.elim (not_lt_of_ge hc (abs_lt.mpr ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ_ne⟩))
  have hae_res : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc (-δ) δ)]
      (fun θ ↦ if δ ≤ |θ| then g θ else 0) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (by filter_upwards [hae] with θ hθ hmem; exact (hθ hmem).symm)
  exact ⟨intervalIntegrable_const.congr_ae hae_res, by
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]⟩

private lemma integral_minor_arc_split {g : ℝ → ℝ} (hg : Continuous g) {δ a : ℝ}
    (hδ0 : 0 < δ) (hδa : δ ≤ a) (ha : a ≤ Real.pi / 2) :
    (∫ θ in (-Real.pi)..Real.pi, if δ ≤ |θ| then g θ else 0) =
      (∫ θ in δ..a, g θ) + (∫ θ in δ..a, g (-θ)) +
      (∫ θ in a..(Real.pi / 2), g θ) + (∫ θ in a..(Real.pi / 2), g (-θ)) +
      (∫ θ in (Real.pi / 2)..Real.pi, g θ) + (∫ θ in (Real.pi / 2)..Real.pi, g (-θ)) := by
  have hpi2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨hi1, he1⟩ := integral_minor_arc_piece_neg hg (le_trans hδa ha) hpi2
  obtain ⟨hi2, he2⟩ := integral_minor_arc_piece_neg hg hδa ha
  obtain ⟨hi3, he3⟩ := integral_minor_arc_piece_neg hg le_rfl hδa
  obtain ⟨hi4, he4⟩ := integral_minor_arc_center (g := g) hδ0
  obtain ⟨hi5, he5⟩ := integral_minor_arc_piece_pos hg le_rfl hδa
  obtain ⟨hi6, he6⟩ := integral_minor_arc_piece_pos hg hδa ha
  obtain ⟨hi7, he7⟩ := integral_minor_arc_piece_pos hg (le_trans hδa ha) hpi2
  have s1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
  have s3 := intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4
  have s4 := intervalIntegral.integral_add_adjacent_intervals
    (((hi1.trans hi2).trans hi3).trans hi4) hi5
  have s5 := intervalIntegral.integral_add_adjacent_intervals
    ((((hi1.trans hi2).trans hi3).trans hi4).trans hi5) hi6
  have s6 := intervalIntegral.integral_add_adjacent_intervals
    (((((hi1.trans hi2).trans hi3).trans hi4).trans hi5).trans hi6) hi7
  linarith

/-! ### Part 5: Interval Bounds and Uniform Minor-Arc Integral Decay -/

private lemma integral_mid_bound {C_low c₂ t s : ℝ} (hC_low : 0 < C_low) (hc₂ : 0 < c₂)
    (hlow : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (1 + (divisorChainTailGen (realZ u)).re) / bre (2 * u) ≤ C_low * u ^ (1 / 2 : ℝ))
    (hasymp : ∀ u ∈ Set.Ioc (0 : ℝ) 1, (divisorChainGen (realZ u)).re ≤ c₂ * bre u)
    (ht : 0 < t) (ht1 : t ≤ 1 / 4) (hL : 480 ≤ Real.log (1 / t))
    (htL4 : t * (Real.log (1 / t)) ^ 4 ≤ 1 / 4) (hs : |s| = 1) :
    (∫ θ in (t * (Real.log (1 / t)) ^ (-(3 / 8 : ℝ)))..(t * Real.log (1 / t)),
        ‖divisorChainGen (arcZ t (s * θ))‖) ≤
      (3 * (4 * C_low + c₂ * ((Nat.factorial 8 : ℝ) * (6 * Real.pi ^ 2) ^ 8)) /
        Real.sqrt (Real.log (1 / t))) * (t / Real.sqrt (Real.log (1 / t))) * bre t := by
  set L : ℝ := Real.log (1 / t); have hL0 : 0 < L := by linarith
  obtain ⟨J₁, hJ₁_ub, hJ₁_lb⟩ := exists_nat_dyadic_scale ht (by linarith) htL4
  set δ : ℝ := t * L ^ (-(3 / 8 : ℝ)); set a : ℝ := t * L
  have hδ0 : 0 < δ := by positivity
  have hδa : δ ≤ a := by
    have := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤
      L) (by norm_num : -(3 / 8 : ℝ) ≤ 0)
    nlinarith
  set C_mid : ℝ := 3 * (4 * C_low + c₂ * ((Nat.factorial 8 : ℝ) * (6 * Real.pi ^ 2) ^ 8))
  have hB0 : 0 < bre t := lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal ht).2
  have hpt : ∀ θ ∈ Set.Icc δ a, ‖divisorChainGen (arcZ t (s * θ))‖ ≤ (C_mid / L ^ 2) * bre t := by
    intro θ hθ
    have hθ_abs : |s * θ| = θ := by rw [abs_mul, hs, one_mul, abs_of_pos (lt_of_lt_of_le hδ0 hθ.1)]
    have h1 := norm_divisorChainGen_unfold_le ht ht1 (s * θ) (J₁ + 1)
    have h2 := intermediate_sum_bound hC_low ht hL hJ₁_ub hlow (θ := s * θ)
    have h3 := intermediate_rem_bound hc₂ ht hL hJ₁_ub hJ₁_lb
      (by rw [hθ_abs]; exact hθ.1) (by rw [hθ_abs]; exact hθ.2) hasymp
    have hcomb : 3 * ((4 * C_low / L ^ 2) * bre t +
        (c₂ * ((Nat.factorial 8 : ℝ) * (6 * Real.pi ^ 2) ^ 8) / L ^ 2) * bre t) =
        (C_mid / L ^ 2) * bre t := by simp only [C_mid]; ring
    linarith
  have hint : IntervalIntegrable (fun θ ↦ ‖divisorChainGen (arcZ t (s * θ))‖)
      MeasureTheory.volume δ a :=
    ((continuous_divisorChainGen_arcZ ht).norm.comp
      (continuous_const.mul continuous_id)).intervalIntegrable δ a
  calc (∫ θ in δ..a, ‖divisorChainGen (arcZ t (s * θ))‖)
      ≤ ∫ _θ in δ..a, (C_mid / L ^ 2) * bre t :=
        intervalIntegral.integral_mono_on hδa hint intervalIntegrable_const hpt
    _ = (a - δ) * ((C_mid / L ^ 2) * bre t) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ a * ((C_mid / L ^ 2) * bre t) := by
      nlinarith [show 0 ≤ (C_mid / L ^ 2) * bre t by positivity]
    _ = (C_mid / Real.sqrt L) * (t / Real.sqrt L) * bre t := by
        simp only [a]; have hsq := Real.sq_sqrt hL0.le
        field_simp [hL0.ne', (Real.sqrt_pos.mpr hL0).ne']; rw [hsq]; ring

private lemma integral_inner_bound {C_low c₂ t s : ℝ} (hC_low : 0 < C_low) (hc₂ : 0 < c₂)
    (hlow : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (1 + (divisorChainTailGen (realZ u)).re) / bre (2 * u) ≤ C_low * u ^ (1 / 2 : ℝ))
    (hasymp : ∀ u ∈ Set.Ioc (0 : ℝ) 1, (divisorChainGen (realZ u)).re ≤ c₂ * bre u)
    (ht : 0 < t) (ht1 : t ≤ 1 / 4) (hL : 480 ≤ Real.log (1 / t))
    (ha_le : t * Real.log (1 / t) ≤ Real.pi / 2)
    (hsqrt_t : Real.sqrt t ≤ 8 / (Real.log (1 / t)) ^ 2)
    (hlog_4t : Real.log (4 / t) ≤ 2 * Real.log (1 / t)) (hs : |s| = 1) :
    (∫ θ in (t * Real.log (1 / t))..(Real.pi / 2), ‖divisorChainGen (arcZ t (s * θ))‖) ≤
      ((960 * C_low + 48 * c₂) / Real.sqrt (Real.log (1 / t))) *
        (t / Real.sqrt (Real.log (1 / t))) * bre t := by
  set L : ℝ := Real.log (1 / t); have hL0 : 0 < L := by linarith
  set a : ℝ := t * L; have ha0 : 0 < a := by positivity
  have hB0 : 0 < bre t := lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal ht).2
  have hpt : ∀ θ ∈ Set.Icc a (Real.pi / 2), ‖divisorChainGen (arcZ t (s * θ))‖ ≤
      (60 * C_low * t * Real.sqrt t * bre t) * θ⁻¹ + (48 * c₂ * t ^ 2 * bre t) * (θ ^ 2)⁻¹ := by
    intro θ hθ
    have hθ0 : 0 < θ := lt_of_lt_of_le ha0 hθ.1
    have hθ_abs : |s * θ| = θ := by rw [abs_mul, hs, one_mul, abs_of_pos hθ0]
    have h := outer_minor_arc_pointwise_inner hC_low hc₂ hlow hasymp ht ht1
      (by rw [hθ_abs]; exact hθ0) (by rw [hθ_abs]; exact hθ.2)
    rw [hθ_abs] at h; linarith
  have hint_g : IntervalIntegrable (fun θ ↦ ‖divisorChainGen (arcZ t (s * θ))‖)
      MeasureTheory.volume a (Real.pi / 2) :=
    ((continuous_divisorChainGen_arcZ ht).norm.comp
      (continuous_const.mul continuous_id)).intervalIntegrable a (Real.pi / 2)
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ θ⁻¹) MeasureTheory.volume a (Real.pi / 2) :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id fun x hx ↦ by
      rw [Set.uIcc_of_le ha_le] at hx; linarith [hx.1])
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ (θ ^ 2)⁻¹) MeasureTheory.volume a (Real.pi / 2) :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun x hx ↦ by
      rw [Set.uIcc_of_le ha_le] at hx; have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1; positivity)
  have hmono := intervalIntegral.integral_mono_on ha_le hint_g
    ((hint1.const_mul _).add (hint2.const_mul _)) hpt
  rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_Icc ha0 ha_le] at hmono
  have hlog_le : Real.log ((Real.pi / 2) / a) ≤ 2 * L :=
    le_trans (Real.log_le_log (by positivity)
      ((div_le_div_iff₀ ha0 ht).mpr (by simp only [a]; nlinarith [Real.pi_lt_four]))) hlog_4t
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have hterm1 : 60 * C_low * t * Real.sqrt t * bre t * Real.log ((Real.pi / 2) / a) ≤
      (960 * C_low / Real.sqrt L) * (t / Real.sqrt L) * bre t := by
    have h1 := mul_le_mul (by nlinarith [show 0 ≤ 60 * C_low * t * bre t by positivity] :
      60 * C_low * t * Real.sqrt t * bre t ≤ 60 * C_low * t * (8 / L ^ 2) * bre t)
      hlog_le (Real.log_nonneg ((one_le_div ha0).mpr ha_le)) (by positivity)
    have heq : 60 * C_low * t * (8 / L ^ 2) * bre t * (2 * L) =
        (960 * C_low / Real.sqrt L) * (t / Real.sqrt L) * bre t := by
      field_simp [hL0.ne', (Real.sqrt_pos.mpr hL0).ne']; nlinarith
    linarith
  have hterm2 : 48 * c₂ * t ^ 2 * bre t * (∫ θ in a..(Real.pi / 2), (θ ^ 2)⁻¹) ≤
      (48 * c₂ / Real.sqrt L) * (t / Real.sqrt L) * bre t := by
    have h1 := mul_le_mul_of_nonneg_left (integral_inv_sq_le ha0 ha_le)
      (by positivity : 0 ≤ 48 * c₂ * t ^ 2 * bre t)
    have heq : 48 * c₂ * t ^ 2 * bre t * a⁻¹ =
        (48 * c₂ / Real.sqrt L) * (t / Real.sqrt L) * bre t := by
      simp only [a]; field_simp [ht.ne', hL0.ne', (Real.sqrt_pos.mpr hL0).ne']; nlinarith
    linarith
  have hsum_eq : (960 * C_low / Real.sqrt L) * (t / Real.sqrt L) * bre t +
      (48 * c₂ / Real.sqrt L) * (t / Real.sqrt L) * bre t =
      ((960 * C_low + 48 * c₂) / Real.sqrt L) * (t / Real.sqrt L) * bre t := by ring
  linarith

private lemma integral_outer_bound {C_low c₂ t s : ℝ} (hC_low : 0 < C_low) (hc₂ : 0 < c₂)
    (hlow : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (1 + (divisorChainTailGen (realZ u)).re) / bre (2 * u) ≤ C_low * u ^ (1 / 2 : ℝ))
    (hasymp : ∀ u ∈ Set.Ioc (0 : ℝ) 1, (divisorChainGen (realZ u)).re ≤ c₂ * bre u)
    (ht : 0 < t) (ht1 : t ≤ 1 / 4) (hL : 480 ≤ Real.log (1 / t))
    (ht_le_L2 : t ≤ 2 / (Real.log (1 / t)) ^ 2)
    (hsqrt_t : Real.sqrt t ≤ 8 / (Real.log (1 / t)) ^ 2)
    (hlog_4t : Real.log (4 / t) ≤ 2 * Real.log (1 / t)) (hs : |s| = 1) :
    (∫ θ in (Real.pi / 2)..Real.pi, ‖divisorChainGen (arcZ t (s * θ))‖) ≤
      ((240 * C_low + 96 * c₂) / Real.sqrt (Real.log (1 / t))) *
        (t / Real.sqrt (Real.log (1 / t))) * bre t := by
  set L : ℝ := Real.log (1 / t); have hL0 : 0 < L := by linarith
  have hpi2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hB0 : 0 < bre t := lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal ht).2
  have hpt : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ‖divisorChainGen (arcZ t (s * θ))‖ ≤
      15 * C_low * t * Real.sqrt t * bre t + (24 * c₂ * t ^ 2 * bre t) * (t + (Real.pi - θ))⁻¹ := by
    intro θ hθ
    have hθ_abs : |s * θ| = θ := by
      rw [abs_mul, hs, one_mul, abs_of_pos (by linarith [Real.pi_pos, hθ.1])]
    have h := outer_minor_arc_pointwise_outer hC_low hc₂ hlow hasymp ht ht1
      (by rw [hθ_abs]; exact hθ.1) (by rw [hθ_abs]; exact hθ.2)
    rw [hθ_abs] at h; linarith
  have hint_g : IntervalIntegrable (fun θ ↦ ‖divisorChainGen (arcZ t (s * θ))‖)
      MeasureTheory.volume (Real.pi / 2) Real.pi :=
    ((continuous_divisorChainGen_arcZ ht).norm.comp
      (continuous_const.mul continuous_id)).intervalIntegrable (Real.pi / 2) Real.pi
  have hint_sh : IntervalIntegrable (fun θ : ℝ ↦ (t + (Real.pi - θ))⁻¹)
      MeasureTheory.volume (Real.pi / 2) Real.pi :=
    ContinuousOn.intervalIntegrable (ContinuousOn.inv₀
      (continuousOn_const.add (continuousOn_const.sub continuousOn_id)) fun x hx ↦ by
        rw [Set.uIcc_of_le hpi2] at hx; linarith [hx.2])
  have hmono := intervalIntegral.integral_mono_on hpi2 hint_g
    (intervalIntegrable_const.add (hint_sh.const_mul _)) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint_sh.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_inv_shift ht] at hmono
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have hterm1 : (Real.pi - Real.pi / 2) * (15 * C_low * t * Real.sqrt t * bre t) ≤
      (240 * C_low / Real.sqrt L) * (t / Real.sqrt L) * bre t := by
    have h1 := mul_le_mul (by linarith [Real.pi_lt_four] : Real.pi - Real.pi / 2 ≤ 2)
      (by nlinarith [show 0 ≤ 15 * C_low * t * bre t by positivity] :
        15 * C_low * t * Real.sqrt t * bre t ≤ 15 * C_low * t * (8 / L ^ 2) * bre t)
      (by positivity) zero_le_two
    have h2 : 2 * (15 * C_low * t * (8 / L ^ 2) * bre t) = 240 * C_low * t * bre t / L ^ 2 := by
      ring
    have heq : (240 * C_low / Real.sqrt L) * (t / Real.sqrt L) * bre t =
        240 * C_low * t * bre t / L := by
      field_simp [hL0.ne', (Real.sqrt_pos.mpr hL0).ne']; nlinarith
    have hdiv : 240 * C_low * t * bre t / L ^ 2 ≤ 240 * C_low * t * bre t / L :=
      div_le_div_of_nonneg_left (by positivity) hL0 (by nlinarith)
    linarith
  have hterm2 : 24 * c₂ * t ^ 2 * bre t * Real.log ((t + Real.pi / 2) / t) ≤
      (96 * c₂ / Real.sqrt L) * (t / Real.sqrt L) * bre t := by
    have hlog_sh : Real.log ((t + Real.pi / 2) / t) ≤ 2 * L :=
      le_trans (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) ht.le)) hlog_4t
    have h1 := mul_le_mul (by nlinarith [show 0 ≤ 24 * c₂ * t * bre t by positivity] :
        24 * c₂ * t ^ 2 * bre t ≤ 24 * c₂ * (t * (2 / L ^ 2)) * bre t) hlog_sh
      (Real.log_nonneg ((one_le_div ht).mpr (by linarith [Real.pi_pos]))) (by positivity)
    have heq : 24 * c₂ * (t * (2 / L ^ 2)) * bre t * (2 * L) =
        (96 * c₂ / Real.sqrt L) * (t / Real.sqrt L) * bre t := by
      field_simp [hL0.ne', (Real.sqrt_pos.mpr hL0).ne']; nlinarith
    linarith
  have hsum_eq : (240 * C_low / Real.sqrt L) * (t / Real.sqrt L) * bre t +
      (96 * c₂ / Real.sqrt L) * (t / Real.sqrt L) * bre t =
      ((240 * C_low + 96 * c₂) / Real.sqrt L) * (t / Real.sqrt L) * bre t := by ring
  linarith

/-- Uniform minor-arc integral decay for `divisorChainGen (exp (-t + I * θ))` on
`t * (log (1 / t)) ^ (-3 / 8) ≤ |θ| ≤ π`: the integral over the minor arcs is
`o((t / √(log (1 / t))) * Re (binaryPartitionGen (exp (-t))))` as `t → 0⁺`. -/
theorem exists_divisorChainGen_minor_arc_integral_bound :
    ∀ ε > (0 : ℝ), ∃ t₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      (∫ θ in (-Real.pi)..(Real.pi),
        if t * (Real.log (1 / t)) ^ (-(3 / 8 : ℝ)) ≤ |θ| then
          ‖divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ))‖
        else 0) ≤
        ε * (t / Real.sqrt (Real.log (1 / t))) *
          (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re := by
  intro ε hε
  obtain ⟨C_low, hC_low, hlow⟩ := exists_one_add_divisorChainTailGen_div_le
  obtain ⟨_c₁, _hc₁, c₂, hc₂, hasymp⟩ := exists_divisorChainGen_asymp_binaryPartitionGen
  have hlow' : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (1 + (divisorChainTailGen (realZ u)).re) / bre (2 * u) ≤ C_low * u ^ (1 / 2 : ℝ) :=
    fun u hu ↦ by simpa only [realZ, bre, Complex.ofReal_mul, Complex.ofReal_ofNat] using hlow u hu
  have hasymp' : ∀ u ∈ Set.Ioc (0 : ℝ) 1, (divisorChainGen (realZ u)).re ≤ c₂ * bre u :=
    fun u hu ↦ (hasymp u hu).2
  set C_mid : ℝ := 3 * (4 * C_low + c₂ * ((Nat.factorial 8 : ℝ) * (6 * Real.pi ^ 2) ^ 8))
  set K : ℝ := 2 * C_mid + 2400 * C_low + 288 * c₂; have hK0 : 0 < K := by positivity
  set L₀ : ℝ := max 480 ((K / ε) ^ 2 + 1); set t₀ : ℝ := Real.exp (-L₀)
  refine ⟨t₀, ⟨Real.exp_pos _, ?_⟩, fun t ht ↦ ?_⟩
  · have h1 : (2 : ℝ) < Real.exp L₀ := by
      linarith [Real.add_one_le_exp L₀, le_max_left 480 ((K / ε) ^ 2 + 1)]
    rw [show t₀ = (Real.exp L₀)⁻¹ by exact Real.exp_neg L₀, one_div]
    exact inv_strictAnti₀ zero_lt_two h1
  · set L : ℝ := Real.log (1 / t); have ht0 : 0 < t := ht.1
    have hL_gt : L₀ < L := by
      have hlt : t * Real.exp L₀ < 1 := by
        have h := ht.2
        rw [show t₀ = 1 / Real.exp L₀ by dsimp [t₀]; rw [Real.exp_neg, one_div]] at h
        exact (lt_div_iff₀ (Real.exp_pos L₀)).mp h
      have h2 := Real.log_lt_log (Real.exp_pos L₀)
        ((lt_div_iff₀ ht0).mpr (by linarith : Real.exp L₀ * t < 1))
      rwa [Real.log_exp] at h2
    have hL_ge : 480 ≤ L := le_trans (le_max_left _ _) hL_gt.le; have hL0 : 0 < L := by linarith
    have ht_eq : t = Real.exp (-L) := by
      rw [show -L = Real.log t by simp only [L, one_div, Real.log_inv, neg_neg], Real.exp_log ht0]
    have htL4 : t * L ^ 4 ≤ 1 / 4 := by
      rw [ht_eq]; have h := exp_neg_mul_pow_le hL0 4
      have hfac : ((Nat.factorial (4 + 1) : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [hfac] at h
      exact le_trans h ((div_le_iff₀ hL0).mpr (by linarith))
    have ht1 : t ≤ 1 / 4 := by nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ L) (n := 4)]
    have ha_le : t * L ≤ Real.pi / 2 := by
      have : L ≤ L ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [Real.pi_gt_three, show t * L ≤ 1 / 4 by nlinarith]
    have hδa : t * L ^ (-(3 / 8 : ℝ)) ≤ t * L := by
      have := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ L)
        (by norm_num : -(3 / 8 : ℝ) ≤ 0)
      nlinarith
    have hsqrt_t : Real.sqrt t ≤ 8 / L ^ 2 := by
      rw [ht_eq, Real.sqrt_eq_rpow, ← Real.exp_mul, show -L * (1 / 2 : ℝ) = -(L / 2) by ring]
      have h := Real.pow_div_factorial_le_exp (L / 2) (by linarith) 2
      rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial]] at h
      rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hlog_4t : Real.log (4 / t) ≤ 2 * L := by
      rw [show (4 : ℝ) / t = 4 * (1 / t) by ring, Real.log_mul (by norm_num) (by positivity)]
      have h4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) =
          2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      linarith
    have ht_le_L2 : t ≤ 2 / L ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith : t * L ^ 2 ≤ 2)
    have hsplit := integral_minor_arc_split (continuous_divisorChainGen_arcZ ht0).norm
      (by positivity : 0 < t * L ^ (-(3 / 8 : ℝ))) hδa ha_le
    have hm1 := integral_mid_bound hC_low hc₂ hlow' hasymp' ht0 ht1 hL_ge htL4 (s :=
      1) (by norm_num)
    have hm2 := integral_mid_bound hC_low hc₂ hlow' hasymp' ht0 ht1 hL_ge htL4 (s :=
      -1) (by norm_num)
    have hi1 := integral_inner_bound hC_low hc₂ hlow' hasymp' ht0 ht1 hL_ge ha_le hsqrt_t hlog_4t
      (s := 1) (by norm_num)
    have hi2 := integral_inner_bound hC_low hc₂ hlow' hasymp' ht0 ht1 hL_ge ha_le hsqrt_t hlog_4t
      (s := -1) (by norm_num)
    have ho1 := integral_outer_bound hC_low hc₂ hlow' hasymp' ht0 ht1 hL_ge ht_le_L2 hsqrt_t hlog_4t
      (s := 1) (by norm_num)
    have ho2 := integral_outer_bound hC_low hc₂ hlow' hasymp' ht0 ht1 hL_ge ht_le_L2 hsqrt_t hlog_4t
      (s := -1) (by norm_num)
    simp only [one_mul, neg_one_mul] at hm1 hm2 hi1 hi2 ho1 ho2
    have hK_le : K / Real.sqrt L ≤ ε := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hL0)]
      have hsq_lt : (K / ε) ^ 2 < L :=
        lt_of_le_of_lt (by linarith [le_max_right 480 ((K / ε) ^ 2 + 1)]) hL_gt
      have hsqrt_gt : K / ε < Real.sqrt L := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤
          K / ε)]; exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
      rw [mul_comm]
      exact ((div_lt_iff₀ hε).mp hsqrt_gt).le
    have hB0 : 0 < bre t := lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal ht0).2
    have htot : (∫ θ in (-Real.pi)..Real.pi,
        if t * L ^ (-(3 / 8 : ℝ)) ≤ |θ| then ‖divisorChainGen (arcZ t θ)‖ else 0) ≤
        (K / Real.sqrt L) * (t / Real.sqrt L) * bre t := by
      rw [hsplit]
      have hK_eq : (C_mid / Real.sqrt L) * (t / Real.sqrt L) * bre t +
          (C_mid / Real.sqrt L) * (t / Real.sqrt L) * bre t +
          ((960 * C_low + 48 * c₂) / Real.sqrt L) * (t / Real.sqrt L) * bre t +
          ((960 * C_low + 48 * c₂) / Real.sqrt L) * (t / Real.sqrt L) * bre t +
          ((240 * C_low + 96 * c₂) / Real.sqrt L) * (t / Real.sqrt L) * bre t +
          ((240 * C_low + 96 * c₂) / Real.sqrt L) * (t / Real.sqrt L) * bre t =
          (K / Real.sqrt L) * (t / Real.sqrt L) * bre t := by simp only [K]; ring
      dsimp only [L, C_mid] at hK_eq ⊢
      linarith
    exact le_trans htot (by nlinarith [show 0 ≤ (t / Real.sqrt L) * bre t by positivity])

end Nat
