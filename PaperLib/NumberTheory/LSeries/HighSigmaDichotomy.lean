module

public import PaperLib.NumberTheory.LFunctions.InghamDichotomy
public import PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletFourthMoment
import PaperLib.NumberTheory.LFunctions.InghamContour
import PaperLib.NumberTheory.LFunctions.InghamZeroDetection
import PaperLib.NumberTheory.LSeries.DirichletLargeValues
import PaperLib.NumberTheory.LSeries.DivisorPowerBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# High-Sigma Zero-Detection Dichotomy and Class II Fourth-Moment Bound

This module establishes the shared zero-detection dichotomy and $O(1)$ Class~II fourth-moment
estimate near $\sigma = 1$ for complex Dirichlet $L$-functions modulo $l \ge 1$, under standard
Lean axioms:

1. `PaperLib.DirichletCharacter.highSigma_zero_dichotomy`: for $7/8 \le \sigma < 1$, every zero
$\rho$
   with $\sigma \le \mathrm{Re}\,\rho < 1$ and $|\mathrm{Im}\,\rho| \le T$ (away from the
   principal pole) is detected either by a large mollified Dirichlet polynomial on
   $(X, Y_1]$ with $X = \lceil Q^{1/20}\rceil_+$, $Y = Q^{4/5}$,
   $Y_1 = \lfloor Q^{81/100}\rfloor_+$ or by a Gaussian-weighted critical-line integral.
2. `PaperLib.DirichletCharacter.exists_typeII_one_separated_bound`: every $1$-separated family of
Class~II
   zeros across all characters modulo $l$ has total cardinality $O(1)$.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory intervalIntegral DirichletCharacter PaperLib
open scoped Topology

namespace PaperLib.DirichletCharacter

/-! ### Section 1: Elementary mollifier estimate -/

private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by ring, Real.exp_neg]
    calc (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 := by norm_num
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

private lemma norm_truncatedMoebiusMollifier_half_le {l : ℕ} (χ : DirichletCharacter ℂ l)
    (X : ℕ) (t : ℝ) :
    ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * Real.sqrt (X : ℝ) := by
  rw [truncatedMoebiusMollifier_def]
  calc ‖∑ m ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius m : ℂ) * χ m *
            (m : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ ∑ m ∈ Finset.Icc 1 X,
          ‖(ArithmeticFunction.moebius m : ℂ) * χ m *
            (m : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 X, (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmu : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
          rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        have hpow : ‖(m : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ =
            (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hm1)]
          simp
        rw [norm_mul, norm_mul, hpow]
        calc ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖χ m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ 1 * 1 * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
              gcongr; exact χ.norm_le_one m
          _ = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ 2 * Real.sqrt (X : ℝ) := sum_Icc_rpow_neg_half_le X

/-! ### Section 2: General high-sigma zero-detection dichotomy (`7/8 ≤ σ < 1`) -/

private lemma cpow_neg_mul_cpow_eq_div_cpow_neg {n : ℕ} (hn : 1 ≤ n) {Y : ℝ} (hY : 0 < Y)
    (w : ℂ) :
    (n : ℂ) ^ (-w) * (Y : ℂ) ^ w = (((n : ℝ) / Y : ℝ) : ℂ) ^ (-w) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_pos : 0 < (n : ℝ) / Y := div_pos hn_pos hY
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hY_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hdiv_ne : (((n : ℝ) / Y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdiv_pos.ne'
  rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hY_ne,
    Complex.cpow_def_of_ne_zero hdiv_ne, ← Complex.exp_add, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hY.le,
    ← Complex.ofReal_log hdiv_pos.le, Real.log_div hn_pos.ne' hY.ne']
  congr 1; push_cast; ring

private lemma highSigma_right_line_expansion {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {X Y₁ : ℕ} (hX : 1 ≤ X) (hXY : X ≤ Y₁) {Y : ℝ} (hY : 1 ≤ Y) {ρ : ℂ} (hρ : 1 / 2 ≤ ρ.re) :
    (2 * (Real.pi : ℂ))⁻¹ *
        (∫ t : ℝ,
          χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
              ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      inghamSmoothingWeight Y⁻¹ +
        (∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)) +
        ∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0 := by
  have hY_pos : 0 < Y := by linarith
  let w : ℝ → ℂ := fun t ↦ (2 : ℂ) + (t : ℂ) * Complex.I
  let K : ℝ → ℂ := fun t ↦ (Complex.exp (w t ^ 2) / w t) * (Y : ℂ) ^ w t
  let a : ℕ → ℂ := fun n ↦
    (∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)) * χ n
  let F : ℕ → ℝ → ℂ := fun n t ↦
    if X < n then a n * (n : ℂ) ^ (-(ρ + w t)) * K t else 0
  have hK_int : Integrable K := by
    simpa only [K, w, Complex.ofReal_ofNat] using
      integrable_gaussianMellinKernel hY_pos (c := 2) (by norm_num)
  have hK_bd : ∀ t : ℝ, ‖K t‖ ≤ (Real.exp 4 * Y ^ 2 / 2) * Real.exp (-t ^ 2) := fun t ↦ by
    have h := norm_gaussianMellinKernel_le hY_pos (c := 2) (by norm_num) t
    simpa only [K, w, Complex.ofReal_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ 2 = 4 by norm_num, Real.rpow_two] using h
  have hF_bd : ∀ n : ℕ, ∀ t : ℝ,
      ‖F n t‖ ≤ (if X < n then
        (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-t ^ 2) else 0) := by
    intro n t
    by_cases hn : X < n
    · have hn1 : 1 ≤ n := by omega
      have hre : (ρ + w t).re = ρ.re + 2 := by simp [w]
      have ha_bd : ‖a n‖ ≤ (n : ℝ) := by
        dsimp only [a]; rw [norm_mul]
        calc ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ * ‖χ n‖
            ≤ (n.divisors.card : ℝ) * 1 :=
              mul_le_mul (norm_inghamCoeff_divisor_part_le X n) (χ.norm_le_one n)
                (norm_nonneg _) (Nat.cast_nonneg _)
          _ ≤ (n : ℝ) := by rw [mul_one]; exact Nat.cast_le.mpr (Nat.card_divisors_le_self n)
      have hnp : ‖(n : ℂ) ^ (-(ρ + w t))‖ ≤ (n : ℝ) ^ (-5 / 2 : ℝ) := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn1), neg_re, hre]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      have hpow_eq : (n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        calc (n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + (-5 / 2 : ℝ)) := (Real.rpow_add hnpos _ _).symm
          _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
          _ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hnpos.le _
      simp only [F, hn, ↓reduceIte, norm_mul]
      calc ‖a n‖ * ‖(n : ℂ) ^ (-(ρ + w t))‖ * ‖K t‖
          ≤ ((n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ)) * ((Real.exp 4 * Y ^ 2 / 2) * Real.exp (-t ^ 2)) :=
            mul_le_mul (mul_le_mul ha_bd hnp (norm_nonneg _) (Nat.cast_nonneg n))
              (hK_bd t) (norm_nonneg _) (by positivity)
        _ = (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-t ^ 2) := by
            rw [hpow_eq]; ring
    · simp only [F, hn, ↓reduceIte, norm_zero, le_refl]
  have hw_cont : Continuous w := by fun_prop
  have hK_cont : Continuous K :=
    (Continuous.div (Complex.continuous_exp.comp (hw_cont.pow 2)) hw_cont fun t h0 ↦ by
      have := congrArg Complex.re h0; simp [w] at this).mul
      (continuous_iff_continuousAt.mpr fun t ↦
        (DifferentiableAt.const_cpow differentiableAt_id
          (Or.inl (Complex.ofReal_ne_zero.mpr hY_pos.ne'))).continuousAt.comp hw_cont.continuousAt)
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦ by
    by_cases hn : X < n
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hF_eq : F n = fun t ↦ a n * (n : ℂ) ^ (-(ρ + w t)) * K t := funext fun t ↦ by
        simp only [F, hn, ↓reduceIte]
      rw [hF_eq]
      refine (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)).mul hK_cont
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hn_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    · simp only [F, hn, ↓reduceIte]; exact continuous_const
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    have hgauss : Integrable fun t : ℝ ↦
        (if X < n then (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ else 0) *
          Real.exp (-t ^ 2) := by
      simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
    refine hgauss.mono' (hF_cont n).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have h1 := hF_bd n t
    split_ifs at h1 ⊢ <;> simpa using h1
  have hgauss_val : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hF_sum_norm : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ := by
    have hmaj : Summable fun n : ℕ ↦
        (Real.exp 4 * Y ^ 2 / 2 * Real.sqrt Real.pi) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hmaj
    by_cases hn : X < n
    · have hgauss_int : Integrable fun t : ℝ ↦
          ((Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * Real.exp (-t ^ 2) := by
        simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
      calc ∫ t : ℝ, ‖F n t‖
          ≤ ∫ t : ℝ, ((Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
              Real.exp (-t ^ 2) :=
            MeasureTheory.integral_mono (hF_int n).norm hgauss_int fun t ↦ by
              have h1 := hF_bd n t; simp only [hn, ↓reduceIte] at h1; exact h1
        _ = (Real.exp 4 * Y ^ 2 / 2 * Real.sqrt Real.pi) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [MeasureTheory.integral_const_mul, hgauss_val]; ring
    · simp only [F, hn, ↓reduceIte, norm_zero, MeasureTheory.integral_zero]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hpt : ∀ t : ℝ,
      χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) * K t =
        K t + ∑' n : ℕ, F n t := fun t ↦ by
    have hre : 1 < (ρ + w t).re := by simp [w]; linarith
    have hconv := LFunction_mul_truncatedMoebiusMollifier_sub_one_eq χ hX hre
    have hL_eq : χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) =
        1 + ∑' n : ℕ, if X < n then a n * (n : ℂ) ^ (-(ρ + w t)) else 0 :=
      eq_add_of_sub_eq' (by simpa only [add_comm (1 : ℂ), a] using hconv)
    rw [hL_eq, add_mul, one_mul]
    congr 1
    rw [← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]; split_ifs <;> simp
  have htsum_int : Integrable fun t : ℝ ↦ ∑' n : ℕ, F n t := by
    let S_32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
    have hS32_sum : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    have hL_cont : Continuous fun t : ℝ ↦ χ.LFunction (ρ + w t) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hne : ρ + w t ≠ 1 := fun h ↦ by
          have hre := congrArg Complex.re h
          simp only [w, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            Complex.one_re] at hre
          linarith
        exact ContinuousAt.comp (g := χ.LFunction)
          (differentiableAt_LFunction χ _ (.inl hne)).continuousAt
          (continuous_const.add hw_cont).continuousAt
    have hM_cont : Continuous fun t : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w t) := by
      have hfn : (fun t : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w t)) = fun t ↦
          ∑ m ∈ Finset.Icc 1 X,
            (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-(ρ + w t)) :=
        funext fun t ↦ truncatedMoebiusMollifier_def χ X (ρ + w t)
      rw [hfn]
      refine continuous_finsetSum _ fun m hm ↦ ?_
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hm).1])
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hm_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    have hsum_cont : Continuous fun t : ℝ ↦ ∑' n : ℕ, F n t := by
      rw [show (fun t : ℝ ↦ ∑' n : ℕ, F n t) =
          fun t ↦ χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) * K t - K t from
        funext fun t ↦ eq_sub_of_add_eq' (hpt t).symm]
      exact ((hL_cont.mul hM_cont).mul hK_cont).sub hK_cont
    have hdom_int : Integrable fun t : ℝ ↦
        (Real.exp 4 * Y ^ 2 / 2 * S_32) * Real.exp (-t ^ 2) := by
      simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
    refine hdom_int.mono' hsum_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have hterm_bd : ∀ n : ℕ, ‖F n t‖ ≤
        (Real.exp 4 * Y ^ 2 / 2 * Real.exp (-t ^ 2)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun n ↦ by
      have h1 := hF_bd n t
      split_ifs at h1
      · exact h1.trans_eq (by ring)
      · exact h1.trans (by positivity)
    have hsumm_t : Summable fun n : ℕ ↦ ‖F n t‖ :=
      (hS32_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
    calc ‖∑' n : ℕ, F n t‖ ≤ ∑' n : ℕ, ‖F n t‖ := norm_tsum_le_tsum_norm hsumm_t
      _ ≤ ∑' n : ℕ, (Real.exp 4 * Y ^ 2 / 2 * Real.exp (-t ^ 2)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          hsumm_t.tsum_le_tsum hterm_bd (hS32_sum.mul_left _)
      _ = (Real.exp 4 * Y ^ 2 / 2 * S_32) * Real.exp (-t ^ 2) := by rw [tsum_mul_left]; ring
  have hexchange : ∑' n : ℕ, ∫ t : ℝ, F n t = ∫ t : ℝ, ∑' n : ℕ, F n t :=
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hterm_eq : ∀ n : ℕ, (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F n t) =
      if X < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0 := fun n ↦ by
    by_cases hn : X < n
    · have hn1 : 1 ≤ n := by omega
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hF_rw : (fun t : ℝ ↦ F n t) = fun t ↦
          (a n * (n : ℂ) ^ (-ρ)) *
            ((Complex.exp (w t ^ 2) / w t) * (((n : ℝ) / Y : ℝ) : ℂ) ^ (-w t)) := by
        ext t
        simp only [F, hn, ↓reduceIte, K]
        rw [show -(ρ + w t) = -ρ + (-w t) by ring, Complex.cpow_add _ _ hn_ne,
          ← cpow_neg_mul_cpow_eq_div_cpow_neg hn1 hY_pos (w t)]
        ring
      rw [hF_rw, MeasureTheory.integral_const_mul, inghamCoeff_def, inghamSmoothingWeight_def]
      simp only [hn, ↓reduceIte, a, w]; ring
    · simp only [F, hn, ↓reduceIte, MeasureTheory.integral_zero, mul_zero]
  have htsum_int_summ : Summable fun n : ℕ ↦ (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F n t) :=
    (hF_sum_norm.of_norm_bounded fun n ↦
      MeasureTheory.norm_integral_le_integral_norm (F n)).mul_left _
  let c : ℕ → ℂ := fun n ↦ inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)
  have hc_summ : Summable fun n : ℕ ↦ if X < n then c n else 0 := htsum_int_summ.congr hterm_eq
  have hfin_summ : Summable fun n : ℕ ↦ if n ∈ Finset.Ioc X Y₁ then c n else 0 :=
    summable_of_ne_finset_zero (s := Finset.Ioc X Y₁) fun _ h ↦ by simp [h]
  have hsplit_pt : ∀ n : ℕ,
      (if X < n then c n else 0) =
        (if n ∈ Finset.Ioc X Y₁ then c n else 0) + (if Y₁ < n then c n else 0) := fun n ↦ by
    by_cases h1 : X < n <;> by_cases h2 : n ≤ Y₁
    · simp [Finset.mem_Ioc, h1, h2, not_lt.mpr h2]
    · simp [Finset.mem_Ioc, h1, h2, Nat.lt_of_not_le h2]
    · simp [Finset.mem_Ioc, h1, h2, not_lt.mpr h2]
    · omega
  have htail_summ : Summable fun n : ℕ ↦ if Y₁ < n then c n else 0 := by
    have hsub : (fun n : ℕ ↦ if Y₁ < n then c n else 0) =
        fun n ↦ (if X < n then c n else 0) - (if n ∈ Finset.Ioc X Y₁ then c n else 0) :=
      funext fun n ↦ eq_sub_of_add_eq' (hsplit_pt n).symm
    rw [hsub]; exact hc_summ.sub hfin_summ
  have hW_inv : (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, K t = inghamSmoothingWeight Y⁻¹ := by
    rw [inghamSmoothingWeight_eq_integral_inv (inv_pos.mpr hY_pos), inv_inv]
  have hint_split : (∫ t : ℝ,
      χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ, K t) + ∫ t : ℝ, ∑' n : ℕ, F n t := by
    rw [← MeasureTheory.integral_add hK_int htsum_int]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun t ↦ by simpa only [w, K, mul_assoc] using hpt t)
  have hfin_eq : (∑' n : ℕ, if n ∈ Finset.Ioc X Y₁ then c n else 0) =
      ∑ n ∈ Finset.Ioc X Y₁, c n := by
    rw [tsum_eq_sum (s := Finset.Ioc X Y₁) fun n hn ↦ by simp [hn]]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  rw [hint_split, mul_add, hW_inv, ← hexchange, ← tsum_mul_left]
  simp_rw [hterm_eq]
  rw [show (fun n : ℕ ↦ if X < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0) =
      fun n ↦ if X < n then c n else 0 from rfl,
    funext hsplit_pt, hfin_summ.tsum_add htail_summ, hfin_eq]
  simp only [c, add_assoc]

private lemma highSigma_tail_right_bound {l : ℕ} (χ : DirichletCharacter ℂ l) (X : ℕ)
    {Q : ℝ} (hQ : 1 ≤ Q) {ρ : ℂ} (hρ : 1 / 2 ≤ ρ.re) :
    let Y : ℝ := Q ^ (4 / 5 : ℝ)
    let Y₁ : ℕ := ⌊Q ^ (81 / 100 : ℝ)⌋₊
    let S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
    ‖∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖ ≤
      (Real.exp ((500 : ℝ) ^ 2) * S₂) * Q⁻¹ := by
  intro Y Y₁ S₂
  have hQ_pos : 0 < Q := by linarith
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hQ_pos _
  have hS2_sum : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  let c : ℕ → ℂ := fun n ↦ if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0
  have hterm : ∀ n : ℕ, ‖c n‖ ≤ (Real.exp ((500 : ℝ) ^ 2) * Q⁻¹) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
    intro n; dsimp only [c]
    split_ifs with hn
    · have hn1 : 1 ≤ n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hQn : Q ^ (81 / 100 : ℝ) < (n : ℝ) := Nat.lt_of_floor_lt hn
      have hdiv_le : ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ ≤
          (n : ℝ) :=
        (norm_inghamCoeff_divisor_part_le X n).trans
          (Nat.cast_le.mpr (Nat.card_divisors_le_self n))
      have hW_le := norm_inghamSmoothingWeight_div_le_rpow hY_pos hn1 (A := 500) (by norm_num)
      have hnp : ‖(n : ℂ) ^ (-ρ)‖ ≤ (n : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, neg_re]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      have hpow_n : (n : ℝ) * (n : ℝ) ^ (-500 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) =
          (n : ℝ) ^ (-(995 / 2 : ℝ)) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
        calc (n : ℝ) * (n : ℝ) ^ (-500 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-500 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) := by
              rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + (-500 : ℝ) + (-1 / 2 : ℝ)) := by
              rw [Real.rpow_add hnpos, Real.rpow_add hnpos]
          _ = (n : ℝ) ^ (-(995 / 2 : ℝ) + (-2 : ℝ)) := by congr 1; norm_num
          _ = (n : ℝ) ^ (-(995 / 2 : ℝ)) * (n : ℝ) ^ (-2 : ℝ) := Real.rpow_add hnpos _ _
          _ = (n : ℝ) ^ (-(995 / 2 : ℝ)) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
              rw [← Real.rpow_neg hnpos.le]
      have hQn_pow : (n : ℝ) ^ (-(995 / 2 : ℝ)) ≤ (Q ^ (81 / 100 : ℝ)) ^ (-(995 / 2 : ℝ)) := by
        rw [Real.rpow_neg hnpos.le, Real.rpow_neg (Real.rpow_nonneg hQ_pos.le _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hQ_pos _) _)
          (Real.rpow_le_rpow (Real.rpow_nonneg hQ_pos.le _) hQn.le (by norm_num))
      have hQ_exp : Y ^ (500 : ℝ) * (Q ^ (81 / 100 : ℝ)) ^ (-(995 / 2 : ℝ)) ≤ Q⁻¹ := by
        dsimp only [Y]
        rw [← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul hQ_pos.le, ← Real.rpow_add hQ_pos,
          ← Real.rpow_neg_one Q]
        exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
      calc ‖inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖
          = ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ *
              ‖inghamSmoothingWeight ((n : ℝ) / Y)‖ * ‖χ n‖ * ‖(n : ℂ) ^ (-ρ)‖ := by
            rw [inghamCoeff_def, norm_mul, norm_mul, norm_mul]
        _ ≤ (n : ℝ) * (Real.exp ((500 : ℝ) ^ 2) * (Y / (n : ℝ)) ^ (500 : ℝ)) * 1 *
              (n : ℝ) ^ (-1 / 2 : ℝ) := by gcongr; exact χ.norm_le_one n
        _ = Real.exp ((500 : ℝ) ^ 2) * Y ^ (500 : ℝ) *
              ((n : ℝ) * (n : ℝ) ^ (-500 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ)) := by
            rw [Real.div_rpow hY_pos.le hnpos.le, Real.rpow_neg hnpos.le]; ring
        _ = Real.exp ((500 : ℝ) ^ 2) * (Y ^ (500 : ℝ) * (n : ℝ) ^ (-(995 / 2 : ℝ))) *
              ((n : ℝ) ^ (2 : ℝ))⁻¹ := by rw [hpow_n]; ring
        _ ≤ Real.exp ((500 : ℝ) ^ 2) *
              (Y ^ (500 : ℝ) * (Q ^ (81 / 100 : ℝ)) ^ (-(995 / 2 : ℝ))) *
              ((n : ℝ) ^ (2 : ℝ))⁻¹ := by gcongr
        _ ≤ Real.exp ((500 : ℝ) ^ 2) * Q⁻¹ * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by gcongr
    · simp only [norm_zero]; positivity
  have hsumm_norm : Summable fun n : ℕ ↦ ‖c n‖ :=
    (hS2_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖∑' n : ℕ, c n‖ ≤ ∑' n : ℕ, ‖c n‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, (Real.exp ((500 : ℝ) ^ 2) * Q⁻¹) * ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
        hsumm_norm.tsum_le_tsum hterm (hS2_sum.mul_left _)
    _ = (Real.exp ((500 : ℝ) ^ 2) * S₂) * Q⁻¹ := by rw [tsum_mul_left]; ring

private lemma highSigma_left_line_truncation {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {X : ℕ} {Q T Y σ C₀ A₀ B₀ : ℝ} (hC₀ : 0 < C₀) (hA₀ : 1 ≤ A₀) (hB₀ : 1 ≤ B₀)
    (hstrip_half : ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (t : ℝ),
      ‖ψ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₀ * (q : ℝ) ^ A₀ * (|t| + 4) ^ B₀)
    (hQ : 1 ≤ Q) (hlQ : (l : ℝ) ≤ Q) (hTQ : T ≤ Q) (hXQ : (X : ℝ) ≤ 2 * Q) (hY : 1 ≤ Y)
    (hσ_lo : 7 / 8 ≤ σ) {ρ : ℂ} (hρ_lo : σ ≤ ρ.re) (hρ_hi : ρ.re < 1) (hρ_im : |ρ.im| ≤ T) :
    let V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q)) + 2
    let C_tail : ℝ :=
      4 * (C₀ * (5 : ℝ) ^ B₀ * 2 * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2))
    ‖(2 * (Real.pi : ℂ))⁻¹ *
        ∫ v : ℝ,
          χ.LFunction (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            truncatedMoebiusMollifier χ X
              (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            (Complex.exp ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (4 * Real.exp 1 / (3 * Real.pi)) * Y ^ (1 / 2 - σ) *
        (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
          ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
          ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖) +
        (C_tail * (8 / 3 : ℝ)) * Q⁻¹ := by
  intro V₀ C_tail
  have hV₀_nonneg : 0 ≤ V₀ := by positivity
  have hY_pos : 0 < Y := by linarith
  let a : ℝ := 1 / 2 - ρ.re
  have ha_neg : a < 0 := by dsimp only [a]; linarith
  have ha_abs : (3 / 8 : ℝ) ≤ |a| := by
    have : (3 / 8 : ℝ) ≤ -a := by dsimp only [a]; linarith
    exact this.trans_eq (abs_of_neg ha_neg).symm
  have ha_sq : a ^ 2 ≤ 1 := by dsimp only [a]; nlinarith
  let w : ℝ → ℂ := fun v ↦ (a : ℂ) + (v : ℂ) * Complex.I
  have hρw_eq : ∀ v : ℝ, ρ + w v = (1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I := fun v ↦ by
    apply Complex.ext <;> simp [w, a]
  let L : ℝ → ℝ := fun t ↦ ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
  let M : ℝ → ℝ := fun t ↦
    ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
  let f : ℝ → ℂ := fun v ↦
    χ.LFunction (ρ + w v) * truncatedMoebiusMollifier χ X (ρ + w v) *
      (Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v
  have hw_cont : Continuous w := by fun_prop
  have hf_cont : Continuous f := by
    have hL_c : Continuous fun v : ℝ ↦ χ.LFunction (ρ + w v) :=
      continuous_iff_continuousAt.mpr fun v ↦ by
        have hne : ρ + w v ≠ 1 := fun h ↦ by
          rw [hρw_eq v] at h; have := congrArg Complex.re h; norm_num at this
        exact ContinuousAt.comp (g := χ.LFunction)
          (differentiableAt_LFunction χ (ρ + w v) (.inl hne)).continuousAt
          (continuous_const.add hw_cont).continuousAt
    have hM_c : Continuous fun v : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w v) := by
      rw [show (fun v : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w v)) = fun v ↦
          ∑ m ∈ Finset.Icc 1 X,
            (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-(ρ + w v)) from
        funext fun v ↦ truncatedMoebiusMollifier_def χ X (ρ + w v)]
      refine continuous_finsetSum _ fun m hm ↦ ?_
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hm).1])
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun v ↦ ?_)
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hm_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    have hK_c1 : Continuous fun v : ℝ ↦ Complex.exp (w v ^ 2) / w v :=
      Continuous.div (Complex.continuous_exp.comp (hw_cont.pow 2)) hw_cont fun v h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
        exact ha_neg.ne hre
    have hK_c2 : Continuous fun v : ℝ ↦ (Y : ℂ) ^ w v :=
      continuous_iff_continuousAt.mpr fun v ↦
        (DifferentiableAt.const_cpow differentiableAt_id
          (Or.inl (Complex.ofReal_ne_zero.mpr hY_pos.ne'))).continuousAt.comp hw_cont.continuousAt
    exact ((hL_c.mul hM_c).mul hK_c1).mul hK_c2
  have hK_bd : ∀ v : ℝ,
      ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ ≤
        Real.exp 1 * (8 / 3 : ℝ) * Y ^ a * Real.exp (-v ^ 2) := fun v ↦ by
    have hre : (w v).re = a := by simp [w]
    have him : (w v).im = v := by simp [w]
    have hw_ge : (3 / 8 : ℝ) ≤ ‖w v‖ :=
      ha_abs.trans (by simpa only [hre, Real.norm_eq_abs] using Complex.abs_re_le_norm (w v))
    have hw2_re : (w v ^ 2).re = a ^ 2 - v ^ 2 := by rw [sq, Complex.mul_re, hre, him]; ring
    have hexp_a : Real.exp (a ^ 2 - v ^ 2) ≤ Real.exp 1 * Real.exp (-v ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [norm_mul, norm_div, Complex.norm_exp, hw2_re,
      Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, hre]
    calc (Real.exp (a ^ 2 - v ^ 2) / ‖w v‖) * Y ^ a
        ≤ (Real.exp 1 * Real.exp (-v ^ 2) / (3 / 8 : ℝ)) * Y ^ a := by gcongr
      _ = Real.exp 1 * (8 / 3 : ℝ) * Y ^ a * Real.exp (-v ^ 2) := by ring
  have hL_bd : ∀ v : ℝ, L (ρ.im + v) ≤
      C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (1 + |v|) ^ B₀ := fun v ↦ by
    have hlQ' : (l : ℝ) ^ A₀ ≤ Q ^ A₀ := Real.rpow_le_rpow (Nat.cast_nonneg l) hlQ (by linarith)
    have h5Q : |ρ.im + v| + 4 ≤ (5 * Q) * (1 + |v|) := by
      have h1 : |ρ.im + v| ≤ Q + |v| := (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg v]
    have hpow : (|ρ.im + v| + 4) ^ B₀ ≤ (5 : ℝ) ^ B₀ * Q ^ B₀ * (1 + |v|) ^ B₀ := by
      calc (|ρ.im + v| + 4) ^ B₀
          ≤ ((5 * Q) * (1 + |v|)) ^ B₀ :=
            Real.rpow_le_rpow (by positivity) h5Q (by linarith)
        _ = (5 * Q) ^ B₀ * (1 + |v|) ^ B₀ := Real.mul_rpow (by positivity) (by positivity)
        _ = (5 : ℝ) ^ B₀ * Q ^ B₀ * (1 + |v|) ^ B₀ := by
            rw [Real.mul_rpow (by norm_num) (by linarith)]
    calc L (ρ.im + v) ≤ C₀ * (l : ℝ) ^ A₀ * (|ρ.im + v| + 4) ^ B₀ := hstrip_half χ (ρ.im + v)
      _ ≤ C₀ * Q ^ A₀ * ((5 : ℝ) ^ B₀ * Q ^ B₀ * (1 + |v|) ^ B₀) := by gcongr
      _ = C₀ * (5 : ℝ) ^ B₀ * (Q ^ A₀ * Q ^ B₀) * (1 + |v|) ^ B₀ := by ring
      _ = C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (1 + |v|) ^ B₀ := by
          rw [← Real.rpow_add (by linarith)]
  have hM_bd : ∀ v : ℝ, M (ρ.im + v) ≤ 2 * Q := fun v ↦
    (norm_truncatedMoebiusMollifier_le χ X (by simp)).trans hXQ
  have hf_norm_eq : ∀ v : ℝ, ‖f v‖ =
      L (ρ.im + v) * M (ρ.im + v) * ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ :=
    fun v ↦ by simp only [f, L, M, hρw_eq v, norm_mul, mul_assoc]
  have hB_exp : ∀ v : ℝ, (1 + |v|) ^ B₀ * Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤
      (⌈B₀⌉₊.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := fun v ↦ by
    set k : ℕ := ⌈B₀⌉₊
    have h1 : (1 + |v|) ^ B₀ ≤ (1 + |v|) ^ k :=
      Real.rpow_natCast _ k ▸ Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v])
        (Nat.le_ceil B₀)
    have h2 : (1 + |v|) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + |v|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (1 + |v|) (by positivity) k)).trans_eq (mul_comm _ _)
    have hq : 1 + |v| + (-(1 / 2 : ℝ) * v ^ 2) ≤ 2 + (-(1 / 4 : ℝ) * v ^ 2) := by
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      nlinarith [sq_nonneg (1 / 2 * |v| - 1)]
    calc (1 + |v|) ^ B₀ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)
        ≤ (k.factorial : ℝ) * Real.exp (1 + |v|) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * Real.exp (1 + |v| + (-(1 / 2 : ℝ) * v ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
  have hf_all_bd : ∀ v : ℝ,
      ‖f v‖ ≤ (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * (8 / 3 : ℝ) *
        ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) *
        Real.exp (-(1 / 4 : ℝ) * v ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := fun v ↦ by
    have hYa : Y ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY ha_neg.le
    have hexp_split : Real.exp (-v ^ 2) =
        Real.exp (-(1 / 2 : ℝ) * v ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hK1 : ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ ≤
        Real.exp 1 * (8 / 3 : ℝ) * 1 * Real.exp (-v ^ 2) :=
      (hK_bd v).trans (by gcongr)
    rw [hf_norm_eq v]
    calc L (ρ.im + v) * M (ρ.im + v) * ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖
        ≤ (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (1 + |v|) ^ B₀) * (2 * Q) *
            (Real.exp 1 * (8 / 3 : ℝ) * 1 * Real.exp (-v ^ 2)) :=
          mul_le_mul (mul_le_mul (hL_bd v) (hM_bd v) (norm_nonneg _) (by positivity)) hK1
            (norm_nonneg _) (by positivity)
      _ = (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * (8 / 3 : ℝ)) *
            ((1 + |v|) ^ B₀ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) *
            Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by rw [hexp_split]; ring
      _ ≤ (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * (8 / 3 : ℝ)) *
            ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) *
            Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB_exp v) (by positivity)) (Real.exp_pos _).le
      _ = _ := by ring
  have hf_int : Integrable f := by
    have hdom : Integrable fun v : ℝ ↦
        (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * (8 / 3 : ℝ) *
          ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
      simpa only [neg_mul] using
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    refine hdom.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
    have h2 : Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
    calc ‖f v‖ ≤ _ * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := hf_all_bd v
      _ ≤ _ * 1 := by gcongr
      _ = _ := mul_one _
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Ioc (a := -V₀) (b := V₀)) hf_int
  have hcore :
      ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v in Set.Ioc (-V₀) V₀, f v‖ ≤
        (4 * Real.exp 1 / (3 * Real.pi)) * Y ^ (1 / 2 - σ) *
          ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) := by
    have hYa : Y ^ a ≤ Y ^ (1 / 2 - σ) :=
      Real.rpow_le_rpow_of_exponent_le hY (by dsimp only [a]; linarith)
    have hbd_core : ∀ v : ℝ, ‖f v‖ ≤
        (Real.exp 1 * (8 / 3 : ℝ) * Y ^ (1 / 2 - σ)) *
          (Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v)) := fun v ↦ by
      have hK_c : ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ ≤
          Real.exp 1 * (8 / 3 : ℝ) * Y ^ (1 / 2 - σ) * Real.exp (-v ^ 2) :=
        (hK_bd v).trans (by gcongr)
      rw [hf_norm_eq v]
      calc L (ρ.im + v) * M (ρ.im + v) * ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖
          ≤ L (ρ.im + v) * M (ρ.im + v) * (Real.exp 1 * (8 / 3 : ℝ) * Y ^ (1 / 2 - σ) *
              Real.exp (-v ^ 2)) :=
            mul_le_mul_of_nonneg_left hK_c (by positivity)
        _ = (Real.exp 1 * (8 / 3 : ℝ) * Y ^ (1 / 2 - σ)) *
              (Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v)) := by ring
    have hg_cont : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) :=
      ((Real.continuous_exp.comp (continuous_pow 2).neg).mul
        ((continuous_norm_LFunction_half χ).comp (continuous_const.add continuous_id))).mul
        ((continuous_norm_truncatedMoebiusMollifier_half χ X).comp
          (continuous_const.add continuous_id))
    have hg_intOn : IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v))
        (Set.Ioc (-V₀) V₀) :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnorm_inv : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, hnorm_inv]
    calc (2 * Real.pi)⁻¹ * ‖∫ v in Set.Ioc (-V₀) V₀, f v‖
        ≤ (2 * Real.pi)⁻¹ * ∫ v in Set.Ioc (-V₀) V₀, ‖f v‖ := by
          gcongr; exact MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ (2 * Real.pi)⁻¹ * ∫ v in Set.Ioc (-V₀) V₀,
            (Real.exp 1 * (8 / 3 : ℝ) * Y ^ (1 / 2 - σ)) *
              (Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact MeasureTheory.setIntegral_mono_on hf_int.norm.integrableOn
            (hg_intOn.const_mul _) measurableSet_Ioc fun v _ ↦ hbd_core v
      _ = (4 * Real.exp 1 / (3 * Real.pi)) * Y ^ (1 / 2 - σ) *
            ∫ v in Set.Ioc (-V₀) V₀, Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) := by
          rw [MeasureTheory.integral_const_mul]; ring
      _ = (4 * Real.exp 1 / (3 * Real.pi)) * Y ^ (1 / 2 - σ) *
            ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
  have htail :
      ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v‖ ≤
        (C_tail * (8 / 3 : ℝ)) * Q⁻¹ := by
    have hnorm_inv : ‖(2 * (Real.pi : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have hexp_V₀ : Real.exp (-(1 / 2 : ℝ) * V₀ ^ 2) ≤ Q ^ (-(A₀ + B₀ + 3)) := by
      have harg_nn : 0 ≤ 2 * (A₀ + B₀ + 3) * Real.log (2 * Q) := by
        have := Real.log_nonneg (by linarith : 1 ≤ 2 * Q); positivity
      have hV₀_sq : 2 * (A₀ + B₀ + 3) * Real.log (2 * Q) ≤ V₀ ^ 2 := by
        have hsq : (Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q))) ^ 2 =
            2 * (A₀ + B₀ + 3) * Real.log (2 * Q) := Real.sq_sqrt harg_nn
        dsimp only [V₀]
        nlinarith [Real.sqrt_nonneg (2 * (A₀ + B₀ + 3) * Real.log (2 * Q))]
      calc Real.exp (-(1 / 2 : ℝ) * V₀ ^ 2)
          ≤ Real.exp (-(A₀ + B₀ + 3) * Real.log (2 * Q)) := Real.exp_le_exp.mpr (by linarith)
        _ = (2 * Q) ^ (-(A₀ + B₀ + 3)) := by
            rw [Real.rpow_def_of_pos (by linarith : 0 < 2 * Q), mul_comm]
        _ ≤ Q ^ (-(A₀ + B₀ + 3)) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
    have hQ_pow : Q ^ (A₀ + B₀) * (2 * Q) * Q ^ (-(A₀ + B₀ + 3)) ≤ 2 * Q⁻¹ := by
      have h1 : Q ^ (A₀ + B₀) * Q * Q ^ (-(A₀ + B₀ + 3)) = Q ^ (-2 : ℝ) := by
        calc Q ^ (A₀ + B₀) * Q * Q ^ (-(A₀ + B₀ + 3))
            = Q ^ (A₀ + B₀) * Q ^ (1 : ℝ) * Q ^ (-(A₀ + B₀ + 3)) := by rw [Real.rpow_one]
          _ = Q ^ ((A₀ + B₀) + 1 + (-(A₀ + B₀ + 3))) := by
              rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
          _ = Q ^ (-2 : ℝ) := by congr 1; ring
      have h2 : Q ^ (-2 : ℝ) ≤ Q⁻¹ := by
        rw [← Real.rpow_neg_one Q]
        exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
      linarith [show Q ^ (A₀ + B₀) * (2 * Q) * Q ^ (-(A₀ + B₀ + 3)) =
        2 * (Q ^ (A₀ + B₀) * Q * Q ^ (-(A₀ + B₀ + 3))) by ring]
    have hV₀_tail : ∀ v ∈ (Set.Ioc (-V₀) V₀)ᶜ,
        Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤ Q ^ (-(A₀ + B₀ + 3)) := fun v hv ↦ by
      have hV_le : V₀ ≤ |v| := by
        rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
        rcases hv with hv1 | hv2
        · exact (le_neg.mpr hv1).trans (neg_le_abs v)
        · exact hv2.le.trans (le_abs_self v)
      have hv2 : V₀ ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact sq_le_sq' (by linarith) hV_le
      exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_V₀
    let K_c : ℝ := C₀ * (5 : ℝ) ^ B₀ * 2 * Real.exp 1 *
      ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2) * (8 / 3 : ℝ) * Q⁻¹
    have hgauss4_int : Integrable fun v : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    have hgauss4_val : ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) ≤ 4 := by
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 : ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) = 2 * Real.sqrt Real.pi := by
        simpa only [neg_mul] using (integral_gaussian (1 / 4 : ℝ)).trans (by
          rw [div_eq_mul_inv, show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, Real.sqrt_mul Real.pi_pos.le,
            hsqrt4]; ring)
      have hsqrt : Real.sqrt Real.pi ≤ 2 :=
        (Real.sqrt_le_sqrt Real.pi_lt_four.le).trans_eq hsqrt4
      linarith
    have hbd_tail : ∀ v ∈ (Set.Ioc (-V₀) V₀)ᶜ,
        ‖f v‖ ≤ K_c * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := fun v hv ↦ by
      calc ‖f v‖ ≤ (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * (8 / 3 : ℝ) *
            ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) *
            Real.exp (-(1 / 4 : ℝ) * v ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := hf_all_bd v
        _ ≤ (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * (8 / 3 : ℝ) *
            ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) *
            Real.exp (-(1 / 4 : ℝ) * v ^ 2) * Q ^ (-(A₀ + B₀ + 3)) := by
            gcongr; exact hV₀_tail v hv
        _ = (C₀ * (5 : ℝ) ^ B₀ * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2) *
              (8 / 3 : ℝ)) * (Q ^ (A₀ + B₀) * (2 * Q) * Q ^ (-(A₀ + B₀ + 3))) *
              Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by ring
        _ ≤ (C₀ * (5 : ℝ) ^ B₀ * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2) *
              (8 / 3 : ℝ)) * (2 * Q⁻¹) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by gcongr
        _ = K_c * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by dsimp only [K_c]; ring
    rw [norm_mul]
    calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v‖
        ≤ 1 * ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, ‖f v‖ :=
          mul_le_mul hnorm_inv (MeasureTheory.norm_integral_le_integral_norm _)
            (norm_nonneg _) zero_le_one
      _ ≤ ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, K_c * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          rw [one_mul]
          refine MeasureTheory.setIntegral_mono_on hf_int.norm.integrableOn
            (hgauss4_int.const_mul K_c).integrableOn measurableSet_Ioc.compl hbd_tail
      _ = K_c * ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ K_c * ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact MeasureTheory.setIntegral_le_integral hgauss4_int
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ ≤ K_c * 4 := by gcongr
      _ = (C_tail * (8 / 3 : ℝ)) * Q⁻¹ := by dsimp only [C_tail, K_c]; ring
  calc ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v : ℝ, f v‖
      = ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ v in Set.Ioc (-V₀) V₀, f v) +
          (2 * (Real.pi : ℂ))⁻¹ * (∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v)‖ := by
        rw [← hsplit, mul_add]
    _ ≤ ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v in Set.Ioc (-V₀) V₀, f v‖ +
          ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hcore htail

/-- High-sigma zero-detection dichotomy for Dirichlet $L$-functions ($7/8 \le \sigma < 1$):
every critical-strip zero with $\sigma \le \mathrm{Re}\,\rho < 1$ and
$|\mathrm{Im}\,\rho| \le T$ (away from the principal pole) is detected either by a large
mollified Dirichlet polynomial (Class I) or by a Gaussian-weighted critical-line integral
(Class II). -/
theorem highSigma_zero_dichotomy :
    ∃ A₀ B₀ Q₀ : ℝ, 1 ≤ A₀ ∧ 1 ≤ B₀ ∧ 16 ≤ Q₀ ∧
      ∀ {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) {σ T : ℝ} {ρ : ℂ},
        1 ≤ T → Q₀ ≤ (l : ℝ) * T → 7 / 8 ≤ σ → σ ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ T →
        χ.LFunction ρ = 0 → (χ ≠ 1 ∨ 2 * Real.log (2 * ((l : ℝ) * T)) + 4 ≤ |ρ.im|) →
        let Q : ℝ := (l : ℝ) * T
        let X : ℕ := ⌈Q ^ (1 / 20 : ℝ)⌉₊
        let Y : ℝ := Q ^ (4 / 5 : ℝ)
        let Y₁ : ℕ := ⌊Q ^ (81 / 100 : ℝ)⌋₊
        let V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q)) + 2
        1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖ ∨
        1 / 4 ≤ (4 * Real.exp 1 / (3 * Real.pi)) * Y ^ (1 / 2 - σ) *
          ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
            ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
            ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ := by
  obtain ⟨C₀, A₀, B₀, hC₀, hA₀, hB₀, hstrip⟩ := exists_norm_LFunction_half_bound
  let S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  let C_tail : ℝ :=
    4 * (C₀ * (5 : ℝ) ^ B₀ * 2 * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2))
  let Q₀ : ℝ := max (max 16 ((8 * Real.exp 1) ^ (5 / 4 : ℝ)))
    (max (8 * Real.exp ((500 : ℝ) ^ 2) * S₂) (8 * C_tail * (8 / 3 : ℝ)))
  have hQ₀_16 : 16 ≤ Q₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨A₀, B₀, Q₀, hA₀, hB₀, hQ₀_16, ?_⟩
  intro l _ χ σ T ρ hT hQQ₀ hσ_lo hρ_lo hρ_hi hρ_im hL hcond Q X Y Y₁ V₀
  have hQ16 : 16 ≤ Q := hQ₀_16.trans hQQ₀
  have hQ1 : 1 ≤ Q := by linarith
  have hlQ : (l : ℝ) ≤ Q := by dsimp only [Q]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hTQ : T ≤ Q := by
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
    dsimp only [Q]; nlinarith
  have hX1 : 1 ≤ X := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos (by linarith) _)
  have hX_le_2 : (X : ℝ) ≤ 2 * Q ^ (1 / 20 : ℝ) := by
    have hge1 : (1 : ℝ) ≤ Q ^ (1 / 20 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
    have hlt : (X : ℝ) < Q ^ (1 / 20 : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hXQ : (X : ℝ) ≤ 2 * Q := by
    have h1 : Q ^ (1 / 20 : ℝ) ≤ Q :=
      (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)).trans_eq (Real.rpow_one Q)
    linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hQ1 (by norm_num)
  have hYQ : Y ≤ Q :=
    (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)).trans_eq (Real.rpow_one Q)
  have hXY : X ≤ Y₁ := by
    have h4 : (2 : ℝ) ≤ Q ^ (76 / 100 : ℝ) := by
      have h16_4 : (16 : ℝ) ^ (76 / 100 : ℝ) ≥ 2 := by
        have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [h16_eq, ← Real.rpow_mul (by norm_num)]
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((4 : ℝ) * (76 / 100 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact h16_4.trans (Real.rpow_le_rpow (by norm_num) hQ16 (by norm_num))
    have hX_le_Y1 : (X : ℝ) ≤ Q ^ (81 / 100 : ℝ) := by
      calc (X : ℝ) ≤ 2 * Q ^ (1 / 20 : ℝ) := hX_le_2
        _ ≤ Q ^ (76 / 100 : ℝ) * Q ^ (1 / 20 : ℝ) := by gcongr
        _ = Q ^ (81 / 100 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    exact Nat.le_floor hX_le_Y1
  let I₂ : ℂ := (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ,
    χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)
  let I_left : ℂ := (2 * (Real.pi : ℂ))⁻¹ * ∫ v : ℝ,
    χ.LFunction (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
      truncatedMoebiusMollifier χ X (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
      (Complex.exp ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
        (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
      (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)
  let S_I : ℂ := ∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)
  let W_tail : ℂ := ∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0
  have hright : I₂ = 1 + (inghamSmoothingWeight Y⁻¹ - 1) + S_I + W_tail := by
    have hexp := highSigma_right_line_expansion χ hX1 hXY hY1 (by linarith) (ρ := ρ)
    dsimp only [I₂, S_I, W_tail]; rw [hexp]; ring
  have hE1 : ‖inghamSmoothingWeight Y⁻¹ - 1‖ ≤ 1 / 8 := by
    have h8e : (8 * Real.exp 1) ^ (5 / 4 : ℝ) ≤ Q :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hQQ₀
    have h8eY : 8 * Real.exp 1 ≤ Y := by
      have h1 := Real.rpow_le_rpow (by positivity) h8e (by norm_num : (0 : ℝ) ≤ 4 / 5)
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    calc ‖inghamSmoothingWeight Y⁻¹ - 1‖ ≤ Real.exp 1 * Y⁻¹ :=
          norm_inghamSmoothingWeight_inv_sub_one_le hY1
      _ ≤ 1 / 8 := by rw [mul_inv_le_iff₀ (by linarith)]; linarith
  have hE3 : ‖W_tail‖ ≤ 1 / 8 := by
    have h8S : 8 * Real.exp ((500 : ℝ) ^ 2) * S₂ ≤ Q :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hQQ₀
    have hbd := highSigma_tail_right_bound χ X hQ1 (by linarith) (ρ := ρ)
    refine hbd.trans ?_
    rw [mul_inv_le_iff₀ (by linarith)]
    dsimp only [S₂] at h8S
    linarith
  have hleft_bd : ‖I₂‖ ≤ ‖I_left‖ + 1 / 8 := by
    by_cases hχ : χ = 1
    · subst hχ
      have him_ge : 2 * Real.log (2 * Q) + 4 ≤ |ρ.im| := hcond.resolve_left (by simp)
      have hlog2Q : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith)
      have hL₀_sq : 16 * Real.log (2 * Q) + 16 ≤ ρ.im ^ 2 := by
        rw [← sq_abs ρ.im]; nlinarith [sq_nonneg (2 * Real.log (2 * Q))]
      have hexp_im : Real.exp (-ρ.im ^ 2) ≤ (2 * Q) ^ (-16 : ℝ) * Real.exp (-16) := by
        calc Real.exp (-ρ.im ^ 2)
            ≤ Real.exp (-(16 * Real.log (2 * Q) + 16)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (Real.log (2 * Q) * (-16 : ℝ)) * Real.exp (-16) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = (2 * Q) ^ (-16 : ℝ) * Real.exp (-16) := by
              rw [Real.rpow_def_of_pos (by linarith : 0 < 2 * Q)]
      have hQ_pow : 4 * Real.exp 5 * (X : ℝ) * Y ^ (1 / 2 : ℝ) * Real.exp (-ρ.im ^ 2) ≤
          8 * Real.exp (-11) := by
        have hY12 : Y ^ (1 / 2 : ℝ) ≤ Q := by
          calc Y ^ (1 / 2 : ℝ) ≤ Q ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by linarith) hYQ (by norm_num)
            _ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
            _ = Q := Real.rpow_one Q
        have hQ16 : (2 * Q) ^ (-16 : ℝ) ≤ Q ^ (-2 : ℝ) := by
          calc (2 * Q) ^ (-16 : ℝ) ≤ Q ^ (-16 : ℝ) := by
                rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
                exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) (by linarith)
                  (by norm_num))
            _ ≤ Q ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        have hQ2_eq : Q ^ (2 : ℕ) * Q ^ (-2 : ℝ) = 1 := by
          rw [← Real.rpow_natCast Q 2, ← Real.rpow_add (by linarith)]; norm_num
        have hexp516 : Real.exp 5 * Real.exp (-16) = Real.exp (-11) := by
          rw [← Real.exp_add]; norm_num
        calc 4 * Real.exp 5 * (X : ℝ) * Y ^ (1 / 2 : ℝ) * Real.exp (-ρ.im ^ 2)
            ≤ 4 * Real.exp 5 * (2 * Q) * Q * ((2 * Q) ^ (-16 : ℝ) * Real.exp (-16)) := by gcongr
          _ ≤ 4 * Real.exp 5 * (2 * Q) * Q * (Q ^ (-2 : ℝ) * Real.exp (-16)) := by gcongr
          _ = 8 * (Real.exp 5 * Real.exp (-16)) * (Q ^ (2 : ℕ) * Q ^ (-2 : ℝ)) := by ring
          _ = 8 * Real.exp (-11) := by rw [hexp516, hQ2_eq, mul_one]
      have hexp11 : 8 * Real.exp (-11) ≤ 1 / 8 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he11 : (64 : ℝ) ≤ Real.exp 11 := by
          have : (2 : ℝ) ^ (11 : ℕ) ≤ (Real.exp 1) ^ (11 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) he2 11
          rw [← Real.exp_natCast_mul, mul_one] at this; norm_num at this; linarith
        rw [Real.exp_neg]
        calc 8 * (Real.exp 11)⁻¹ ≤ 8 * (64 : ℝ)⁻¹ := by gcongr
          _ = 1 / 8 := by norm_num
      have hshift := norm_ingham_contour_left_integral_le_one X hY1 hL (by linarith) hρ_hi
        (by linarith)
      exact hshift.trans (add_le_add le_rfl (hQ_pow.trans hexp11))
    · have hshift := norm_ingham_contour_left_integral_le_of_ne_one hχ X hY1 hL
        (by linarith) hρ_hi
      exact hshift.trans (le_add_of_nonneg_right (by norm_num))
  have htrunc := highSigma_left_line_truncation χ hC₀ hA₀ hB₀ hstrip hQ1 hlQ hTQ hXQ hY1
    hσ_lo hρ_lo hρ_hi hρ_im
  have hE4 : (C_tail * (8 / 3 : ℝ)) * Q⁻¹ ≤ 1 / 8 := by
    have h8C : 8 * C_tail * (8 / 3 : ℝ) ≤ Q :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hQQ₀
    rw [mul_inv_le_iff₀ (by linarith)]; linarith
  have h1_le : (1 : ℝ) ≤ ‖I₂‖ + ‖inghamSmoothingWeight Y⁻¹ - 1‖ + ‖S_I‖ + ‖W_tail‖ := by
    have h1eq : (1 : ℂ) = I₂ - (inghamSmoothingWeight Y⁻¹ - 1) - S_I - W_tail := by
      rw [hright]; ring
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖I₂ - (inghamSmoothingWeight Y⁻¹ - 1) - S_I - W_tail‖ := by conv_lhs => rw [h1eq]
      _ ≤ ‖I₂ - (inghamSmoothingWeight Y⁻¹ - 1) - S_I‖ + ‖W_tail‖ := norm_sub_le _ _
      _ ≤ (‖I₂ - (inghamSmoothingWeight Y⁻¹ - 1)‖ + ‖S_I‖) + ‖W_tail‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖I₂‖ + ‖inghamSmoothingWeight Y⁻¹ - 1‖) + ‖S_I‖ + ‖W_tail‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
  set I_core : ℝ := (4 * Real.exp 1 / (3 * Real.pi)) * Y ^ (1 / 2 - σ) *
    ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
      ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
      ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖
  have hsum_main : 1 / 2 ≤ ‖S_I‖ + I_core := by
    have hI_left_le : ‖I_left‖ ≤ I_core + 1 / 8 := htrunc.trans (add_le_add le_rfl hE4)
    linarith
  by_cases hI : 1 / 4 ≤ ‖S_I‖
  · exact Or.inl hI
  · right; linarith

/-! ### Section 3: Type II `O(1)` bound for `1`-separated zero families -/

private lemma weighted_setIntegral_sq_le {s : Set ℝ} {w a b : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (ha : IntegrableOn (fun x ↦ w x * a x ^ 2) s) (hb : IntegrableOn (fun x ↦ w x * b x ^ 2) s)
    (hab : IntegrableOn (fun x ↦ w x * (a x * b x)) s) :
    (∫ x in s, w x * (a x * b x)) ^ 2 ≤
      (∫ x in s, w x * a x ^ 2) * (∫ x in s, w x * b x ^ 2) := by
  set A := ∫ x in s, w x * a x ^ 2
  set B := ∫ x in s, w x * (a x * b x)
  set C := ∫ x in s, w x * b x ^ 2
  have hC : 0 ≤ C := integral_nonneg fun x ↦ mul_nonneg (hw x) (sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have h1 : 0 ≤ ∫ x in s, w x * (a x - t * b x) ^ 2 :=
      integral_nonneg fun x ↦ mul_nonneg (hw x) (sq_nonneg _)
    have hsub : IntegrableOn (fun x ↦ w x * a x ^ 2 - (2 * t) * (w x * (a x * b x))) s :=
      ha.sub (hab.const_mul (2 * t))
    have hrew : (fun x ↦ w x * (a x - t * b x) ^ 2) =
        fun x ↦ (w x * a x ^ 2 - (2 * t) * (w x * (a x * b x))) + t ^ 2 * (w x * b x ^ 2) :=
      funext fun x ↦ by ring
    rw [hrew, integral_add hsub (hb.const_mul (t ^ 2)),
      integral_sub ha (hab.const_mul (2 * t)), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h1
    linarith
  by_cases hC0 : C = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have hq := hquad ((A + 1) / (2 * B))
      rw [hC0, mul_zero, add_zero] at hq
      have : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hne]
      linarith
    rw [hB0, hC0]; norm_num
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hq := hquad (B / C)
    have : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp [hCpos.ne']; ring
    rw [this] at hq
    exact (div_le_iff₀ hCpos).mp (by linarith : B ^ 2 / C ≤ A)

private lemma intervalIntegral_exp_neg_sq_pow_four_le {V₀ : ℝ} (hV₀ : 0 ≤ V₀) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v) ^ 4 ≤
      8 * ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v ^ 4 := by
  have hle : -V₀ ≤ V₀ := by linarith
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  set s : Set ℝ := Set.Ioc (-V₀) V₀
  have hint : ∀ k : ℕ, IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2) * f v ^ k) s := fun k ↦
    ((Real.continuous_exp.comp (continuous_pow 2).neg).mul
      (hf.pow k)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h0 : IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2)) s := by
    simpa only [pow_zero, mul_one] using hint 0
  have h1 : IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2) * f v) s := by
    simpa only [pow_one] using hint 1
  have hcs1 := weighted_setIntegral_sq_le (s := s) (w := fun v ↦ Real.exp (-v ^ 2))
    (a := fun _ ↦ 1) (b := f) (fun _ ↦ (Real.exp_pos _).le)
    (by simpa using h0) (hint 2) (by simpa using h1)
  have hcs2 := weighted_setIntegral_sq_le (s := s) (w := fun v ↦ Real.exp (-v ^ 2))
    (a := fun _ ↦ 1) (b := fun v ↦ f v ^ 2) (fun _ ↦ (Real.exp_pos _).le)
    (by simpa using h0) (by simpa [← pow_mul] using hint 4) (by simpa using hint 2)
  simp only [one_pow, mul_one, one_mul, ← pow_mul] at hcs1 hcs2
  have hI0_le : ∫ v in s, Real.exp (-v ^ 2) ≤ 2 := by
    have hg : Integrable fun v : ℝ ↦ Real.exp (-v ^ 2) := by
      simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq zero_lt_one
    have hval : ∫ v : ℝ, Real.exp (-v ^ 2) = Real.sqrt Real.pi := by
      simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
    calc ∫ v in s, Real.exp (-v ^ 2)
        ≤ ∫ v : ℝ, Real.exp (-v ^ 2) :=
          MeasureTheory.setIntegral_le_integral hg
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ = Real.sqrt Real.pi := hval
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt Real.pi_lt_four.le
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hI0_nn : 0 ≤ ∫ v in s, Real.exp (-v ^ 2) := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hI2_nn : 0 ≤ ∫ v in s, Real.exp (-v ^ 2) * f v ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hI4_nn : 0 ≤ ∫ v in s, Real.exp (-v ^ 2) * f v ^ 4 :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (by positivity)
  calc (∫ v in s, Real.exp (-v ^ 2) * f v) ^ 4
      = ((∫ v in s, Real.exp (-v ^ 2) * f v) ^ 2) ^ 2 := by ring
    _ ≤ ((∫ v in s, Real.exp (-v ^ 2)) * ∫ v in s, Real.exp (-v ^ 2) * f v ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∫ v in s, Real.exp (-v ^ 2)) ^ 2 * (∫ v in s, Real.exp (-v ^ 2) * f v ^ 2) ^ 2 := by ring
    _ ≤ (∫ v in s, Real.exp (-v ^ 2)) ^ 2 *
          ((∫ v in s, Real.exp (-v ^ 2)) * ∫ v in s, Real.exp (-v ^ 2) * f v ^ 4) := by gcongr
    _ = (∫ v in s, Real.exp (-v ^ 2)) ^ 3 * ∫ v in s, Real.exp (-v ^ 2) * f v ^ 4 := by ring
    _ ≤ 2 ^ 3 * ∫ v in s, Real.exp (-v ^ 2) * f v ^ 4 := by gcongr
    _ = 8 * ∫ v in s, Real.exp (-v ^ 2) * f v ^ 4 := by norm_num

private lemma sum_intervalIntegral_exp_neg_sq_shift_le {R : Finset ℂ} {F : ℝ → ℝ}
    {V₀ T : ℝ} (hV₀ : 0 ≤ V₀) (hT : 0 ≤ T) (hF_cont : Continuous F) (hF_nn : ∀ t, 0 ≤ F t)
    (hR_im : ∀ ρ ∈ R, |ρ.im| ≤ T)
    (hsep : ∀ ρ₁ ∈ R, ∀ ρ₂ ∈ R, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) :
    ∑ ρ ∈ R, ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v) ≤
      10 * ∫ u in (-(T + V₀))..(T + V₀), F u := by
  classical
  have hint_u : ∀ ρ ∈ R, IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-(u - ρ.im) ^ 2) * F u) volume (-(T + V₀)) (T + V₀) := fun ρ _ ↦
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(u - ρ.im) ^ 2)).mul
      hF_cont).intervalIntegrable _ _
  have hle_each : ∀ ρ ∈ R,
      ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v) ≤
        ∫ u in (-(T + V₀))..(T + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u := fun ρ hρ ↦ by
    have hshift : ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v) =
        ∫ u in (ρ.im - V₀)..(ρ.im + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u := by
      have h1 : (fun v : ℝ ↦ Real.exp (-v ^ 2) * F (ρ.im + v)) =
          fun v : ℝ ↦ (fun u : ℝ ↦ Real.exp (-(u - ρ.im) ^ 2) * F u) (v + ρ.im) :=
        funext fun v ↦ by simp only [add_sub_cancel_right, add_comm ρ.im v]
      rw [h1]
      exact (intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ Real.exp (-(u - ρ.im) ^ 2) * F u) ρ.im).trans
        (by rw [show -V₀ + ρ.im = ρ.im - V₀ by ring, add_comm V₀ ρ.im])
    rw [hshift]
    have habs := abs_le.mp (hR_im ρ hρ)
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (hF_nn u))
      (hint_u ρ hρ)
  have hpt : ∀ u : ℝ,
      (∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)) * F u ≤ 10 * F u := fun u ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (hF_nn u)
    have hinj : Set.InjOn Complex.im (R : Set ℂ) := fun ρ₁ h₁ ρ₂ h₂ him ↦ by
      by_contra hne
      have := hsep ρ₁ h₁ ρ₂ h₂ hne; rw [him, sub_self, abs_zero] at this; linarith
    have hsep_im : ∀ t₁ ∈ R.image Complex.im, ∀ t₂ ∈ R.image Complex.im,
        t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ hne ↦ by
      obtain ⟨ρ₁, hρ₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨ρ₂, hρ₂, rfl⟩ := Finset.mem_image.mp ht₂
      exact hsep ρ₁ hρ₁ ρ₂ hρ₂ fun h ↦ hne (congrArg Complex.im h)
    calc ∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)
        ≤ ∑ ρ ∈ R, Real.exp (-((u - ρ.im) ^ 2 / 4)) :=
          Finset.sum_le_sum fun ρ _ ↦ Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u - ρ.im)])
      _ = ∑ t ∈ R.image Complex.im, Real.exp (-((u - t) ^ 2 / 4)) :=
          (Finset.sum_image (f := fun t : ℝ ↦ Real.exp (-((u - t) ^ 2 / 4)))
            fun x hx y hy hxy ↦ hinj hx hy hxy).symm
      _ ≤ 10 := sum_sep_exp_neg_div_le (c := 4) le_rfl (by norm_num) hsep_im u
  have hsum_int : ∑ ρ ∈ R, ∫ u in (-(T + V₀))..(T + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u =
      ∫ u in (-(T + V₀))..(T + V₀), (∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)) * F u := by
    rw [← intervalIntegral.integral_finsetSum hint_u]
    exact intervalIntegral.integral_congr fun u _ ↦ (Finset.sum_mul _ _ _).symm
  calc ∑ ρ ∈ R, ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * F (ρ.im + v)
      ≤ ∑ ρ ∈ R, ∫ u in (-(T + V₀))..(T + V₀), Real.exp (-(u - ρ.im) ^ 2) * F u :=
        Finset.sum_le_sum hle_each
    _ = ∫ u in (-(T + V₀))..(T + V₀), (∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)) * F u := hsum_int
    _ ≤ ∫ u in (-(T + V₀))..(T + V₀), 10 * F u := by
        refine intervalIntegral.integral_mono_on (by linarith) ?_
          ((hF_cont.const_mul 10).intervalIntegrable _ _) fun u _ ↦ hpt u
        exact ((by fun_prop : Continuous fun u : ℝ ↦
          ∑ ρ ∈ R, Real.exp (-(u - ρ.im) ^ 2)).mul hF_cont).intervalIntegrable _ _
    _ = 10 * ∫ u in (-(T + V₀))..(T + V₀), F u := intervalIntegral.integral_const_mul _ _

/-- Fourth-moment $O(1)$ upper bound for $1$-separated Class~II zero families at
$7/8 \le \sigma < 1$. -/
theorem exists_typeII_one_separated_bound (A₀ B₀ : ℝ) (hA₀ : 1 ≤ A₀) (hB₀ : 1 ≤ B₀) :
    ∃ C_II > (0 : ℝ), ∀ {l : ℕ} [NeZero l] {σ T : ℝ} (R : DirichletCharacter ℂ l → Finset ℂ),
      1 ≤ T → 7 / 8 ≤ σ → σ < 1 →
      (∀ χ, ∀ ρ ∈ R χ, |ρ.im| ≤ T) →
      (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ χ, ∀ ρ ∈ R χ,
        let Q : ℝ := (l : ℝ) * T
        let X : ℕ := ⌈Q ^ (1 / 20 : ℝ)⌉₊
        let Y : ℝ := Q ^ (4 / 5 : ℝ)
        let V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q)) + 2
        1 / 4 ≤ (4 * Real.exp 1 / (3 * Real.pi)) * Y ^ (1 / 2 - σ) *
          ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
            ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
            ‖truncatedMoebiusMollifier χ X
              ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖) →
      ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤ C_II := by
  obtain ⟨C₄, hC₄, h4⟩ := exists_sum_integral_norm_LFunction_fourth_le (ε := 1 / 100) (by norm_num)
  obtain ⟨C_L, hC_L, hL_pow⟩ := exists_log_add_two_pow_le_rpow 1 (δ := 1 / 100) (by norm_num)
  set K_V : ℝ := (4 * (A₀ + B₀ + 3) + 4) * C_L
  have hKV_pos : 0 < K_V := by positivity
  set K_c : ℝ := 16 * Real.exp 1 / (3 * Real.pi)
  set C_II : ℝ := 256 * K_c ^ 4 * 80 * C₄ * K_V ^ (101 / 100 : ℝ)
  refine ⟨C_II, by positivity, fun {l} _ {σ T} R hT hσ_lo _ hR_im hsep hII ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
  set Q : ℝ := (l : ℝ) * T
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; nlinarith
  have hQ_pos : 0 < Q := by linarith
  set X : ℕ := ⌈Q ^ (1 / 20 : ℝ)⌉₊
  set Y : ℝ := Q ^ (4 / 5 : ℝ)
  set V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q)) + 2
  have hV₀_nn : 0 ≤ V₀ := by positivity
  have hX_le : 2 * Real.sqrt (X : ℝ) ≤ 4 * Q ^ (1 / 40 : ℝ) := by
    have hX2 : (X : ℝ) ≤ 2 * Q ^ (1 / 20 : ℝ) := by
      have h1 : (1 : ℝ) ≤ Q ^ (1 / 20 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
      have h2 : (X : ℝ) < Q ^ (1 / 20 : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hsq : Real.sqrt (X : ℝ) ≤ 2 * Q ^ (1 / 40 : ℝ) := by
      calc Real.sqrt (X : ℝ) ≤ Real.sqrt (4 * Q ^ (1 / 20 : ℝ)) :=
            Real.sqrt_le_sqrt (by linarith [Real.rpow_pos_of_pos hQ_pos (1 / 20 : ℝ)])
        _ = 2 * Real.sqrt (Q ^ (1 / 20 : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        _ = 2 * Q ^ (1 / 40 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le]; norm_num
    linarith
  have h1V₀ : 1 + V₀ ≤ K_V * Q ^ (1 / 100 : ℝ) := by
    have harg_nn : 0 ≤ 2 * (A₀ + B₀ + 3) * Real.log (2 * Q) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    have hsqrt_le : Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q)) ≤
        2 * (A₀ + B₀ + 3) * Real.log (2 * Q) + 1 := by
      calc Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q))
          ≤ Real.sqrt ((2 * (A₀ + B₀ + 3) * Real.log (2 * Q) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * (A₀ + B₀ + 3) * Real.log (2 * Q) + 1 := Real.sqrt_sq (by linarith)
    have hlog1 : 1 ≤ Real.log (Q + 2) := one_le_log_add_two hQ1
    have hlog2 := log_two_mul_le_two_mul_log_add_two hQ1
    have hlogp : Real.log (Q + 2) ≤ C_L * Q ^ (1 / 100 : ℝ) := by
      simpa only [pow_one] using hL_pow Q hQ1
    calc 1 + V₀ ≤ 2 * (A₀ + B₀ + 3) * Real.log (2 * Q) + 4 := by dsimp only [V₀]; linarith
      _ ≤ 2 * (A₀ + B₀ + 3) * (2 * Real.log (Q + 2)) + 4 * Real.log (Q + 2) := by nlinarith
      _ = (4 * (A₀ + B₀ + 3) + 4) * Real.log (Q + 2) := by ring
      _ ≤ (4 * (A₀ + B₀ + 3) + 4) * (C_L * Q ^ (1 / 100 : ℝ)) := by gcongr
      _ = K_V * Q ^ (1 / 100 : ℝ) := by dsimp only [K_V]; ring
  have hpt_bd : ∀ χ (ρ : ℂ), ρ ∈ R χ →
      (1 : ℝ) ≤ 256 * K_c ^ 4 * 8 * (Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ)) *
        ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
          ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 4 := by
    intro χ ρ hρ
    have h0 := hII χ ρ hρ
    set f : ℝ → ℝ := fun v ↦ ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖
    have hf_cont : Continuous f :=
      (continuous_norm_LFunction_half χ).comp (continuous_const.add continuous_id)
    have h1 : ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v *
        ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ≤
        (4 * Q ^ (1 / 40 : ℝ)) * ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun v _ ↦ ?_
      · exact (((Real.continuous_exp.comp (continuous_pow 2).neg).mul hf_cont).mul
          ((continuous_norm_truncatedMoebiusMollifier_half χ X).comp
            (continuous_const.add continuous_id))).intervalIntegrable _ _
      · exact ((Real.continuous_exp.comp (continuous_pow 2).neg).mul
          hf_cont).intervalIntegrable _ _ |>.const_mul _
      · calc Real.exp (-v ^ 2) * f v *
              ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖
            ≤ Real.exp (-v ^ 2) * f v * (4 * Q ^ (1 / 40 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                ((norm_truncatedMoebiusMollifier_half_le χ X _).trans hX_le) (by positivity)
          _ = 4 * Q ^ (1 / 40 : ℝ) * (Real.exp (-v ^ 2) * f v) := by ring
    have h2 : 1 / 4 ≤ (K_c * Y ^ (1 / 2 - σ) * Q ^ (1 / 40 : ℝ)) *
        ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v := by
      calc (1 / 4 : ℝ)
          ≤ (4 * Real.exp 1 / (3 * Real.pi)) * Y ^ (1 / 2 - σ) *
              ((4 * Q ^ (1 / 40 : ℝ)) * ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v) :=
            h0.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ = (K_c * Y ^ (1 / 2 - σ) * Q ^ (1 / 40 : ℝ)) *
              ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v := by dsimp only [K_c]; ring
    have h4p := pow_le_pow_left₀ (by norm_num) h2 4
    have hY4 : (Y ^ (1 / 2 - σ)) ^ 4 = Y ^ (2 - 4 * σ) := by
      rw [← Real.rpow_natCast (Y ^ (1 / 2 - σ)) 4, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have hQ4 : (Q ^ (1 / 40 : ℝ)) ^ 4 = Q ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast (Q ^ (1 / 40 : ℝ)) 4, ← Real.rpow_mul hQ_pos.le]
      congr 1; norm_num
    have hint4 := intervalIntegral_exp_neg_sq_pow_four_le hV₀_nn hf_cont
    have hmul : (1 / 4 : ℝ) ^ 4 ≤ K_c ^ 4 * (Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ)) *
        (8 * ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v ^ 4) := by
      calc (1 / 4 : ℝ) ^ 4
          ≤ (K_c * Y ^ (1 / 2 - σ) * Q ^ (1 / 40 : ℝ)) ^ 4 *
              (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v) ^ 4 := by rwa [mul_pow] at h4p
        _ = K_c ^ 4 * (Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ)) *
              (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v) ^ 4 := by
            rw [mul_pow, mul_pow, hY4, hQ4]; ring
        _ ≤ K_c ^ 4 * (Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ)) *
              (8 * ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * f v ^ 4) := by gcongr
    linarith [show (1 / 4 : ℝ) ^ 4 = 1 / 256 by norm_num]
  have hQ_neg : Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ) *
      ((l : ℝ) * (T + V₀)) ^ (1 + 1 / 100 : ℝ) ≤ K_V ^ (101 / 100 : ℝ) := by
    have hY_le : Y ^ (2 - 4 * σ) ≤ Q ^ (-(6 / 5 : ℝ)) := by
      dsimp only [Y]
      rw [← Real.rpow_mul hQ_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    have hTV : (l : ℝ) * (T + V₀) ≤ K_V * Q ^ (101 / 100 : ℝ) := by
      have hTV0 : T + V₀ ≤ T * (1 + V₀) := by nlinarith
      calc (l : ℝ) * (T + V₀) ≤ (l : ℝ) * (T * (1 + V₀)) :=
            mul_le_mul_of_nonneg_left hTV0 (Nat.cast_nonneg l)
        _ = Q * (1 + V₀) := by dsimp only [Q]; ring
        _ ≤ Q * (K_V * Q ^ (1 / 100 : ℝ)) := by gcongr
        _ = K_V * (Q ^ (1 : ℝ) * Q ^ (1 / 100 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = K_V * Q ^ (101 / 100 : ℝ) := by rw [← Real.rpow_add hQ_pos]; norm_num
    have hTV_pow : ((l : ℝ) * (T + V₀)) ^ (1 + 1 / 100 : ℝ) ≤
        K_V ^ (101 / 100 : ℝ) * Q ^ (10201 / 10000 : ℝ) := by
      calc ((l : ℝ) * (T + V₀)) ^ (1 + 1 / 100 : ℝ)
          ≤ (K_V * Q ^ (101 / 100 : ℝ)) ^ (101 / 100 : ℝ) := by
            rw [show (1 + 1 / 100 : ℝ) = 101 / 100 by norm_num]
            exact Real.rpow_le_rpow (by positivity) hTV (by norm_num)
        _ = K_V ^ (101 / 100 : ℝ) * (Q ^ (101 / 100 : ℝ)) ^ (101 / 100 : ℝ) :=
            Real.mul_rpow hKV_pos.le (by positivity)
        _ = K_V ^ (101 / 100 : ℝ) * Q ^ (10201 / 10000 : ℝ) := by
            rw [← Real.rpow_mul hQ_pos.le]; norm_num
    have hQ_comb : Q ^ (-(6 / 5 : ℝ)) * Q ^ (1 / 10 : ℝ) * Q ^ (10201 / 10000 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by norm_num)
    calc Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ) * ((l : ℝ) * (T + V₀)) ^ (1 + 1 / 100 : ℝ)
        ≤ Q ^ (-(6 / 5 : ℝ)) * Q ^ (1 / 10 : ℝ) *
            (K_V ^ (101 / 100 : ℝ) * Q ^ (10201 / 10000 : ℝ)) := by gcongr
      _ = K_V ^ (101 / 100 : ℝ) *
            (Q ^ (-(6 / 5 : ℝ)) * Q ^ (1 / 10 : ℝ) * Q ^ (10201 / 10000 : ℝ)) := by ring
      _ ≤ K_V ^ (101 / 100 : ℝ) * 1 := by gcongr
      _ = K_V ^ (101 / 100 : ℝ) := mul_one _
  calc ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)
      = ∑ χ : DirichletCharacter ℂ l, ∑ _ρ ∈ R χ, (1 : ℝ) := by simp
    _ ≤ ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R χ,
          256 * K_c ^ 4 * 8 * (Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ)) *
            ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
              ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 4 :=
        Finset.sum_le_sum fun χ _ ↦ Finset.sum_le_sum fun ρ hρ ↦ hpt_bd χ ρ hρ
    _ = 256 * K_c ^ 4 * 8 * (Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ)) *
          ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ R χ,
            ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
              ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ ^ 4 := by
        simp_rw [← Finset.mul_sum]
    _ ≤ 256 * K_c ^ 4 * 8 * (Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ)) *
          ∑ χ : DirichletCharacter ℂ l,
            10 * ∫ u in (-(T + V₀))..(T + V₀),
              ‖χ.LFunction ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 4 := by
        gcongr with χ _
        exact sum_intervalIntegral_exp_neg_sq_shift_le hV₀_nn (by linarith)
          ((continuous_norm_LFunction_half χ).pow 4) (fun _ ↦ pow_nonneg (norm_nonneg _) 4)
          (hR_im χ) (hsep χ)
    _ = 256 * K_c ^ 4 * 80 * (Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ)) *
          ∑ χ : DirichletCharacter ℂ l,
            ∫ u in (-(T + V₀))..(T + V₀),
              ‖χ.LFunction ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 4 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 256 * K_c ^ 4 * 80 * (Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ)) *
          (C₄ * ((l : ℝ) * (T + V₀)) ^ (1 + 1 / 100 : ℝ)) := by
        gcongr; exact h4 l (T + V₀) (by linarith)
    _ = 256 * K_c ^ 4 * 80 * C₄ *
          (Y ^ (2 - 4 * σ) * Q ^ (1 / 10 : ℝ) * ((l : ℝ) * (T + V₀)) ^ (1 + 1 / 100 : ℝ)) := by
        ring
    _ ≤ 256 * K_c ^ 4 * 80 * C₄ * K_V ^ (101 / 100 : ℝ) := by gcongr
    _ = C_II := rfl

end PaperLib.DirichletCharacter
