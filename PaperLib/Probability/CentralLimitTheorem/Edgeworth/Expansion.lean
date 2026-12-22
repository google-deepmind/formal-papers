module

public import PaperLib.Probability.CentralLimitTheorem.Edgeworth.Basic
public import PaperLib.Probability.CentralLimitTheorem.Edgeworth.Cramer
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.Edgeworth.Smoothing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# First-Order Edgeworth Expansion under Cramér's Condition

This module establishes the first-order one-term Edgeworth expansion for normalized i.i.d. sums on
`ℝ` under finite third moments, positive variance, and Cramér's characteristic-function condition,
reaching uniform `o(n ^ (-1 / 2))` accuracy beyond the Berry–Esseen `O(n ^ (-1 / 2))` scale,
together with uniform and skewed exponential non-vacuity witnesses and a sharp Rademacher
counterexample showing that Cramér's condition cannot be dropped.

## Main declarations

* `ProbabilityTheory.tendsto_sqrt_mul_sSup_cdf_sub_edgeworthApprox_zero_of_charFun`: measure-level
  first-order Edgeworth expansion via characteristic-function factorization.
* `ProbabilityTheory.tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero`,
  `ProbabilityTheory.tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero_of_standardized`,
  `ProbabilityTheory.tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero_cumulant`,
  `ProbabilityTheory.tendsto_sqrt_mul_abs_cdf_sub_edgeworthApprox_zero`,
  `ProbabilityTheory.tendsto_sqrt_mul_abs_cdf_sub_edgeworthApprox_zero_cumulant`,
  `ProbabilityTheory.tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero_infinitePi`: uniform and
  pointwise `o(n ^ (-1 / 2))` first-order Edgeworth expansions.
* `ProbabilityTheory.exists_edgeworth_uniform_witness`,
  `ProbabilityTheory.exists_edgeworth_exponential_witness`,
  `ProbabilityTheory.exists_not_tendsto_sqrt_mul_edgeworth_rademacher`: uniform and skewed
  exponential non-vacuity witnesses and Rademacher sharpness counterexample.

## References

* Zoe Shapcott, *Approximating the distribution of the $L_q$-norm of a random point in a
  $d$-dimensional cube*, arXiv:2312.05932 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma inv_sqrt_two_pi_le_half : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
  have h2lt : (2 : ℝ) < √(2 * Real.pi) := by
    calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ < √(2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  rw [one_div]; exact inv_anti₀ zero_lt_two h2lt.le

private lemma infinitePi_eval_iIndepFun (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

private lemma infinitePi_eval_identDistrib (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) (fun ω : ℕ → ℝ ↦ ω 0)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  let hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ)
  ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
    (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩

private lemma infinitePi_eval_zero_identDistrib (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω 0) id (Measure.infinitePi fun _ : ℕ ↦ μ) μ :=
  ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).map_eq.trans Measure.map_id.symm⟩

/-! ### 4. First-Order Edgeworth Expansion under Cramér's Condition -/

private lemma norm_exp_sub_one_sub_le {z : ℂ} (hz : z.re ≤ 0) :
    ‖Complex.exp z - (1 + z)‖ ≤ ‖z‖ ^ 2 / 2 := by
  have hcexp_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Complex.exp ((t : ℂ) * z)‖ ≤ 1 := fun t ht ↦ by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 hz)
  have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Complex.exp ((s : ℂ) * z) - 1‖ ≤ s * ‖z‖ := by
    intro s hs
    let h : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * z) - 1
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) s, HasDerivAt h (z * Complex.exp ((t : ℂ) * z)) t := by
      intro t _
      have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
      convert (hlin.cexp).sub_const 1 using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 s)
    rw [show h 0 = 0 by simp [h], sub_zero] at hftc
    rw [show Complex.exp ((s : ℂ) * z) - 1 = h s from rfl, ← hftc]
    have hbd : ‖∫ t in (0 : ℝ)..s, z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ * |s - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [Set.uIoc_of_le hs.1] at ht
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg z) (hcexp_le t ⟨ht.1.le, ht.2.trans hs.2⟩)
    rw [sub_zero, abs_of_nonneg hs.1, mul_comm] at hbd
    exact hbd
  let g : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * z) - (1 + (s : ℂ) * z)
  have hgd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (z * (Complex.exp ((s : ℂ) * z) - 1)) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    convert (hlin.cexp).sub (hlin.const_add 1) using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgd
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
  rw [show g 0 = 0 by simp [g], sub_zero] at hftc
  rw [show Complex.exp z - (1 + z) = g 1 by simp [g], ← hftc]
  have hmono : ‖∫ s in (0 : ℝ)..1, z * (Complex.exp ((s : ℂ) * z) - 1)‖ ≤
      ∫ s in (0 : ℝ)..1, ‖z‖ ^ 2 * s := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    filter_upwards with s hs
    rw [norm_mul, sq]
    calc ‖z‖ * ‖Complex.exp ((s : ℂ) * z) - 1‖
        ≤ ‖z‖ * (s * ‖z‖) := mul_le_mul_of_nonneg_left (h1 s ⟨hs.1.le, hs.2⟩) (norm_nonneg z)
      _ = ‖z‖ * ‖z‖ * s := by ring
  have hrhs : ∫ s in (0 : ℝ)..1, ‖z‖ ^ 2 * s = ‖z‖ ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  exact hmono.trans_eq hrhs

private lemma norm_pow_sub_pow_le {a b : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖a - b‖
  | 0 => by simp
  | n + 1 => by
    have hM : 0 ≤ M := (norm_nonneg a).trans ha
    have ih := norm_pow_sub_pow_le ha hb n
    rw [show a ^ (n + 1) - b ^ (n + 1) = (a - b) * a ^ n + b * (a ^ n - b ^ n) by ring]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [one_mul]
    · have hpow_a : ‖a ^ n‖ ≤ M ^ n := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg a) ha n
      have hM_mul : M * M ^ (n - 1) = M ^ n := by
        nth_rw 1 [← pow_one M]
        rw [← pow_add, Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr hn)]
      calc ‖(a - b) * a ^ n + b * (a ^ n - b ^ n)‖
          ≤ ‖a - b‖ * ‖a ^ n‖ + ‖b‖ * ‖a ^ n - b ^ n‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ ‖a - b‖ * M ^ n + M * ((n : ℝ) * M ^ (n - 1) * ‖a - b‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hpow_a (norm_nonneg _))
              (mul_le_mul hb ih (norm_nonneg _) hM)
        _ = ((n + 1 : ℕ) : ℝ) * M ^ ((n + 1) - 1) * ‖a - b‖ := by
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            rw [show M * ((n : ℝ) * M ^ (n - 1) * ‖a - b‖) =
                (n : ℝ) * (M * M ^ (n - 1)) * ‖a - b‖ by ring, hM_mul]
            ring

private lemma intervalIntegral_pow_three_exp_neg_sq_div_eight_le {T : ℝ} (_hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, t ^ 3 * Real.exp (-(t ^ 2 / 8)) ≤ 32 := by
  let F : ℝ → ℝ := fun t ↦ -4 * (t ^ 2 + 8) * Real.exp (-(t ^ 2 / 8))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (t ^ 3 * Real.exp (-(t ^ 2 / 8))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -4 * (s ^ 2 + 8)) (-8 * t) t := by
      convert (((hasDerivAt_pow 2 t).add_const 8).const_mul (-4)) using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 8)))
        (-(t / 4) * Real.exp (-(t ^ 2 / 8))) t := by
      have hex : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 8)) (-(t / 4)) t := by
        convert (((hasDerivAt_pow 2 t).div_const 8).neg) using 1; ring
      convert hex.exp using 1; ring
    convert h1.mul h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
  have hFT : F T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (Real.exp_pos _).le
  have hF0 : F 0 = -32 := by simp [F]; norm_num
  linarith

private lemma intervalIntegral_mul_exp_neg_sq_div_eight_le {T : ℝ} (_hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, t * Real.exp (-(t ^ 2 / 8)) ≤ 4 := by
  let F : ℝ → ℝ := fun t ↦ -4 * Real.exp (-(t ^ 2 / 8))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (t * Real.exp (-(t ^ 2 / 8))) t := by
    intro t _
    have hex : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 8)) (-(t / 4)) t := by
      convert (((hasDerivAt_pow 2 t).div_const 8).neg) using 1; ring
    convert (hex.exp).const_mul (-4) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
  have hFT : F T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le
  have hF0 : F 0 = -4 := by simp [F]
  linarith

private lemma intervalIntegral_sq_exp_neg_sq_div_eight_le {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-(t ^ 2 / 8)) ≤ 36 := by
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2 / 8)))
    (g := fun t : ℝ ↦ (t + t ^ 3) * Real.exp (-(t ^ 2 / 8))) hT
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)
    ((by fun_prop : Continuous _).intervalIntegrable 0 T) fun t ht ↦ by
      have hpoly : t ^ 2 ≤ t + t ^ 3 := by nlinarith [ht.1, sq_nonneg (t - 1)]
      exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
  have hadd :
      (∫ t in (0 : ℝ)..T, (t + t ^ 3) * Real.exp (-(t ^ 2 / 8))) =
        (∫ t in (0 : ℝ)..T, t * Real.exp (-(t ^ 2 / 8))) +
          ∫ t in (0 : ℝ)..T, t ^ 3 * Real.exp (-(t ^ 2 / 8)) := by
    simp_rw [add_mul]
    exact intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 T)
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)
  rw [hadd] at hmono
  linarith [intervalIntegral_mul_exp_neg_sq_div_eight_le hT,
    intervalIntegral_pow_three_exp_neg_sq_div_eight_le hT]

private lemma intervalIntegral_pow_five_exp_neg_sq_div_eight_le {T : ℝ} (_hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, t ^ 5 * Real.exp (-(t ^ 2 / 8)) ≤ 512 := by
  let F : ℝ → ℝ := fun t ↦ -4 * (t ^ 4 + 16 * t ^ 2 + 128) * Real.exp (-(t ^ 2 / 8))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (t ^ 5 * Real.exp (-(t ^ 2 / 8))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -4 * (s ^ 4 + 16 * s ^ 2 + 128))
        (-4 * (4 * t ^ 3 + 32 * t)) t := by
      convert (((hasDerivAt_pow 4 t).add ((hasDerivAt_pow 2 t).const_mul 16)).add_const
        128).const_mul (-4) using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 8)))
        (-(t / 4) * Real.exp (-(t ^ 2 / 8))) t := by
      have hex : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 8)) (-(t / 4)) t := by
        convert (((hasDerivAt_pow 2 t).div_const 8).neg) using 1; ring
      convert hex.exp using 1; ring
    convert h1.mul h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
  have hFT : F T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (Real.exp_pos _).le
  have hF0 : F 0 = -512 := by simp [F]; norm_num
  linarith

private lemma tendsto_norm_charFun_sub_cubic_div_pow_three_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Tendsto (fun u : ℝ ↦
        ‖charFun μ u - (1 - (u : ℂ) ^ 2 / 2 -
            Complex.I * ((∫ x : ℝ, x ^ 3 ∂μ : ℝ) : ℂ) / 6 * (u : ℂ) ^ 3)‖ / |u| ^ 3)
      (𝓝[≠] 0) (𝓝 0) := by
  let γ₃ : ℝ := ∫ x : ℝ, x ^ 3 ∂μ
  have hk_int : ∀ k : ℕ, k ≤ 3 → Integrable (fun x : ℝ ↦ x ^ k) μ := fun k hk ↦
    integrable_pow_of_integrable_abs_pow hk hint3
  let R : ℝ → ℂ := fun z ↦ Complex.exp ((z : ℂ) * Complex.I) -
    ∑ k ∈ Finset.range 4, (Complex.I * (z : ℂ)) ^ k / (k.factorial : ℂ)
  have hR_bound3 : ∀ z : ℝ, ‖R z‖ ≤ |z| ^ 3 / 3 := fun z ↦ by
    rw [show R z = (Complex.exp ((z : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range 3, (Complex.I * (z : ℂ)) ^ k / (k.factorial : ℂ)) -
        (Complex.I * (z : ℂ)) ^ 3 / 6 by
      simp only [R, Finset.sum_range_succ]; norm_num [Nat.factorial]; ring]
    have h2 : ‖Complex.exp ((z : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range 3, (Complex.I * (z : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤ |z| ^ 3 / 6 := by
      simpa [mul_comm (z : ℂ) Complex.I, Nat.factorial] using norm_exp_I_mul_sub_sum_range_le 2 z
    have h3 : ‖(Complex.I * (z : ℂ)) ^ 3 / (6 : ℂ)‖ = |z| ^ 3 / 6 := by
      rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]; norm_num
    linarith [norm_sub_le (Complex.exp ((z : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range 3, (Complex.I * (z : ℂ)) ^ k / (k.factorial : ℂ))
      ((Complex.I * (z : ℂ)) ^ 3 / 6)]
  have hR_bound4 : ∀ z : ℝ, ‖R z‖ ≤ |z| ^ 4 / 24 := fun z ↦ by
    simpa [R, mul_comm (z : ℂ) Complex.I, Nat.factorial] using norm_exp_I_mul_sub_sum_range_le 3 z
  have hcf_diff : ∀ u : ℝ,
      charFun μ u - (1 - (u : ℂ) ^ 2 / 2 - Complex.I * (γ₃ : ℂ) / 6 * (u : ℂ) ^ 3) =
        ∫ x : ℝ, R (u * x) ∂μ := fun u ↦ by
    have hexp_int : Integrable (fun x : ℝ ↦ Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) μ :=
      Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hterm_int : ∀ k ∈ Finset.range 4,
        Integrable (fun x : ℝ ↦ (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) μ :=
      fun k hk ↦ ((hk_int k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).ofReal.const_mul
        ((Complex.I * u) ^ k / (k.factorial : ℂ))).congr (ae_of_all _ fun x ↦ by
          change ((Complex.I * u) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) = _
          simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring)
    rw [show (fun x : ℝ ↦ R (u * x)) = fun x : ℝ ↦ Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range 4, (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) from rfl,
      integral_sub hexp_int (integrable_finsetSum _ hterm_int), integral_finsetSum _ hterm_int]
    have h0 : ∫ x : ℝ, Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) ∂μ = charFun μ u := by
      rw [charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun x ↦ congrArg Complex.exp (by push_cast; ring))
    have hsum : ∑ k ∈ Finset.range 4,
          ∫ x : ℝ, (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) ∂μ =
        1 - (u : ℂ) ^ 2 / 2 - Complex.I * (γ₃ : ℂ) / 6 * (u : ℂ) ^ 3 := by
      have hterm : ∀ k ∈ Finset.range 4,
          ∫ x : ℝ, (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) ∂μ =
            ((Complex.I * (u : ℂ)) ^ k / (k.factorial : ℂ)) * ((∫ x : ℝ, x ^ k ∂μ : ℝ) : ℂ) :=
        fun k _ ↦ by
          rw [show (fun x : ℝ ↦ (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) =
              fun x : ℝ ↦ ((Complex.I * (u : ℂ)) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) by
                ext x; simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring,
            integral_const_mul, integral_complex_ofReal]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, integral_const,
        probReal_univ, smul_eq_mul, Complex.ofReal_one, pow_one, Nat.factorial_one,
        hmean, Complex.ofReal_zero, mul_zero, add_zero, Nat.factorial_two, Nat.cast_ofNat,
        hvar, mul_one, show Nat.factorial 3 = 6 by decide, show (∫ x : ℝ, x ^ 3 ∂μ) = γ₃ from rfl]
      rw [mul_pow, Complex.I_sq, show (Complex.I * (u : ℂ)) ^ 3 =
          Complex.I ^ 2 * Complex.I * (u : ℂ) ^ 3 by ring, Complex.I_sq]
      ring
    rw [h0, hsum]
  have hF_meas : ∀ u : ℝ, AEStronglyMeasurable (fun x : ℝ ↦ ‖R (u * x)‖ / |u| ^ 3) μ := fun u ↦
    ((by fun_prop : Continuous fun x : ℝ ↦ ‖R (u * x)‖ / |u| ^ 3).aestronglyMeasurable)
  have hF_bd : ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂μ, ‖‖R (u * x)‖ / |u| ^ 3‖ ≤ |x| ^ 3 / 3 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg u) 3))]
    calc ‖R (u * x)‖ / |u| ^ 3 ≤ (|u * x| ^ 3 / 3) / |u| ^ 3 :=
          div_le_div_of_nonneg_right (hR_bound3 (u * x)) (pow_nonneg (abs_nonneg u) 3)
      _ = |x| ^ 3 / 3 := by
          rw [abs_mul, mul_pow]
          field_simp [abs_ne_zero.mpr hu]
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun u : ℝ ↦ ‖R (u * x)‖ / |u| ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    refine ae_of_all _ fun x ↦ ?_
    have hup : Tendsto (fun u : ℝ ↦ |u| * |x| ^ 4 / 24) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have ht := (((continuous_abs.mul_const (|x| ^ 4)).div_const 24).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun u ↦ div_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg u) 3)) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    calc ‖R (u * x)‖ / |u| ^ 3 ≤ (|u * x| ^ 4 / 24) / |u| ^ 3 :=
          div_le_div_of_nonneg_right (hR_bound4 (u * x)) (pow_nonneg (abs_nonneg u) 3)
      _ = |u| * |x| ^ 4 / 24 := by
          rw [abs_mul, mul_pow]
          field_simp [abs_ne_zero.mpr hu]
  have hdct := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun x : ℝ ↦ |x| ^ 3 / 3) (Eventually.of_forall hF_meas) hF_bd (hint3.div_const 3) hF_lim
  simp only [integral_zero] at hdct
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdct
    (Eventually.of_forall fun u ↦ div_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg u) 3)) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hR_int : Integrable (fun x : ℝ ↦ R (u * x)) μ := by
    refine ((hint3.div_const 3).const_mul (|u| ^ 3)).mono'
      (by dsimp only [R]; exact (by fun_prop : Continuous _).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (hR_bound3 (u * x)).trans_eq (by rw [abs_mul, mul_pow]; ring))
  rw [hcf_diff u, div_le_iff₀ (pow_pos (abs_pos.mpr hu) 3), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  field_simp [abs_ne_zero.mpr hu]

private lemma tendsto_pow_mul_exp_neg_mul_atTop {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-b * (n : ℝ))) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-b * x)) atTop (𝓝 0) := by
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop hb)).const_mul (b⁻¹ ^ k)
    rw [mul_zero] at h2
    refine h2.congr fun x ↦ ?_
    simp only [Function.comp_apply, id_eq, neg_mul]
    rw [mul_pow]
    calc b⁻¹ ^ k * (b ^ k * x ^ k * Real.exp (-(b * x)))
        = (b⁻¹ * b) ^ k * (x ^ k * Real.exp (-(b * x))) := by rw [mul_pow]; ring
      _ = x ^ k * Real.exp (-(b * x)) := by rw [inv_mul_cancel₀ hb.ne', one_pow, one_mul]
  exact hreal.comp tendsto_natCast_atTop_atTop

private lemma integrableOn_Ioc_charFun_pow_sub_cexp_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint1 : Integrable (fun x : ℝ ↦ |x|) μ) {νn : Measure ℝ} [IsProbabilityMeasure νn]
    {n : ℕ} (hn : 1 ≤ n) (hcf : ∀ t : ℝ, charFun νn t = (charFun μ (t / √(n : ℝ))) ^ n)
    {T : ℝ} (_hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ ‖charFun νn t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t)
      (Set.Ioc 0 T) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let M₁ : ℝ := ∫ x : ℝ, |x| ∂μ
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := √(n : ℝ) * M₁ + T / 2)).mono'
    ((((measurable_charFun.sub (by fun_prop)).norm).div measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_pos : 0 < t := ht.1
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht_pos.le), div_le_iff₀ ht_pos]
  have hcf_u : ∀ u : ℝ, ‖charFun μ u - 1‖ ≤ |u| * M₁ := fun u ↦ by
    have hcexp_int : Integrable (fun x : ℝ ↦ Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) μ :=
      Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hcexp_eq : charFun μ u = ∫ x : ℝ, Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) ∂μ := by
      rw [charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun x ↦ congrArg Complex.exp (by push_cast; ring))
    have h1 : (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂μ := by rw [integral_const, probReal_univ, one_smul]
    rw [hcexp_eq, h1, ← integral_sub hcexp_int (integrable_const (1 : ℂ))]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x : ℝ, ‖Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) - 1‖ ∂μ
        ≤ ∫ x : ℝ, |u| * |x| ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hint1.const_mul |u|)
            (ae_of_all _ fun x ↦ by
              have h0 := norm_exp_I_mul_sub_sum_range_le 0 (u * x)
              rw [Complex.ofReal_mul, mul_comm Complex.I] at h0
              simpa [abs_mul] using h0)
      _ = |u| * M₁ := by rw [integral_const_mul]
  have hpow_bd : ‖charFun νn t - 1‖ ≤ √(n : ℝ) * M₁ * t := by
    rw [hcf t]
    have hpow := norm_pow_sub_pow_le (norm_charFun_le_one (μ := μ) (t / √(n : ℝ)))
      (by norm_num : ‖(1 : ℂ)‖ ≤ 1) n
    rw [one_pow, one_pow, mul_one] at hpow
    refine hpow.trans ?_
    refine (mul_le_mul_of_nonneg_left (hcf_u (t / √(n : ℝ))) (Nat.cast_nonneg n)).trans_eq ?_
    rw [abs_div, abs_of_pos ht_pos, abs_of_pos hsq_pos]
    field_simp [hsq_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
  have hexp_bd : ‖1 - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ (T / 2) * t := by
    rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (by positivity))))]
    have hexp1 : 1 - Real.exp (-(t ^ 2 / 2)) ≤ t ^ 2 / 2 := by
      linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]
    nlinarith [ht.1, ht.2]
  have hna := norm_add_le (charFun νn t - 1) (1 - Complex.exp (-((t : ℂ) ^ 2 / 2)))
  calc ‖charFun νn t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖
      = ‖(charFun νn t - 1) + (1 - Complex.exp (-((t : ℂ) ^ 2 / 2)))‖ := by ring_nf
    _ ≤ (√(n : ℝ) * M₁ + T / 2) * t := by linarith [hna, hpow_bd, hexp_bd]

private lemma small_freq_integrand_bound {μ νn : Measure ℝ} {γ₃ η δ : ℝ} {n : ℕ} (hn2 : 2 ≤ n)
    (hcf : ∀ t : ℝ, charFun νn t = (charFun μ (t / √(n : ℝ))) ^ n)
    (hsmall_rem : ∀ u : ℝ, 0 < u → u ≤ δ →
      ‖charFun μ u - (1 - (u : ℂ) ^ 2 / 2 - Complex.I * (γ₃ : ℂ) / 6 * (u : ℂ) ^ 3)‖ ≤ η * u ^ 3)
    (hsmall_feller : ∀ u : ℝ, 0 < u → u ≤ δ → ‖charFun μ u‖ ≤ Real.exp (-(u ^ 2 / 4)))
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ δ * √(n : ℝ)) :
    √(n : ℝ) * (‖charFun νn t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        (1 + (Complex.I * t) ^ 3 * ((γ₃ / (6 * √(n : ℝ)) : ℝ) : ℂ))‖ / t) ≤
      η * (t ^ 2 * Real.exp (-(t ^ 2 / 8))) +
        1 / (8 * √(n : ℝ)) * (t ^ 3 * Real.exp (-(t ^ 2 / 8))) +
        γ₃ ^ 2 / (72 * (n : ℝ) * √(n : ℝ)) * (t ^ 5 * Real.exp (-(t ^ 2 / 8))) +
        γ₃ ^ 2 / (72 * √(n : ℝ)) * (t ^ 5 * Real.exp (-(t ^ 2 / 8))) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let c : ℝ := γ₃ / (6 * √(n : ℝ))
  let u : ℝ := t / √(n : ℝ)
  have hu_pos : 0 < u := div_pos ht_pos hsqn_pos
  have hu_le : u ≤ δ := (div_le_iff₀ hsqn_pos).mpr ht_le
  let z : ℂ := -((u : ℂ) ^ 2 / 2) - Complex.I * (γ₃ : ℂ) / 6 * (u : ℂ) ^ 3
  have hz_eq : z = ((-(u ^ 2 / 2) : ℝ) : ℂ) + ((-(γ₃ / 6 * u ^ 3) : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]; push_cast; ring
  have hz_re : z.re ≤ 0 := by
    rw [hz_eq]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    linarith [sq_nonneg u]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hbn_eq : (Complex.exp z) ^ n =
      Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp ((Complex.I * t) ^ 3 * (c : ℂ)) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1
    have hsqn : (√(n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hn_pos.le, Complex.ofReal_natCast]
    have hsqn_ne : (√(n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqn_pos.ne'
    dsimp only [z, u, c]; push_cast; rw [mul_pow, hI3]
    field_simp [hsqn_ne]
    rw [hsqn]; ring
  have hnorm_a : ‖charFun μ u‖ ≤ Real.exp (-(u ^ 2 / 4)) := hsmall_feller u hu_pos hu_le
  have hnorm_b : ‖Complex.exp z‖ ≤ Real.exp (-(u ^ 2 / 4)) := by
    rw [hz_eq, Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have hexp_half : (Real.exp (-(u ^ 2 / 4))) ^ (n - 1) ≤ Real.exp (-(t ^ 2 / 8)) := by
    rw [← exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
    have hdiv : 1 / 2 ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos, hn_sub]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hu2 : u ^ 2 = t ^ 2 / n := by dsimp only [u]; rw [div_pow, Real.sq_sqrt hn_pos.le]
    rw [hu2]
    calc ((n - 1 : ℕ) : ℝ) * -(t ^ 2 / (n : ℝ) / 4)
        = -(((n - 1 : ℕ) : ℝ) / (n : ℝ) * (t ^ 2 / 4)) := by ring
      _ ≤ -(1 / 2 * (t ^ 2 / 4)) := by gcongr
      _ = -(t ^ 2 / 8) := by ring
  have ha_b : ‖charFun μ u - Complex.exp z‖ ≤ η * u ^ 3 + u ^ 4 / 8 + γ₃ ^ 2 / 72 * u ^ 6 := by
    have h1 : ‖charFun μ u - (1 + z)‖ ≤ η * u ^ 3 := by
      rw [show 1 + z = 1 - (u : ℂ) ^ 2 / 2 - Complex.I * (γ₃ : ℂ) / 6 * (u : ℂ) ^ 3 by
        dsimp only [z]; ring]
      exact hsmall_rem u hu_pos hu_le
    have h2 : ‖Complex.exp z - (1 + z)‖ ≤ u ^ 4 / 8 + γ₃ ^ 2 / 72 * u ^ 6 := by
      have hz2 : ‖z‖ ^ 2 = u ^ 4 / 4 + γ₃ ^ 2 / 36 * u ^ 6 := by
        rw [hz_eq, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]; ring
      exact (norm_exp_sub_one_sub_le hz_re).trans_eq (by rw [hz2]; ring)
    have hrew : charFun μ u - Complex.exp z =
        (charFun μ u - (1 + z)) - (Complex.exp z - (1 + z)) := by ring
    rw [hrew]
    linarith [norm_sub_le (charFun μ u - (1 + z)) (Complex.exp z - (1 + z))]
  have hpow_diff : ‖charFun νn t - (Complex.exp z) ^ n‖ ≤
      (n : ℝ) * Real.exp (-(t ^ 2 / 8)) * (η * u ^ 3 + u ^ 4 / 8 + γ₃ ^ 2 / 72 * u ^ 6) := by
    rw [hcf t]
    calc ‖(charFun μ u) ^ n - (Complex.exp z) ^ n‖
        ≤ (n : ℝ) * (Real.exp (-(u ^ 2 / 4))) ^ (n - 1) * ‖charFun μ u - Complex.exp z‖ :=
          norm_pow_sub_pow_le hnorm_a hnorm_b n
      _ ≤ (n : ℝ) * Real.exp (-(t ^ 2 / 8)) * (η * u ^ 3 + u ^ 4 / 8 + γ₃ ^ 2 / 72 * u ^ 6) := by
          gcongr
  have hpiece2 : ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.exp ((Complex.I * t) ^ 3 * (c : ℂ)) -
        (1 + (Complex.I * t) ^ 3 * (c : ℂ)))‖ ≤
      γ₃ ^ 2 / (72 * (n : ℝ)) * t ^ 6 * Real.exp (-(t ^ 2 / 8)) := by
    let w : ℂ := (Complex.I * (t : ℂ)) ^ 3 * (c : ℂ)
    have hw_eq : w = ((-(t ^ 3 * c) : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]; rw [mul_pow, hI3]; push_cast; ring
    have hw_re : w.re ≤ 0 := by
      rw [hw_eq]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, le_rfl]
    have hw_norm2 : ‖w‖ ^ 2 / 2 = γ₃ ^ 2 / (72 * (n : ℝ)) * t ^ 6 := by
      rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, sq_abs]
      dsimp only [c]; rw [neg_sq, mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    have hexp_t2 : ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ = Real.exp (-(t ^ 2 / 2)) := by
      rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_le8 : Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (-(t ^ 2 / 8)) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    rw [norm_mul, hexp_t2]
    exact (mul_le_mul hexp_le8 ((norm_exp_sub_one_sub_le hw_re).trans_eq hw_norm2)
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  have hD_le : ‖charFun νn t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        (1 + (Complex.I * t) ^ 3 * (c : ℂ))‖ ≤
      (n : ℝ) * Real.exp (-(t ^ 2 / 8)) * (η * u ^ 3 + u ^ 4 / 8 + γ₃ ^ 2 / 72 * u ^ 6) +
        γ₃ ^ 2 / (72 * (n : ℝ)) * t ^ 6 * Real.exp (-(t ^ 2 / 8)) := by
    have hrew : charFun νn t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          (1 + (Complex.I * t) ^ 3 * (c : ℂ)) =
        (charFun νn t - (Complex.exp z) ^ n) + Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          (Complex.exp ((Complex.I * t) ^ 3 * (c : ℂ)) - (1 + (Complex.I * t) ^ 3 * (c : ℂ))) := by
      rw [hbn_eq]; ring
    rw [hrew]; exact (norm_add_le _ _).trans (add_le_add hpow_diff hpiece2)
  have hsqn3 : √(n : ℝ) ^ 3 = (n : ℝ) * √(n : ℝ) := by
    calc √(n : ℝ) ^ 3 = √(n : ℝ) ^ 2 * √(n : ℝ) := by ring
      _ = (n : ℝ) * √(n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
  have hsqn4 : √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
    calc √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 := by ring
      _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
  have hsqn6 : √(n : ℝ) ^ 6 = (n : ℝ) ^ 3 := by
    calc √(n : ℝ) ^ 6 = (√(n : ℝ) ^ 2) ^ 3 := by ring
      _ = (n : ℝ) ^ 3 := by rw [Real.sq_sqrt hn_pos.le]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD_le ht_pos.le)
    hsqn_pos.le).trans_eq ?_
  dsimp only [u]; rw [div_pow, div_pow, div_pow, hsqn3, hsqn4, hsqn6]
  field_simp [ht_pos.ne', hn_pos.ne', hsqn_pos.ne']
  ring_nf
  rw [Real.sq_sqrt hn_pos.le]; ring

/-- Measure-level first-order Edgeworth expansion for any sequence of probability measures `ν n`
whose characteristic functions satisfy `charFun (ν n) t = (charFun μ (t / √n)) ^ n` for `n ≥ 1`.
-/
theorem tendsto_sqrt_mul_sSup_cdf_sub_edgeworthApprox_zero_of_charFun {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hcramer : HasCramerCondition μ)
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν_cf : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, charFun (ν n) t = (charFun μ (t / √(n : ℝ))) ^ n) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * sSup (Set.range fun x : ℝ ↦
        |cdf (ν n) x - edgeworthApprox (∫ x : ℝ, x ^ 3 ∂μ) 1 n x|))
      atTop (𝓝 0) := by
  let γ₃ : ℝ := ∫ x : ℝ, x ^ 3 ∂μ
  let ρ₃ : ℝ := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hρ₃_pos : 0 < ρ₃ := lt_of_lt_of_le zero_lt_one (by
    simpa [ρ₃, hvar] using sqrt_integral_sq_pow_three_le hint3)
  have hint1 : Integrable (fun x : ℝ ↦ |x|) μ := by
    simpa only [pow_one, Real.norm_eq_abs] using
      (integrable_pow_of_integrable_abs_pow (k := 1) (by omega) hint3).norm
  rw [Metric.tendsto_atTop]
  intro ε hε
  let A : ℝ := 100 / (Real.pi * ε) + 1
  have hA_pos : 0 < A := by positivity
  have hA_bound : 24 / (Real.pi * A) < ε / 4 := by
    have h1 : 100 / (Real.pi * ε) < A := by dsimp only [A]; linarith
    have h2 : 100 / ε < Real.pi * A := by
      have := mul_lt_mul_of_pos_left h1 Real.pi_pos
      rwa [show Real.pi * (100 / (Real.pi * ε)) = 100 / ε by field_simp [Real.pi_ne_zero]] at this
    have h3 : 100 < ε * (Real.pi * A) := by rwa [div_lt_iff₀ hε, mul_comm] at h2
    rw [div_lt_iff₀ (mul_pos Real.pi_pos hA_pos)]; linarith
  let η : ℝ := ε / 100
  have hη_pos : 0 < η := by positivity
  have hη_bound : (2 / Real.pi) * (36 * η) < ε / 4 := by
    have h1 : 2 / Real.pi < 2 / 3 := by
      rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_three]
    have h2 : 36 * η = 36 / 100 * ε := by dsimp only [η]; ring
    nlinarith [mul_pos (by positivity : 0 < 36 * η) (by linarith : (0 : ℝ) < 2 / 3 - 2 / Real.pi)]
  have htend_o3 := tendsto_norm_charFun_sub_cubic_div_pow_three_zero hmean hvar hint3
  rw [Metric.tendsto_nhdsWithin_nhds] at htend_o3
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := htend_o3 η hη_pos
  let δ : ℝ := min (δ₁ / 2) (3 / (8 * ρ₃))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (div_pos (by norm_num) (by positivity))
  have hsmall_rem : ∀ u : ℝ, 0 < u → u ≤ δ →
      ‖charFun μ u - (1 - (u : ℂ) ^ 2 / 2 - Complex.I * (γ₃ : ℂ) / 6 * (u : ℂ) ^ 3)‖ ≤
        η * u ^ 3 := by
    intro u hu0 huδ
    have hlt := hδ₁ hu0.ne' (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
      exact huδ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _)
      (pow_nonneg (abs_nonneg u) 3)), abs_of_pos hu0, div_lt_iff₀ (pow_pos hu0 3)] at hlt
    exact hlt.le
  have hsmall_feller : ∀ u : ℝ, 0 < u → u ≤ δ → ‖charFun μ u‖ ≤ Real.exp (-(u ^ 2 / 4)) := by
    intro u hu0 huδ
    have hfel := norm_charFun_le_exp_of_integral_eq_zero hint3 hmean u
    rw [hvar] at hfel
    refine hfel.trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_pos hu0]
    have hmul := mul_le_mul_of_nonneg_right (huδ.trans (min_le_right _ _)) hρ₃_pos.le
    have hdiv : 3 / (8 * ρ₃) * ρ₃ = 3 / 8 := by field_simp [hρ₃_pos.ne']
    have hu_bd : (2 / 3 : ℝ) * u * ρ₃ ≤ 1 / 4 := by linarith
    have : -(u ^ 2 * 1 / 2) + 2 / 3 * u ^ 3 * ρ₃ =
        -(u ^ 2 / 2) + u ^ 2 * ((2 / 3 : ℝ) * u * ρ₃) := by ring
    nlinarith [sq_nonneg u]
  rw [hasCramerCondition_def] at hcramer
  obtain ⟨ρ₀, hρ₀_lt, hρ₀_bd⟩ := hcramer δ hδ_pos
  let ρ : ℝ := max ρ₀ 0
  have hρ_nn : 0 ≤ ρ := le_max_right _ _
  have hρ_lt : ρ < 1 := max_lt hρ₀_lt zero_lt_one
  have hρ_bd : ∀ u : ℝ, δ ≤ |u| → ‖charFun μ u‖ ≤ ρ := fun u hu ↦
    (hρ₀_bd u hu).trans (le_max_left _ _)
  have hsq : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev_M : ∀ᶠ n : ℕ in atTop, 2 * |γ₃ / (6 * (1 : ℝ) ^ 3 * √(n : ℝ))| ≤ 1 / 2 := by
    have ht : Tendsto (fun n : ℕ ↦ 2 * |γ₃ / (6 * (1 : ℝ) ^ 3 * √(n : ℝ))|) atTop (𝓝 0) := by
      simpa using (((tendsto_inv_atTop_zero.comp hsq).const_mul (|γ₃| / 6)).const_mul 2).congr
        fun n ↦ by
          dsimp only [Function.comp_apply]
          simp only [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    exact ht.eventually (eventually_le_nhds (by norm_num))
  have hev_tail1 : ∀ᶠ n : ℕ in atTop,
      (2 / Real.pi) * (4 / √(n : ℝ) + 512 * γ₃ ^ 2 / (72 * (n : ℝ) * √(n : ℝ)) +
        512 * γ₃ ^ 2 / (72 * √(n : ℝ))) < ε / 4 := by
    have hinv := tendsto_inv_atTop_zero.comp hsq
    have hnsq := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hsq)
    have ht := (((hinv.const_mul 4).add (hnsq.const_mul (512 * γ₃ ^ 2 / 72))).add
      (hinv.const_mul (512 * γ₃ ^ 2 / 72))).const_mul (2 / Real.pi)
    simp only [mul_zero, add_zero] at ht
    exact (ht.congr fun n ↦ by dsimp only [Function.comp_apply]; ring).eventually
      (eventually_lt_nhds (by positivity))
  have hev_tail2 : ∀ᶠ n : ℕ in atTop,
      (2 / Real.pi) * (A * √(n : ℝ) / δ) *
        (ρ ^ n + Real.exp (-(δ ^ 2 * (n : ℝ) / 2)) * (1 + |γ₃| * A ^ 3 * (n : ℝ) / 6)) <
        ε / 4 := by
    have htend_rho : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ρ ^ n) atTop (𝓝 0) := by
      rcases hρ_nn.eq_or_lt with hρ0 | hρ_pos
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [← hρ0, zero_pow (by omega), mul_zero]
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_pow_mul_exp_neg_mul_atTop (neg_pos.mpr (Real.log_neg hρ_pos hρ_lt)) 1)
          (Eventually.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hρ_nn n)) ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hsq_le : √(n : ℝ) ≤ (n : ℝ) := by
          have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n), Real.sqrt_nonneg (n : ℝ)]
        have hpow_eq : ρ ^ n = Real.exp (-(-Real.log ρ) * (n : ℝ)) := by
          rw [neg_neg, mul_comm, exp_natCast_mul, Real.exp_log hρ_pos]
        rw [hpow_eq, pow_one]; exact mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le
    have htend_exp : Tendsto (fun n : ℕ ↦ √(n : ℝ) * Real.exp (-(δ ^ 2 * (n : ℝ) / 2)) *
        (1 + |γ₃| * A ^ 3 * (n : ℝ) / 6)) atTop (𝓝 0) := by
      have hlin := (tendsto_pow_mul_exp_neg_mul_atTop (by positivity : 0 < δ ^ 2 / 2) 2).const_mul
        (1 + |γ₃| * A ^ 3 / 6)
      rw [mul_zero] at hlin
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
        (Eventually.of_forall fun n ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hsq_le : √(n : ℝ) ≤ (n : ℝ) := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n), Real.sqrt_nonneg (n : ℝ)]
      have hlin_bd : √(n : ℝ) * (1 + |γ₃| * A ^ 3 * (n : ℝ) / 6) ≤
          (1 + |γ₃| * A ^ 3 / 6) * (n : ℝ) ^ 2 := by
        have h1 : 1 + |γ₃| * A ^ 3 * (n : ℝ) / 6 ≤ (1 + |γ₃| * A ^ 3 / 6) * (n : ℝ) := by
          nlinarith [show 0 ≤ |γ₃| * A ^ 3 / 6 by positivity]
        calc √(n : ℝ) * (1 + |γ₃| * A ^ 3 * (n : ℝ) / 6)
            ≤ (n : ℝ) * ((1 + |γ₃| * A ^ 3 / 6) * (n : ℝ)) :=
              mul_le_mul hsq_le h1 (by positivity) (by positivity)
          _ = (1 + |γ₃| * A ^ 3 / 6) * (n : ℝ) ^ 2 := by ring
      rw [show -(δ ^ 2 * (n : ℝ) / 2) = -(δ ^ 2 / 2) * (n : ℝ) by ring,
        show √(n : ℝ) * Real.exp (-(δ ^ 2 / 2) * (n : ℝ)) * (1 + |γ₃| * A ^ 3 * (n : ℝ) / 6) =
          (√(n : ℝ) * (1 + |γ₃| * A ^ 3 * (n : ℝ) / 6)) * Real.exp (-(δ ^ 2 / 2) * (n : ℝ)) by ring,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlin_bd (Real.exp_pos _).le
    have hsum := (htend_rho.add htend_exp).const_mul ((2 / Real.pi) * (A / δ))
    simp only [add_zero, mul_zero] at hsum
    exact (hsum.congr fun n ↦ by ring).eventually (eventually_lt_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    (hev_M.and (hev_tail1.and hev_tail2)))
  refine ⟨N, fun n hnN ↦ ?_⟩
  obtain ⟨hn2, hM_le, htail1, htail2⟩ := hN n hnN
  have hn1 : 1 ≤ n := by omega
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  let T : ℝ := A * √(n : ℝ)
  have hT_pos : 0 < T := mul_pos hA_pos hsqn_pos
  let c : ℝ := γ₃ / (6 * (1 : ℝ) ^ 3 * √(n : ℝ))
  let D : ℝ → ℂ := fun t ↦ charFun (ν n) t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
    (1 + (Complex.I * t) ^ 3 * (c : ℂ))
  have hint_nu := integrableOn_Ioc_charFun_pow_sub_cexp_div hint1 hn1 (hν_cf n hn1) hT_pos
  have hD_int : IntervalIntegrable (fun t : ℝ ↦ ‖D t‖ / t) volume 0 T := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mpr hint_nu
    have h2 : IntervalIntegrable (fun t : ℝ ↦ |c| * t ^ 2 * Real.exp (-(t ^ 2 / 2))) volume 0 T :=
      (by fun_prop : Continuous _).intervalIntegrable 0 T
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le] at h1 h2 ⊢
    refine (h1.add h2).mono'
      ((((measurable_charFun.sub (by fun_prop)).norm).div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := ht.1
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht_pos.le)]
    have htri : ‖D t‖ ≤ ‖charFun (ν n) t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ +
        |c| * t ^ 3 * Real.exp (-(t ^ 2 / 2)) := by
      rw [show D t = (charFun (ν n) t - Complex.exp (-((t : ℂ) ^ 2 / 2))) -
          Complex.exp (-((t : ℂ) ^ 2 / 2)) * ((Complex.I * t) ^ 3 * (c : ℂ)) by
            dsimp only [D]; ring]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos, Complex.norm_real,
        Real.norm_eq_abs]
      exact le_of_eq (by ring)
    rw [div_le_iff₀ ht_pos, add_mul, div_mul_cancel₀ _ ht_pos.ne']
    exact htri.trans (add_le_add le_rfl (le_of_eq (by ring)))
  let T₁ : ℝ := min T (δ * √(n : ℝ))
  have hT₁_nn : 0 ≤ T₁ := le_min hT_pos.le (mul_nonneg hδ_pos.le hsqn_pos.le)
  have hT₁_le : T₁ ≤ T := min_le_left _ _
  have hsplit_D : ∫ t in (0 : ℝ)..T, ‖D t‖ / t =
      (∫ t in (0 : ℝ)..T₁, ‖D t‖ / t) + ∫ t in T₁..T, ‖D t‖ / t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hD_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hT₁_nn, hT₁_le⟩))))
      (hD_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hT₁_nn, hT₁_le⟩))
        Set.right_mem_uIcc))).symm
  have hI1_bd : (2 / Real.pi) * (√(n : ℝ) * ∫ t in (0 : ℝ)..T₁, ‖D t‖ / t) < ε / 2 := by
    let g₁ : ℝ → ℝ := fun t ↦ η * (t ^ 2 * Real.exp (-(t ^ 2 / 8))) +
      (1 / (8 * √(n : ℝ)) * (t ^ 3 * Real.exp (-(t ^ 2 / 8))) +
        (γ₃ ^ 2 / (72 * (n : ℝ) * √(n : ℝ)) * (t ^ 5 * Real.exp (-(t ^ 2 / 8))) +
          γ₃ ^ 2 / (72 * √(n : ℝ)) * (t ^ 5 * Real.exp (-(t ^ 2 / 8)))))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hT₁_nn
      ((hD_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hT₁_nn, hT₁_le⟩)))).const_mul (√(n : ℝ)))
      ((by fun_prop : Continuous g₁).intervalIntegrable 0 T₁) fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp [g₁, D, hν_cf n hn1 0]
        · have hc_eq : c = γ₃ / (6 * √(n : ℝ)) := by dsimp only [c]; ring
          dsimp only [D, g₁]; rw [hc_eq]
          exact (small_freq_integrand_bound hn2 (hν_cf n hn1) hsmall_rem hsmall_feller ht0
            (ht.2.trans (min_le_right _ _))).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at hmono
    have ha : IntervalIntegrable (fun t : ℝ ↦ η * (t ^ 2 * Real.exp (-(t ^ 2 / 8)))) volume 0 T₁ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 T₁
    have hb : IntervalIntegrable (fun t : ℝ ↦
        1 / (8 * √(n : ℝ)) * (t ^ 3 * Real.exp (-(t ^ 2 / 8)))) volume 0 T₁ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 T₁
    have hc : IntervalIntegrable (fun t : ℝ ↦
        γ₃ ^ 2 / (72 * (n : ℝ) * √(n : ℝ)) * (t ^ 5 * Real.exp (-(t ^ 2 / 8)))) volume 0 T₁ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 T₁
    have hd : IntervalIntegrable (fun t : ℝ ↦
        γ₃ ^ 2 / (72 * √(n : ℝ)) * (t ^ 5 * Real.exp (-(t ^ 2 / 8)))) volume 0 T₁ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 T₁
    have hg₁_eval : ∫ t in (0 : ℝ)..T₁, g₁ t ≤
        36 * η + 4 / √(n : ℝ) + 512 * γ₃ ^ 2 / (72 * (n : ℝ) * √(n : ℝ)) +
          512 * γ₃ ^ 2 / (72 * √(n : ℝ)) := by
      simp only [g₁]
      rw [intervalIntegral.integral_add ha (hb.add (hc.add hd)),
        intervalIntegral.integral_add hb (hc.add hd),
        intervalIntegral.integral_add hc hd,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have i2 : η * ∫ t in (0 : ℝ)..T₁, t ^ 2 * Real.exp (-(t ^ 2 / 8)) ≤ 36 * η :=
        (mul_le_mul_of_nonneg_left (intervalIntegral_sq_exp_neg_sq_div_eight_le hT₁_nn)
          hη_pos.le).trans_eq (by ring)
      have i3 : 1 / (8 * √(n : ℝ)) * ∫ t in (0 : ℝ)..T₁, t ^ 3 * Real.exp (-(t ^ 2 / 8)) ≤
          4 / √(n : ℝ) :=
        (mul_le_mul_of_nonneg_left (intervalIntegral_pow_three_exp_neg_sq_div_eight_le hT₁_nn)
          (by positivity : 0 ≤ 1 / (8 * √(n : ℝ)))).trans_eq (by ring)
      have i5a : γ₃ ^ 2 / (72 * (n : ℝ) * √(n : ℝ)) *
          ∫ t in (0 : ℝ)..T₁, t ^ 5 * Real.exp (-(t ^ 2 / 8)) ≤
          512 * γ₃ ^ 2 / (72 * (n : ℝ) * √(n : ℝ)) :=
        (mul_le_mul_of_nonneg_left (intervalIntegral_pow_five_exp_neg_sq_div_eight_le hT₁_nn)
          (by positivity : 0 ≤ γ₃ ^ 2 / (72 * (n : ℝ) * √(n : ℝ)))).trans_eq (by ring)
      have i5b : γ₃ ^ 2 / (72 * √(n : ℝ)) *
          ∫ t in (0 : ℝ)..T₁, t ^ 5 * Real.exp (-(t ^ 2 / 8)) ≤
          512 * γ₃ ^ 2 / (72 * √(n : ℝ)) :=
        (mul_le_mul_of_nonneg_left (intervalIntegral_pow_five_exp_neg_sq_div_eight_le hT₁_nn)
          (by positivity : 0 ≤ γ₃ ^ 2 / (72 * √(n : ℝ)))).trans_eq (by ring)
      linarith
    have hmul := mul_le_mul_of_nonneg_left (hmono.trans hg₁_eval) (by positivity : 0 ≤ 2 / Real.pi)
    linarith [htail1, hη_bound]
  have hI2_bd : (2 / Real.pi) * (√(n : ℝ) * ∫ t in T₁..T, ‖D t‖ / t) < ε / 4 := by
    rcases le_or_gt A δ with hAδ | hδA
    · dsimp only [T₁]
      rw [min_eq_left (mul_le_mul_of_nonneg_right hAδ hsqn_pos.le),
        intervalIntegral.integral_same, mul_zero, mul_zero]; positivity
    · have hT₁_eq : T₁ = δ * √(n : ℝ) :=
        min_eq_right (mul_le_mul_of_nonneg_right hδA.le hsqn_pos.le)
      have hT₁_lt : T₁ < T := by rw [hT₁_eq]; exact mul_lt_mul_of_pos_right hδA hsqn_pos
      let C₂ : ℝ := (1 / δ) * (ρ ^ n + Real.exp (-(δ ^ 2 * (n : ℝ) / 2)) *
        (1 + |γ₃| * A ^ 3 * (n : ℝ) / 6))
      have hbd2 : ∀ t ∈ Set.Ioc T₁ T, √(n : ℝ) * (‖D t‖ / t) ≤ C₂ := fun t ht ↦ by
        have ht_ge : δ * √(n : ℝ) ≤ t := hT₁_eq ▸ ht.1.le
        have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hδ_pos hsqn_pos) ht_ge
        have h1t : √(n : ℝ) / t ≤ 1 / δ := by rw [div_le_div_iff₀ ht_pos hδ_pos, one_mul]; linarith
        have hcf_bd : ‖charFun (ν n) t‖ ≤ ρ ^ n := by
          rw [hν_cf n hn1 t, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hρ_bd (t / √(n : ℝ)) (by
            rw [abs_of_pos (div_pos ht_pos hsqn_pos), le_div_iff₀ hsqn_pos]; exact ht_ge)) n
        have hge_bd : ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              (1 + (Complex.I * t) ^ 3 * (c : ℂ))‖ ≤
            Real.exp (-(δ ^ 2 * (n : ℝ) / 2)) * (1 + |γ₃| * A ^ 3 * (n : ℝ) / 6) := by
          have hexp_norm : ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ = Real.exp (-(t ^ 2 / 2)) := by
            rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]
          have hexp_le : Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (-(δ ^ 2 * (n : ℝ) / 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have := mul_self_le_mul_self (mul_nonneg hδ_pos.le hsqn_pos.le) ht_ge
            rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq] at this
            linarith
          have hpoly_le : ‖(1 : ℂ) + (Complex.I * t) ^ 3 * (c : ℂ)‖ ≤
              1 + |γ₃| * A ^ 3 * (n : ℝ) / 6 := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos ht_pos, Complex.norm_real, Real.norm_eq_abs]
            have hsq3 : (A * √(n : ℝ)) ^ 3 / √(n : ℝ) = A ^ 3 * (n : ℝ) := by
              rw [mul_pow, show √(n : ℝ) ^ 3 = (n : ℝ) * √(n : ℝ) by
                calc √(n : ℝ) ^ 3 = √(n : ℝ) ^ 2 * √(n : ℝ) := by ring
                  _ = (n : ℝ) * √(n : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]]
              field_simp [hsqn_pos.ne']
            have htc : t ^ 3 * |c| ≤ |γ₃| * A ^ 3 * (n : ℝ) / 6 := by
              have ht3 := pow_le_pow_left₀ ht_pos.le ht.2 3
              rw [show |c| = |γ₃| / (6 * √(n : ℝ)) by
                dsimp only [c]; rw [one_pow, mul_one, abs_div, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hsqn_pos.le]]
              calc t ^ 3 * (|γ₃| / (6 * √(n : ℝ)))
                  ≤ (A * √(n : ℝ)) ^ 3 * (|γ₃| / (6 * √(n : ℝ))) :=
                    mul_le_mul_of_nonneg_right ht3 (by positivity)
                _ = |γ₃| * ((A * √(n : ℝ)) ^ 3 / √(n : ℝ)) / 6 := by ring
                _ = |γ₃| * A ^ 3 * (n : ℝ) / 6 := by rw [hsq3]; ring
            linarith
          rw [norm_mul, hexp_norm]
          exact mul_le_mul hexp_le hpoly_le (norm_nonneg _) (Real.exp_pos _).le
        rw [show √(n : ℝ) * (‖D t‖ / t) = (√(n : ℝ) / t) * ‖D t‖ by ring]
        exact mul_le_mul h1t ((norm_sub_le _ _).trans (add_le_add hcf_bd hge_bd))
          (norm_nonneg _) (by positivity)
      have hmono := intervalIntegral.norm_integral_le_of_norm_le_const (a := T₁) (b := T)
        (C := C₂) fun t ht ↦ by
        rw [Set.uIoc_of_le hT₁_lt.le] at ht
        rw [Real.norm_of_nonneg (mul_nonneg hsqn_pos.le
          (div_nonneg (norm_nonneg (D t)) (lt_of_le_of_lt hT₁_nn ht.1).le))]
        exact hbd2 t ht
      have hint_nn : 0 ≤ ∫ t in T₁..T, √(n : ℝ) * (‖D t‖ / t) :=
        intervalIntegral.integral_nonneg hT₁_lt.le fun t ht ↦
          mul_nonneg hsqn_pos.le (div_nonneg (norm_nonneg (D t)) (hT₁_nn.trans ht.1))
      rw [Real.norm_of_nonneg hint_nn, intervalIntegral.integral_const_mul,
        abs_of_nonneg (sub_nonneg.mpr hT₁_lt.le)] at hmono
      have hmul := mul_le_mul_of_nonneg_left
        (hmono.trans (mul_le_mul_of_nonneg_left (by linarith [hT₁_nn] : T - T₁ ≤ A * √(n : ℝ))
          (by positivity : 0 ≤ C₂))) (by positivity : 0 ≤ 2 / Real.pi)
      exact hmul.trans_lt (lt_of_le_of_lt (le_of_eq (by dsimp only [C₂]; ring)) htail2)
  have hM_tot : √(n : ℝ) * (24 * ((√(2 * Real.pi))⁻¹ + 2 * |c|) / (Real.pi * T)) < ε / 4 := by
    have h1 : √(n : ℝ) * (24 * ((√(2 * Real.pi))⁻¹ + 2 * |c|) / (Real.pi * T)) ≤
        24 / (Real.pi * A) := by
      rw [show √(n : ℝ) * (24 * ((√(2 * Real.pi))⁻¹ + 2 * |c|) / (Real.pi * T)) =
          24 * ((√(2 * Real.pi))⁻¹ + 2 * |c|) / (Real.pi * A) by
        dsimp only [T]; field_simp [hsqn_pos.ne', Real.pi_ne_zero, hA_pos.ne']]
      have hsum_le : (√(2 * Real.pi))⁻¹ + 2 * |c| ≤ 1 := by
        dsimp only [c]; linarith [inv_sqrt_two_pi_le_half, hM_le]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by norm_num) hsum_le) (by positivity)
    exact h1.trans_lt hA_bound
  let B_tot : ℝ := (2 / Real.pi) * (√(n : ℝ) * ∫ t in (0 : ℝ)..T₁, ‖D t‖ / t) +
      (2 / Real.pi) * (√(n : ℝ) * ∫ t in T₁..T, ‖D t‖ / t) +
      √(n : ℝ) * (24 * ((√(2 * Real.pi))⁻¹ + 2 * |c|) / (Real.pi * T))
  have hsSup_le : √(n : ℝ) * sSup (Set.range fun x : ℝ ↦
      |cdf (ν n) x - edgeworthApprox γ₃ 1 n x|) ≤ B_tot := by
    rw [← le_div_iff₀' hsqn_pos]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    refine (le_div_iff₀' hsqn_pos).mpr ?_
    have hsm := mul_le_mul_of_nonneg_left
      (abs_cdf_sub_edgeworthApprox_le_smoothing (ν n) γ₃ 1 n hT_pos hint_nu x) hsqn_pos.le
    refine hsm.trans_eq ?_
    dsimp only [B_tot, D, c] at hsplit_D ⊢; rw [hsplit_D]; ring
  have hsSup_nn : 0 ≤ sSup (Set.range fun x : ℝ ↦
      |cdf (ν n) x - edgeworthApprox γ₃ 1 n x|) :=
    Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hsqn_pos.le hsSup_nn)]
  dsimp only [γ₃, B_tot] at hsSup_le
  exact hsSup_le.trans_lt (by linarith [hI1_bd, hI2_bd, hM_tot])

/-- **First-order Edgeworth expansion for normalized i.i.d. sums under Cramér's condition**. -/
theorem tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P])
    (hcramer : HasCramerCondition (P.map (X 0))) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
            ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
          edgeworthApprox (∫ ω, (X 0 ω - P[X 0]) ^ 3 ∂P) (√Var[X 0; P]) n x|))
      atTop (𝓝 0) := by
  let μ₀ : ℝ := P[X 0]
  let σ : ℝ := √Var[X 0; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  let Y : ℕ → Ω → ℝ := fun j ω ↦ (X j ω - μ₀) / σ
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hY_aem : ∀ j : ℕ, AEMeasurable (Y j) P := fun j ↦ ((hX_aem j).sub_const μ₀).div_const σ
  have hident_Y : ∀ j : ℕ, IdentDistrib (Y j) (Y 0) P P := fun j ↦
    (hident j).comp (u := fun x : ℝ ↦ (x - μ₀) / σ) (by fun_prop)
  let μY : Measure ℝ := P.map (Y 0)
  have hμY_prob : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff (hY_aem 0)).2 inferInstance
  have hX0_int1 : Integrable (X 0) P := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono' hX0_aem.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_or_gt |X 0 ω| 1 with hle | hgt
    · linarith [pow_nonneg (abs_nonneg (X 0 ω)) 3]
    · linarith [pow_le_pow_right₀ hgt.le (by omega : 1 ≤ 3)]
  have hX0_int3_cen : Integrable (fun ω ↦ |X 0 ω - μ₀| ^ 3) P := by
    refine ((hint3.add (integrable_const (|μ₀| ^ 3))).const_mul 4).mono'
      ((continuous_abs.pow 3).measurable.comp_aemeasurable
        (hX0_aem.sub_const μ₀)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs]
    have h1 : |X 0 ω - μ₀| ≤ |X 0 ω| + |μ₀| := abs_sub _ _
    have h2 : (|X 0 ω| + |μ₀|) ^ 3 ≤ 4 * (|X 0 ω| ^ 3 + |μ₀| ^ 3) := by
      nlinarith [abs_nonneg (X 0 ω), abs_nonneg μ₀, sq_nonneg (|X 0 ω| - |μ₀|)]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 3).trans h2
  have hμY_int3 : Integrable (fun y : ℝ ↦ |y| ^ 3) μY := by
    refine (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (hY_aem 0)).mpr ?_
    refine (hX0_int3_cen.const_mul (σ⁻¹ ^ 3)).mono'
      ((continuous_abs.pow 3).measurable.comp_aemeasurable (hY_aem 0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Function.comp_apply, Pi.pow_apply]
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    dsimp only [Y]
    rw [abs_div, abs_of_pos hσ_pos, div_pow, div_eq_mul_inv, mul_comm, inv_pow]
  have hμY_mean : ∫ y : ℝ, y ∂μY = 0 := by
    dsimp only [μY]
    rw [integral_map (hY_aem 0) (f := fun y : ℝ ↦ y) continuous_id.aestronglyMeasurable]
    simp only [Y, integral_div, integral_sub hX0_int1 (integrable_const μ₀),
      integral_const, probReal_univ, one_smul]
    simp [μ₀]
  have hμY_var : ∫ y : ℝ, y ^ 2 ∂μY = 1 := by
    dsimp only [μY]
    rw [integral_map (hY_aem 0) (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)]
    simp only [Y, div_pow, integral_div]
    rw [← variance_eq_integral hX0_aem, show σ ^ 2 = Var[X 0; P] from Real.sq_sqrt hvar.le,
      div_self hvar.ne']
  have hμY_cramer : HasCramerCondition μY :=
    (hasCramerCondition_map_sub_div_iff hX0_aem μ₀ hσ_pos.ne').mpr hcramer
  let ν : ℕ → Measure ℝ := fun n ↦
    P.map fun ω ↦ (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - μ₀)
  have hν_prob : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff ((Finset.aemeasurable_fun_sum _ fun j _ ↦
      (hX_aem j).sub_const μ₀).const_mul _)).2 inferInstance
  have hν_cf : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, charFun (ν n) t = (charFun μY (t / √(n : ℝ))) ^ n := by
    intro n hn t
    have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsum_eq : (fun ω ↦ (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - μ₀)) =
        fun ω ↦ ∑ j ∈ Finset.range n, ((√(n : ℝ))⁻¹ * Y j ω) := by
      ext ω; simp only [Y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hσ_pos.ne', hsqn_pos.ne']
    have hind_Y : iIndepFun Y P := hind.comp (fun _ x ↦ (x - μ₀) / σ) (fun _ ↦ by fun_prop)
    let Z : ℕ → Ω → ℝ := fun j ω ↦ (√(n : ℝ))⁻¹ * Y j ω
    have hind_Z : iIndepFun Z P :=
      hind_Y.comp (fun _ y ↦ (√(n : ℝ))⁻¹ * y) (fun _ ↦ by fun_prop)
    have hprod := (hind_Z.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
      fun j _ ↦ (hY_aem j).const_mul _
    dsimp only [ν]
    rw [hsum_eq, congrFun hprod t, Finset.prod_apply]
    have hterm : ∀ j ∈ Finset.range n,
        charFun (P.map fun ω ↦ (√(n : ℝ))⁻¹ * Y j ω) t = charFun μY (t / √(n : ℝ)) := fun j _ ↦ by
      rw [charFun_map_mul_comp (hY_aem j), (hident_Y j).map_eq,
        show (√(n : ℝ))⁻¹ * t = t / √(n : ℝ) by ring]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hmain := tendsto_sqrt_mul_sSup_cdf_sub_edgeworthApprox_zero_of_charFun
    hμY_mean hμY_var hμY_int3 hμY_cramer hν_cf
  have hγ₃_eq : ∫ y : ℝ, y ^ 3 ∂μY = (∫ ω, (X 0 ω - μ₀) ^ 3 ∂P) / σ ^ 3 := by
    dsimp only [μY]
    rw [integral_map (hY_aem 0) (f := fun y : ℝ ↦ y ^ 3) (by fun_prop)]
    simp only [Y, div_pow, integral_div]
  have hedg_eq : ∀ n : ℕ, ∀ x : ℝ,
      edgeworthApprox (∫ y : ℝ, y ^ 3 ∂μY) 1 n x =
        edgeworthApprox (∫ ω, (X 0 ω - μ₀) ^ 3 ∂P) σ n x := fun n x ↦ by
    simp only [edgeworthApprox_def, hγ₃_eq, one_pow, mul_one]; congr 2; ring
  have hcdf_eq : ∀ n : ℕ, ∀ x : ℝ,
      cdf (ν n) x = P.real {ω | (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - μ₀) ≤ x} :=
    fun n x ↦ by
      rw [Measure.cdf_map P _ ((Finset.aemeasurable_fun_sum _ fun j _ ↦
        (hX_aem j).sub_const μ₀).const_mul _)]; rfl
  refine hmain.congr fun n ↦ ?_
  congr 2; ext r; simp only [Set.mem_range]
  refine exists_congr fun y ↦ ?_
  rw [hcdf_eq n y, hedg_eq n y]

private lemma integrable_abs_pow_three_of_zero_mem_interior {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_aem : AEMeasurable X P)
    (hexp : (0 : ℝ) ∈ interior (integrableExpSet X P)) :
    Integrable (fun ω ↦ |X ω| ^ 3) P := by
  have hint4 := integrable_pow_of_mem_interior_integrableExpSet hexp 4
  refine ((integrable_const (1 : ℝ)).add hint4).mono'
    ((continuous_abs.pow 3).measurable.comp_aemeasurable hX_aem).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs]
  rcases le_or_gt |X ω| 1 with hle | hgt
  · have hnn : 0 ≤ X ω ^ 4 := by positivity
    linarith [pow_le_one₀ (abs_nonneg (X ω)) hle (n := 3), hnn]
  · have hpow := pow_le_pow_right₀ hgt.le (by omega : 3 ≤ 4)
    rw [show |X ω| ^ 4 = X ω ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
      at hpow
    linarith

/-- Equivalent form of `tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero` with Cramér's condition on
the standardized variable `(X 0 - P[X 0]) / √Var[X 0; P]`. -/
theorem tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero_of_standardized {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P])
    (hcramer : HasCramerCondition (P.map fun ω ↦ (X 0 ω - P[X 0]) / √Var[X 0; P])) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
            ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
          edgeworthApprox (∫ ω, (X 0 ω - P[X 0]) ^ 3 ∂P) (√Var[X 0; P]) n x|))
      atTop (𝓝 0) :=
  tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero hind hident hint3 hvar
    ((hasCramerCondition_map_sub_div_iff (hident 0).aemeasurable_fst P[X 0]
      (Real.sqrt_pos.mpr hvar).ne').mp hcramer)

/-- **First-order Edgeworth expansion in cumulant form** when
`0 ∈ interior (integrableExpSet (X 0) P)`. -/
theorem tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero_cumulant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hexp : (0 : ℝ) ∈ interior (integrableExpSet (X 0) P)) (hvar : 0 < Var[X 0; P])
    (hcramer : HasCramerCondition (P.map (X 0))) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
            ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
          edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) n x|))
      atTop (𝓝 0) := by
  have hk3 : cumulant (X 0) 3 P = ∫ ω, (X 0 ω - P[X 0]) ^ 3 ∂P := by
    rw [cumulant_three_eq_centralMoment hexp]; simp only [centralMoment, Pi.pow_apply, Pi.sub_apply]
  rw [hk3]
  exact tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero hind hident
    (integrable_abs_pow_three_of_zero_mem_interior (hident 0).aemeasurable_fst hexp) hvar hcramer

/-- Pointwise `o(n ^ (-1 / 2))` specialization at any fixed `x : ℝ`. -/
theorem tendsto_sqrt_mul_abs_cdf_sub_edgeworthApprox_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P])
    (hcramer : HasCramerCondition (P.map (X 0))) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) *
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
            ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
          edgeworthApprox (∫ ω, (X 0 ω - P[X 0]) ^ 3 ∂P) (√Var[X 0; P]) n x|)
      atTop (𝓝 0) := by
  have hsup := tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero hind hident hint3 hvar hcramer
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left (le_csSup ?_ ⟨x, rfl⟩)
      (Real.sqrt_nonneg _))
  refine ⟨1 + |(∫ ω, (X 0 ω - P[X 0]) ^ 3 ∂P) / (6 * (√Var[X 0; P]) ^ 3 * √(n : ℝ))|, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hae : AEMeasurable
      (fun ω ↦ (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])) P :=
    (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hident j).aemeasurable_fst.sub_const _).const_mul _
  have hle := abs_cdf_sub_edgeworthApprox_le (P.map fun ω ↦ (√Var[X 0; P] * √(n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, (X j ω - P[X 0])) (∫ ω, (X 0 ω - P[X 0]) ^ 3 ∂P)
      (√Var[X 0; P]) n y
  rw [Measure.cdf_map P _ hae] at hle
  exact hle

/-- Pointwise cumulant form of the first-order Edgeworth expansion. -/
theorem tendsto_sqrt_mul_abs_cdf_sub_edgeworthApprox_zero_cumulant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hexp : (0 : ℝ) ∈ interior (integrableExpSet (X 0) P)) (hvar : 0 < Var[X 0; P])
    (hcramer : HasCramerCondition (P.map (X 0))) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) *
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
            ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
          edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) n x|)
      atTop (𝓝 0) := by
  have hk3 : cumulant (X 0) 3 P = ∫ ω, (X 0 ω - P[X 0]) ^ 3 ∂P := by
    rw [cumulant_three_eq_centralMoment hexp]; simp only [centralMoment, Pi.pow_apply, Pi.sub_apply]
  rw [hk3]
  exact tendsto_sqrt_mul_abs_cdf_sub_edgeworthApprox_zero hind hident
    (integrable_abs_pow_three_of_zero_mem_interior (hident 0).aemeasurable_fst hexp) hvar hcramer x

/-- Canonical `Measure.infinitePi` formulation of the first-order Edgeworth expansion. -/
theorem tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero_infinitePi (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hvar : 0 < Var[id; μ]) (hcramer : HasCramerCondition μ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[id; μ] * √(n : ℝ))⁻¹ *
            ∑ j ∈ Finset.range n, (X j ω - ∫ y : ℝ, y ∂μ) ≤ x} -
          edgeworthApprox (∫ y : ℝ, (y - ∫ z : ℝ, z ∂μ) ^ 3 ∂μ) (√Var[id; μ]) n x|))
      atTop (𝓝 0) := by
  intro P X
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hind : iIndepFun X P := infinitePi_eval_iIndepFun μ
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := infinitePi_eval_identDistrib μ
  have hint3_P : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp ((hmp 0).map_eq ▸ hint3)
  have hident0 : IdentDistrib (X 0) id P μ :=
    ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
      (hmp 0).map_eq.trans Measure.map_id.symm⟩
  have hvar_eq : Var[X 0; P] = Var[id; μ] := hident0.variance_eq
  have hmean_eq : P[X 0] = ∫ y : ℝ, y ∂μ := by simpa only [id_eq] using hident0.integral_eq
  have hκ_eq : ∫ ω, (X 0 ω - ∫ y : ℝ, y ∂μ) ^ 3 ∂P =
      ∫ y : ℝ, (y - ∫ z : ℝ, z ∂μ) ^ 3 ∂μ := by
    simpa only [Function.comp_def, id_eq] using
      (hident0.comp (u := fun y : ℝ ↦ (y - ∫ z : ℝ, z ∂μ) ^ 3) (by fun_prop)).integral_eq
  have hcramer_P : HasCramerCondition (P.map (X 0)) := by rwa [(hmp 0).map_eq]
  have hbase := tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero hind hident hint3_P
    (hvar_eq ▸ hvar) hcramer_P
  simp_rw [hvar_eq, hmean_eq, hκ_eq] at hbase
  exact hbase

/-! ### 5. Non-Vacuity Witnesses and Rademacher Sharpness Counterexample -/

private lemma integrableExpSet_eval_infinitePi_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    integrableExpSet (fun ω : ℕ → ℝ ↦ ω 0) (Measure.infinitePi fun _ ↦ μ) =
      integrableExpSet id μ := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ μ
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ)
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
  have hc : Continuous (fun x : ℝ ↦ Real.exp (t * x)) := by fun_prop
  have him := (integrable_map_measure (μ := P) hc.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).symm
  rw [(hmp 0).map_eq] at him
  exact him

private lemma infinitePi_edgeworth_base {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hexp : (0 : ℝ) ∈ interior (integrableExpSet id μ)) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    iIndepFun X P ∧ (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
      IdentDistrib (X 0) id P μ ∧ (0 : ℝ) ∈ interior (integrableExpSet (X 0) P) ∧
      P.map (X 0) = μ := by
  intro P X
  have hexp_P : (0 : ℝ) ∈ interior (integrableExpSet (X 0) P) := by
    rwa [integrableExpSet_eval_infinitePi_zero μ]
  exact ⟨infinitePi_eval_iIndepFun μ, infinitePi_eval_identDistrib μ,
    infinitePi_eval_zero_identDistrib μ, hexp_P,
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).map_eq⟩

private lemma infinitePi_edgeworth_witness_of {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hexp : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (hvar : 0 < Var[id; μ])
    (hcramer : HasCramerCondition μ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    iIndepFun X P ∧ (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
      (0 : ℝ) ∈ interior (integrableExpSet (X 0) P) ∧ 0 < Var[X 0; P] ∧
      HasCramerCondition (P.map (X 0)) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * sSup (Set.range fun x : ℝ ↦
          |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
              ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
            edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) n x|))
        atTop (𝓝 0) := by
  intro P X
  obtain ⟨hind, hident, hident0, hexp_P, hmap⟩ := infinitePi_edgeworth_base hexp
  have hvar_P : 0 < Var[X 0; P] := hident0.variance_eq ▸ hvar
  have hcramer_P : HasCramerCondition (P.map (X 0)) := hmap ▸ hcramer
  exact ⟨hind, hident, hexp_P, hvar_P, hcramer_P,
    tendsto_sqrt_mul_cdf_sub_edgeworthApprox_zero_cumulant hind hident hexp_P hvar_P hcramer_P⟩

/-- Active `[Nontrivial]` non-vacuity witness on `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem exists_edgeworth_uniform_witness :
    Nontrivial ℝ ∧
      ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        (0 : ℝ) ∈ interior (integrableExpSet (X 0) P) ∧
        0 < Var[X 0; P] ∧ HasCramerCondition (P.map (X 0)) ∧
        cumulant (X 0) 3 P = 0 ∧
        Tendsto (fun n : ℕ ↦ √(n : ℝ) * sSup (Set.range fun x : ℝ ↦
            |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
                ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
              edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) n x|))
          atTop (𝓝 0) := by
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hexp_μ : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    rw [TauCeti.Probability.integrableExpSet_id_uniformMeasure, interior_univ]
    exact Set.mem_univ 0
  have hvar_μ : Var[id; μ] = 1 / 12 := by
    rw [TauCeti.Probability.variance_id_uniformMeasure zero_le_one]; norm_num
  have hmean_μ : ∫ y : ℝ, y ∂μ = 1 / 2 :=
    (TauCeti.Probability.integral_id_uniformMeasure zero_lt_one).trans (by norm_num)
  have hk3 : cumulant (fun ω : ℕ → ℝ ↦ ω 0) 3 (Measure.infinitePi fun _ : ℕ ↦ μ) = 0 := by
    have hident0 := infinitePi_eval_zero_identDistrib μ
    have hexp_P : (0 : ℝ) ∈ interior (integrableExpSet (fun ω : ℕ → ℝ ↦ ω 0)
        (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
      rwa [integrableExpSet_eval_infinitePi_zero μ]
    have hmean_eq : (Measure.infinitePi fun _ : ℕ ↦ μ)[fun ω : ℕ → ℝ ↦ ω 0] = 1 / 2 := by
      simpa only [id_eq] using hident0.integral_eq.trans hmean_μ
    rw [cumulant_three_eq_centralMoment hexp_P]
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hmean_eq]
    rw [show ∫ ω, (ω 0 - 1 / 2) ^ 3 ∂(Measure.infinitePi fun _ : ℕ ↦ μ) =
        ∫ y : ℝ, (y - 1 / 2) ^ 3 ∂μ by
      simpa only [Function.comp_def, id_eq] using
        (hident0.comp (u := fun y : ℝ ↦ (y - 1 / 2) ^ 3) (by fun_prop)).integral_eq,
      TauCeti.Probability.integral_uniformMeasure zero_le_one]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 4 / 4) ((t - 1 / 2) ^ 3) t := fun t _ ↦
      ((((hasDerivAt_id t).sub_const (1 / 2)).pow 4).div_const 4).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]; norm_num
  obtain ⟨hind, hident, hexp, hvar, hcramer, htend⟩ :=
    infinitePi_edgeworth_witness_of hexp_μ (by rw [hvar_μ]; positivity)
      hasCramerCondition_uniformMeasure_zero_one
  exact ⟨inferInstance, _, _, inferInstance, hind, hident, hexp, hvar, hcramer, hk3, htend⟩

/-- Active non-Gaussian, nonzero-skewness (`cumulant (X 0) 3 P = 2 ≠ 0`) witness on
`expMeasure 1`. -/
theorem exists_edgeworth_exponential_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        (0 : ℝ) ∈ interior (integrableExpSet (X 0) P) ∧
        0 < Var[X 0; P] ∧ HasCramerCondition (P.map (X 0)) ∧
        cumulant (X 0) 3 P = 2 ∧
        Tendsto (fun n : ℕ ↦ √(n : ℝ) * sSup (Set.range fun x : ℝ ↦
            |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
                ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
              edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) n x|))
          atTop (𝓝 0) := by
  have := isProbabilityMeasure_expMeasure one_pos
  let μ : Measure ℝ := expMeasure 1
  have hexp_μ : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    rw [TauCeti.Probability.integrableExpSet_id_expMeasure one_pos, interior_Iio]; exact zero_lt_one
  have hvar_μ : Var[id; μ] = 1 := by
    rw [TauCeti.Probability.variance_id_expMeasure one_pos]; norm_num
  have hk3 : cumulant (fun ω : ℕ → ℝ ↦ ω 0) 3 (Measure.infinitePi fun _ : ℕ ↦ μ) = 2 := by
    have hident0 := infinitePi_eval_zero_identDistrib μ
    have hexp_P : (0 : ℝ) ∈ interior (integrableExpSet (fun ω : ℕ → ℝ ↦ ω 0)
        (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
      rwa [integrableExpSet_eval_infinitePi_zero μ]
    rw [cumulant_three_eq_moment hexp_P]
    have hm_eq : ∀ k : ℕ, moment (fun ω : ℕ → ℝ ↦ ω 0) k (Measure.infinitePi fun _ : ℕ ↦ μ) =
        ∫ y : ℝ, y ^ k ∂μ := fun k ↦ by
      simp only [moment_def, Pi.pow_apply]
      simpa only [Function.comp_def, id_eq] using
        (hident0.comp (u := fun y : ℝ ↦ y ^ k) (by fun_prop)).integral_eq
    have hm1 : ∫ y : ℝ, y ∂μ = 1 :=
      (TauCeti.Probability.integral_id_expMeasure one_pos).trans inv_one
    have hm2 : ∫ y : ℝ, y ^ 2 ∂μ = 2 :=
      (TauCeti.Probability.integral_pow_expMeasure one_pos 2).trans (by norm_num [Nat.factorial])
    have hm3 : ∫ y : ℝ, y ^ 3 ∂μ = 6 :=
      (TauCeti.Probability.integral_pow_expMeasure one_pos 3).trans (by norm_num [Nat.factorial])
    rw [hm_eq 3, hm_eq 2, hm_eq 1]; simp only [pow_one]; rw [hm3, hm2, hm1]; norm_num
  obtain ⟨hind, hident, hexp, hvar, hcramer, htend⟩ :=
    infinitePi_edgeworth_witness_of hexp_μ (by rw [hvar_μ]; exact zero_lt_one)
      (hasCramerCondition_of_withDensity (TauCeti.Probability.expMeasure_eq_withDensity 1))
  exact ⟨_, _, inferInstance, hind, hident, hexp, hvar, hcramer, hk3, htend⟩

private lemma four_mul_centralBinom_sq_ge :
    ∀ k : ℕ, 1 ≤ k → 4 ^ (2 * k) ≤ 4 * k * (Nat.centralBinom k) ^ 2
  | 0, hk => by omega
  | 1, _ => by simp [Nat.centralBinom]
  | k + 2, _ => by
    have ih := four_mul_centralBinom_sq_ge (k + 1) (by omega)
    have hrec :
        (k + 2) * Nat.centralBinom (k + 2) = 2 * (2 * k + 3) * Nat.centralBinom (k + 1) := by
      have h := Nat.succ_mul_centralBinom_succ (k + 1)
      ring_nf at h ⊢; exact h
    have hstep : (k + 2) ^ 2 * (4 ^ (2 * (k + 2))) ≤
        (k + 2) ^ 2 * (4 * (k + 2) * (Nat.centralBinom (k + 2)) ^ 2) := by
      have hquad : 4 * (k + 1) * (k + 2) ≤ (2 * k + 3) ^ 2 := by nlinarith
      calc (k + 2) ^ 2 * (4 ^ (2 * (k + 2)))
          = 16 * (k + 2) ^ 2 * 4 ^ (2 * (k + 1)) := by ring
        _ ≤ 16 * (k + 2) ^ 2 * (4 * (k + 1) * (Nat.centralBinom (k + 1)) ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = 16 * (k + 2) * (4 * (k + 1) * (k + 2)) * (Nat.centralBinom (k + 1)) ^ 2 := by ring
        _ ≤ 16 * (k + 2) * (2 * k + 3) ^ 2 * (Nat.centralBinom (k + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hquad)
        _ = 4 * (k + 2) * (2 * (2 * k + 3) * Nat.centralBinom (k + 1)) ^ 2 := by ring
        _ = 4 * (k + 2) * ((k + 2) * Nat.centralBinom (k + 2)) ^ 2 := by rw [hrec]
        _ = (k + 2) ^ 2 * (4 * (k + 2) * (Nat.centralBinom (k + 2)) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

/-- **Sharpness counterexample for Cramér's condition**: symmetric i.i.d. Rademacher variables
fail `HasCramerCondition (P.map (X 0))` and fail the `o(n ^ (-1 / 2))` Edgeworth bound at `x = 0`
along every even sample size `n = 2 * (m + 1)` despite `0 ∈ interior (integrableExpSet (X 0) P)`
and `cumulant (X 0) 3 P = 0`. -/
theorem exists_not_tendsto_sqrt_mul_edgeworth_rademacher :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
      (0 : ℝ) ∈ interior (integrableExpSet (X 0) P) ∧
      0 < Var[X 0; P] ∧ cumulant (X 0) 3 P = 0 ∧
      ¬ HasCramerCondition (P.map (X 0)) ∧
      (∀ m : ℕ,
        let n : ℕ := 2 * (m + 1)
        1 / 4 ≤ √(n : ℝ) *
          |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
              ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ 0} -
            edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) n 0|) ∧
      ¬ Tendsto (fun n : ℕ ↦ √(n : ℝ) * sSup (Set.range fun x : ℝ ↦
          |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
              ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
            edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) n x|))
        atTop (𝓝 0) := by
  let μ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hexp_μ : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    rw [TauCeti.Probability.integrableExpSet_id_rademacherMeasure, interior_univ]
    exact Set.mem_univ 0
  obtain ⟨hind, hident, hident0, hexp, hmap⟩ := infinitePi_edgeworth_base hexp_μ
  have hvar_eq : Var[X 0; P] = 1 :=
    hident0.variance_eq.trans TauCeti.Probability.variance_id_rademacherMeasure
  have hmean_eq : P[X 0] = 0 := by
    simpa only [id_eq] using
      hident0.integral_eq.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hk3 : cumulant (X 0) 3 P = 0 :=
    (cumulant_congr_identDistrib (n := 3) hident0).trans cumulant_id_rademacherMeasure_three
  have hnot_cramer : ¬ HasCramerCondition (P.map (X 0)) :=
    hmap ▸ not_hasCramerCondition_rademacherMeasure
  have heven_lb : ∀ m : ℕ,
      let n : ℕ := 2 * (m + 1)
      1 / 4 ≤ √(n : ℝ) *
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
            ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ 0} -
          edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) n 0| := by
    intro m n
    have hn_pos : (0 : ℝ) < n := by dsimp only [n]; positivity
    have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [hvar_eq, Real.sqrt_one, one_mul, hmean_eq, hk3, edgeworthApprox_zero_left,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    simp_rw [sub_zero]
    have hset_le : {ω : ℕ → ℝ | (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ 0} =
        {ω : ℕ → ℝ | ∑ j ∈ Finset.range n, X j ω ≤ 0} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (mul_nonpos_iff.mp h).elim (fun h1 ↦ h1.2)
          (fun h1 ↦ absurd h1.1 (not_le.mpr (inv_pos.mpr hsqn_pos))),
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hsqn_pos.le) h⟩
    rw [hset_le]
    let S : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, X j ω
    have hS_meas : Measurable S := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    have hS_symm : P.map (fun ω ↦ -S ω) = P.map S := by
      refine Measure.ext_of_charFun (funext fun t ↦ ?_)
      have hprod := (hind.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
        fun j _ ↦ (measurable_pi_apply j).aemeasurable
      have hcf_S : ∀ u : ℝ, charFun (P.map S) u = (Real.cos u : ℂ) ^ n := fun u ↦ by
        rw [congrFun hprod u, Finset.prod_apply]
        have hterm : ∀ j ∈ Finset.range n, charFun (P.map (X j)) u = (Real.cos u : ℂ) :=
          fun j _ ↦ by rw [(hmp j).map_eq, TauCeti.Probability.charFun_rademacherMeasure]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
      rw [show (fun ω ↦ -S ω) = fun ω ↦ (-1 : ℝ) * S ω by ext ω; ring,
        charFun_map_mul_comp hS_meas.aemeasurable, hcf_S, hcf_S, neg_one_mul, Real.cos_neg]
    have hlt_gt : P.real {ω | S ω < 0} = P.real {ω | 0 < S ω} := by
      change P.real (S ⁻¹' Set.Iio 0) = P.real (S ⁻¹' Set.Ioi 0)
      have hsymm' : P.map (-S) = P.map S := hS_symm
      rw [← map_measureReal_apply hS_meas measurableSet_Iio, ← hsymm',
        map_measureReal_apply hS_meas.neg measurableSet_Iio]
      congr 1; ext ω; simp
    have hpart1 : P.real {ω | S ω ≤ 0} = P.real {ω | S ω < 0} + P.real {ω | S ω = 0} := by
      have hmeas0 : MeasurableSet {ω | S ω = 0} := hS_meas (measurableSet_singleton 0)
      rw [← measureReal_union (s₁ := {ω | S ω < 0}) (s₂ := {ω | S ω = 0})
        (Set.disjoint_iff.mpr fun ω ⟨h1, h2⟩ ↦ h1.ne h2) hmeas0]
      congr 1; ext ω; simp [le_iff_lt_or_eq]
    have hpart2 : P.real {ω | S ω ≤ 0} + P.real {ω | 0 < S ω} = 1 := by
      have hmeas_pos : MeasurableSet {ω | 0 < S ω} := hS_meas measurableSet_Ioi
      rw [← measureReal_union (s₁ := {ω | S ω ≤ 0}) (s₂ := {ω | 0 < S ω})
        (Set.disjoint_iff.mpr fun ω ⟨h1, h2⟩ ↦ by
          change S ω ≤ 0 at h1; change 0 < S ω at h2; exact not_lt_of_ge h1 h2) hmeas_pos,
        show {ω | S ω ≤ 0} ∪ {ω | 0 < S ω} = Set.univ by ext ω; simp [le_or_gt], probReal_univ]
    have hhalf_eq : P.real {ω | S ω ≤ 0} - 1 / 2 = (1 / 2) * P.real {ω | S ω = 0} := by linarith
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let g : ℝ → ℕ := fun x ↦ if x = 1 then 1 else 0
    have hg_meas : Measurable g :=
      measurable_const.ite (measurableSet_singleton (1 : ℝ)) measurable_const
    have hg_map : μ.map g = ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p := by
      have hp1 : unitInterval.toNNReal p = (1 / 2 : ℝ≥0) := by ext; norm_num [p]
      have hp2 : unitInterval.toNNReal (unitInterval.symm p) = (1 / 2 : ℝ≥0) := by
        ext; simp [p]; norm_num
      rw [show μ = (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac 1 from
          TauCeti.Probability.rademacherMeasure_eq,
        Measure.map_add _ _ hg_meas,
        Measure.map_smul _ hg_meas.aemeasurable,
        Measure.map_smul _ hg_meas.aemeasurable,
        Measure.map_dirac' hg_meas (-1),
        Measure.map_dirac' hg_meas 1, bernoulliMeasure_def, hp1, hp2, add_comm]
      norm_num [g]
    let B : Fin n → (ℕ → ℝ) → ℕ := fun i ω ↦ g (X i.val ω)
    have hB_indep : iIndepFun B P :=
      (hind.precomp Fin.val_injective).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hB_law : ∀ i : Fin n, HasLaw (B i) (bernoulliMeasure (1 : ℕ) 0 p) P := fun i ↦
      ⟨(hg_meas.comp (measurable_pi_apply i.val)).aemeasurable, by
        rw [show B i = g ∘ X i.val from rfl,
          ← Measure.map_map hg_meas (measurable_pi_apply i.val),
          (hmp i.val).map_eq, hg_map]⟩
    have hB_sum : HasLaw (fun ω ↦ ∑ i : Fin n, B i ω) (binomial n p) P := by
      simpa only [Fintype.card_fin] using
        TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hB_indep hB_law
    have hae_pm : ∀ᵐ ω ∂P, ∀ i : Fin n, X i.val ω = 1 ∨ X i.val ω = -1 := by
      rw [ae_all_iff]; intro i
      exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (hmp i.val).map_eq
    have hae_eq : {ω | S ω = 0} =ᵐ[P] {ω | ∑ i : Fin n, B i ω = m + 1} := by
      filter_upwards [hae_pm] with ω hω
      have hS_eq : S ω = 2 * ((∑ i : Fin n, B i ω : ℕ) : ℝ) - (n : ℝ) := by
        dsimp only [S]; rw [Finset.sum_range]
        have hterm : ∀ i : Fin n, X i.val ω = 2 * (B i ω : ℝ) - 1 := fun i ↦ by
          rcases hω i with hi | hi <;> simp [B, g, hi] <;> norm_num
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_one, ← Finset.mul_sum, Nat.cast_sum]
      rw [hS_eq]
      exact ⟨fun h0 ↦ Nat.cast_injective (R := ℝ) (by
          have hn' : (n : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by dsimp only [n]; push_cast; ring
          rw [hn'] at h0; linarith),
        fun hsum ↦ by rw [hsum]; dsimp only [n]; push_cast; ring⟩
    have hB_sum_meas : Measurable (fun ω ↦ ∑ i : Fin n, B i ω) :=
      Finset.measurable_sum _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i.val)
    have hS_zero : P.real {ω | S ω = 0} = ((m + 1).centralBinom : ℝ) / 4 ^ (m + 1) := by
      rw [measureReal_congr hae_eq,
        show {ω | ∑ i : Fin n, B i ω = m + 1} = (fun ω ↦ ∑ i : Fin n, B i ω) ⁻¹' {m + 1} from rfl,
        ← map_measureReal_apply hB_sum_meas (measurableSet_singleton _), hB_sum.map_eq,
        binomial_real_singleton]
      have hch : n.choose (m + 1) = (m + 1).centralBinom := by
        dsimp only [n]; rw [Nat.centralBinom_eq_two_mul_choose]
      have hp_val : (p : ℝ) = 1 / 2 := rfl
      rw [hch, hp_val, show n - (m + 1) = m + 1 by dsimp only [n]; omega,
        mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * (1 - 1 / 2) = (4 : ℝ)⁻¹ by norm_num,
        inv_pow, div_eq_mul_inv]
    have hbin_lb : (4 ^ (m + 1) : ℝ) ^ 2 ≤
        4 * ((m + 1 : ℕ) : ℝ) * ((m + 1).centralBinom : ℝ) ^ 2 := by
      have hnat := four_mul_centralBinom_sq_ge (m + 1) (by omega)
      have hsq4 : (4 ^ (m + 1)) ^ 2 = 4 ^ (2 * (m + 1)) := by rw [← pow_mul, mul_comm]
      rw [← hsq4] at hnat
      exact_mod_cast hnat
    rw [hhalf_eq, hS_zero, abs_of_nonneg (by positivity)]
    have hsq_ge : (1 / 4 : ℝ) ^ 2 ≤
        (√(n : ℝ) * ((1 / 2) * (((m + 1).centralBinom : ℝ) / 4 ^ (m + 1)))) ^ 2 := by
      have h16 : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
      have hrhs : (√(n : ℝ) * ((1 / 2) * (((m + 1).centralBinom : ℝ) / 4 ^ (m + 1)))) ^ 2 =
          ((n : ℝ) * ((m + 1).centralBinom : ℝ) ^ 2) / (4 * (4 ^ (m + 1) : ℝ) ^ 2) := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring
      rw [h16, hrhs, div_le_div_iff₀ (by norm_num) (by positivity)]
      have hn_eq : (n : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by dsimp only [n]; push_cast; ring
      rw [hn_eq]
      nlinarith [hbin_lb]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_ge
  refine ⟨P, X, inferInstance, hind, hident, hexp, by rw [hvar_eq]; exact zero_lt_one, hk3,
    hnot_cramer, heven_lb, fun htend ↦ ?_⟩
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 4) (by norm_num)
  let m : ℕ := N
  have hlt := hN (2 * (m + 1)) (by omega)
  have hsSup_nn : 0 ≤ sSup (Set.range fun x : ℝ ↦
      |P.real {ω | (√Var[X 0; P] * √((2 * (m + 1) : ℕ) : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (2 * (m + 1)), (X j ω - P[X 0]) ≤ x} -
        edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) (2 * (m + 1)) x|) :=
    Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsSup_nn)] at hlt
  have hle_sup : |P.real {ω | (√Var[X 0; P] * √((2 * (m + 1) : ℕ) : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (2 * (m + 1)), (X j ω - P[X 0]) ≤ 0} -
      edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) (2 * (m + 1)) 0| ≤
      sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √((2 * (m + 1) : ℕ) : ℝ))⁻¹ *
            ∑ j ∈ Finset.range (2 * (m + 1)), (X j ω - P[X 0]) ≤ x} -
          edgeworthApprox (cumulant (X 0) 3 P) (√Var[X 0; P]) (2 * (m + 1)) x|) := by
    refine le_csSup ?_ ⟨0, rfl⟩
    refine ⟨1 + |cumulant (X 0) 3 P / (6 * (√Var[X 0; P]) ^ 3 *
        √((2 * (m + 1) : ℕ) : ℝ))|, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hae : AEMeasurable (fun ω ↦ (√Var[X 0; P] * √((2 * (m + 1) : ℕ) : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (2 * (m + 1)), (X j ω - P[X 0])) P :=
      (Finset.aemeasurable_fun_sum _ fun j _ ↦
        (hident j).aemeasurable_fst.sub_const _).const_mul _
    have hle := abs_cdf_sub_edgeworthApprox_le (P.map fun ω ↦ (√Var[X 0; P] *
          √((2 * (m + 1) : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.range (2 * (m + 1)), (X j ω - P[X 0]))
        (cumulant (X 0) 3 P) (√Var[X 0; P]) (2 * (m + 1)) x
    rw [Measure.cdf_map P _ hae] at hle
    exact hle
  have hm := heven_lb m
  dsimp only at hm
  linarith [hm, mul_le_mul_of_nonneg_left hle_sup (Real.sqrt_nonneg ((2 * (m + 1) : ℕ) : ℝ))]

end ProbabilityTheory
