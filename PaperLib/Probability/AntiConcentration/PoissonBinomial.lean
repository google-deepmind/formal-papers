/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Distributions.PoissonBinomial.Transforms

/-!
# Fourier Anti-Concentration for Poisson–Binomial Distributions

Standard Lean axioms Fourier-analytic anti-concentration bounds for
`TauCeti.Probability.poissonBinomialMeasure p` and for counts of independent measurable events:

1. **Variance and standard deviation**: `poissonBinomialVar` (`∑ i, p_i (1 - p_i)`) and
   `poissonBinomialStdDev` (`√(poissonBinomialVar p)`), linked to the variance of the real-cast
   Poisson–binomial law (`TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure`).
2. **Fourier inversion and characteristic-modulus decay**: exact orthogonality on `[0, 1]`,
   Fourier inversion for singleton point masses `(poissonBinomialMeasure p).real {k}`, the
   Bernoulli characteristic-factor identity `‖(1 - p) + p e^{2π i θ}‖² = 1 - 4 p (1 - p) sin²(π θ)`,
   exponential upper bound `exp(-2 σ² sin²(π θ))`, and reduction to `2 ∫₀^{1/2}`.
3. **Non-asymptotic anti-concentration bounds**: universal multiplicative bound
   `σ · P({k}) ≤ √π / (2 √2)` via Jordan's inequality and the Gaussian integral, guarded division
   bound `P({k}) ≤ (√π / (2 √2)) / σ` for `0 < σ`, and corollaries for counts of independent
   events via `ProbabilityTheory.iIndepFun.hasLaw_card_filter_mem`.
4. **Asymptotically sharp bound**: for every `ε > 0`, a uniform threshold `σ₀ > 0` above which
   `σ · P({k}) ≤ 1 / √(2π) + ε` (and `P({k}) ≤ (1 / √(2π) + ε) / σ`), proved via continuity of
   `Real.sinc` near `0` and exponential tail decay away from `0`.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` non-degenerate witness
   `p = ![1/2, 1/3]` and zero-variance sharpness witness `p = fun _ ↦ 0` demonstrating the
   necessity of `0 < σ`.

## Main declarations

* `ProbabilityTheory.poissonBinomialVar`, `ProbabilityTheory.poissonBinomialVar_def`,
  `ProbabilityTheory.poissonBinomialVar_nonneg`, `ProbabilityTheory.poissonBinomialVar_eq_variance`,
  `ProbabilityTheory.poissonBinomialVar_pos_iff`.
* `ProbabilityTheory.poissonBinomialStdDev`, `ProbabilityTheory.poissonBinomialStdDev_def`,
  `ProbabilityTheory.poissonBinomialStdDev_nonneg`, `ProbabilityTheory.sq_poissonBinomialStdDev`,
  `ProbabilityTheory.poissonBinomialStdDev_pos_iff`.
* `ProbabilityTheory.integral_zero_one_cexp_two_pi_sub`,
  `ProbabilityTheory.poissonBinomialMeasure_real_singleton_eq_integral_charFun`,
  `ProbabilityTheory.norm_sq_one_sub_add_mul_cexp_two_pi`,
  `ProbabilityTheory.norm_charFun_map_cast_poissonBinomialMeasure_le`,
  `ProbabilityTheory.poissonBinomialMeasure_real_singleton_le_two_mul_integral_exp_sin_sq`.
* `ProbabilityTheory.poissonBinomialStdDev_mul_measureReal_singleton_le`,
  `ProbabilityTheory.poissonBinomialMeasure_real_singleton_le_div_stdDev`,
  `ProbabilityTheory.iIndepFun.stdDev_mul_measureReal_card_filter_mem_le`,
  `ProbabilityTheory.iIndepFun.measureReal_card_filter_mem_le_div_stdDev`.
* `ProbabilityTheory.exists_stdDev_ge_poissonBinomialStdDev_mul_measureReal_singleton_le`,
  `ProbabilityTheory.exists_stdDev_ge_poissonBinomialMeasure_real_singleton_le`.
* `ProbabilityTheory.poissonBinomial_anticoncentration_fin2_witness`,
  `ProbabilityTheory.poissonBinomial_anticoncentration_zero_sharpness_witness`.

## References

* Gal Yehuda, Amir Yehudayoff, *A LYM Inequality For Product Measures*, arXiv:2509.01160 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Variance and standard deviation of Poisson–binomial laws -/

section VarianceAndStdDev

/-- The variance `∑ i, p_i (1 - p_i)` of a Poisson–binomial distribution with success
probabilities `p`. -/
def poissonBinomialVar {ι : Type*} [Fintype ι] (p : ι → unitInterval) : ℝ :=
  ∑ i, (p i : ℝ) * (1 - p i)

/-- Definitional expansion of `ProbabilityTheory.poissonBinomialVar`. -/
theorem poissonBinomialVar_def {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    poissonBinomialVar p = ∑ i, (p i : ℝ) * (1 - p i) := rfl

/-- The Poisson–binomial variance is always nonnegative. -/
theorem poissonBinomialVar_nonneg {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    0 ≤ poissonBinomialVar p :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (p i).property.1 (sub_nonneg.mpr (p i).property.2)

/-- The Poisson–binomial variance equals the variance of the real-cast Poisson–binomial law. -/
theorem poissonBinomialVar_eq_variance {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    poissonBinomialVar p =
      variance id ((TauCeti.Probability.poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ)) := by
  rw [poissonBinomialVar_def, TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure]

/-- The Poisson–binomial variance is strictly positive if and only if at least one trial has
non-degenerate variance `0 < p_i (1 - p_i)`. -/
theorem poissonBinomialVar_pos_iff {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    0 < poissonBinomialVar p ↔ ∃ i, 0 < (p i : ℝ) * (1 - p i) := by
  rw [poissonBinomialVar_def,
    Finset.sum_pos_iff_of_nonneg (fun i _ ↦
      mul_nonneg (p i).property.1 (sub_nonneg.mpr (p i).property.2))]
  simp

/-- The standard deviation `√(poissonBinomialVar p)` of a Poisson–binomial distribution with
success probabilities `p`. -/
def poissonBinomialStdDev {ι : Type*} [Fintype ι] (p : ι → unitInterval) : ℝ :=
  Real.sqrt (poissonBinomialVar p)

/-- Definitional expansion of `ProbabilityTheory.poissonBinomialStdDev`. -/
theorem poissonBinomialStdDev_def {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    poissonBinomialStdDev p = Real.sqrt (poissonBinomialVar p) := rfl

/-- The Poisson–binomial standard deviation is always nonnegative. -/
theorem poissonBinomialStdDev_nonneg {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    0 ≤ poissonBinomialStdDev p :=
  Real.sqrt_nonneg _

/-- Squaring `poissonBinomialStdDev p` recovers `poissonBinomialVar p`. -/
@[simp, grind =]
theorem sq_poissonBinomialStdDev {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    poissonBinomialStdDev p ^ 2 = poissonBinomialVar p :=
  Real.sq_sqrt (poissonBinomialVar_nonneg p)

/-- The Poisson–binomial standard deviation is strictly positive if and only if at least one
trial satisfies `0 < p_i (1 - p_i)`. -/
theorem poissonBinomialStdDev_pos_iff {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    0 < poissonBinomialStdDev p ↔ ∃ i, 0 < (p i : ℝ) * (1 - p i) := by
  rw [poissonBinomialStdDev_def, Real.sqrt_pos, poissonBinomialVar_pos_iff]

end VarianceAndStdDev

/-! ### 2. Fourier inversion and characteristic-modulus bounds -/

section FourierInversion

/-- Orthogonality of integer Fourier characters `θ ↦ exp (2π i θ (m - k))` on `[0, 1]`. -/
theorem integral_zero_one_cexp_two_pi_sub (m k : ℤ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * θ * (m - k : ℂ) * Complex.I) =
      if m = k then 1 else 0 := by
  rcases eq_or_ne m k with rfl | hmk
  · simp
  · split_ifs with h
    · exact absurd h hmk
    · let c : ℂ := 2 * Real.pi * (m - k : ℂ) * Complex.I
      have hc : c ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) Complex.I_ne_zero
        · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact sub_ne_zero.mpr (Int.cast_injective.ne hmk)
      have hcongr : (fun θ : ℝ ↦ Complex.exp (2 * Real.pi * θ * (m - k : ℂ) * Complex.I)) =
          fun θ : ℝ ↦ Complex.exp (c * θ) := by
        funext θ
        dsimp [c]
        ring_nf
      rw [hcongr, integral_exp_mul_complex hc]
      have hper : Complex.exp (c * (1 : ℝ)) = 1 := by
        dsimp [c]
        rw [mul_one]
        have harg : 2 * (Real.pi : ℂ) * (m - k : ℂ) * Complex.I =
            ↑(m - k) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- Fourier inversion formula for singleton masses of
`TauCeti.Probability.poissonBinomialMeasure`. -/
theorem poissonBinomialMeasure_real_singleton_eq_integral_charFun
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) (k : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {k} =
      (∫ θ in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * θ * (k : ℂ) * Complex.I) *
          charFun ((TauCeti.Probability.poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ))
            (2 * Real.pi * θ)).re := by
  let μ := TauCeti.Probability.poissonBinomialMeasure p
  have hchar (θ : ℝ) :
      charFun (μ.map (Nat.cast : ℕ → ℝ)) (2 * Real.pi * θ) =
        ∑ s : Finset ι,
          ((TauCeti.Probability.poissonBinomialWeight p s : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * θ * (s.card : ℂ) * Complex.I) := by
    rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
    rw [TauCeti.Probability.integral_poissonBinomialMeasure]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.real_smul]
    congr 2
    push_cast
    ring
  have hprod (θ : ℝ) :
      Complex.exp (-2 * Real.pi * θ * (k : ℂ) * Complex.I) *
          charFun (μ.map (Nat.cast : ℕ → ℝ)) (2 * Real.pi * θ) =
        ∑ s : Finset ι,
          ((TauCeti.Probability.poissonBinomialWeight p s : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * θ * ((s.card : ℤ) - (k : ℤ) : ℂ) * Complex.I) := by
    rw [hchar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [intervalIntegral.integral_congr fun θ _ ↦ hprod θ]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm (s : Finset ι) :
        (∫ θ in (0 : ℝ)..1,
            ((TauCeti.Probability.poissonBinomialWeight p s : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * θ * ((s.card : ℤ) - (k : ℤ) : ℂ) * Complex.I)) =
          if s.card = k then ((TauCeti.Probability.poissonBinomialWeight p s : ℝ) : ℂ) else 0 := by
      rw [intervalIntegral.integral_const_mul, integral_zero_one_cexp_two_pi_sub]
      by_cases hsk : s.card = k
      · simp [hsk]
      · have hskz : (s.card : ℤ) ≠ (k : ℤ) := by omega
        simp [hsk, hskz]
    simp_rw [hterm]
    classical
    simp only [Complex.re_sum, apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re]
    rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton,
      Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
  · intro s _
    exact (Continuous.intervalIntegrable (by fun_prop) 0 1)

/-- Exact squared modulus of the Bernoulli characteristic factor `(1 - p) + p exp (2π i θ)`. -/
theorem norm_sq_one_sub_add_mul_cexp_two_pi (p θ : ℝ) :
    ‖(1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)‖ ^ 2 =
      1 - 4 * p * (1 - p) * Real.sin (Real.pi * θ) ^ 2 := by
  have hexp : Complex.exp (2 * Real.pi * θ * Complex.I) =
      (Real.cos (2 * Real.pi * θ) : ℂ) + (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
    rw [show (2 * Real.pi * θ * Complex.I : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_ofReal_mul_I (2 * Real.pi * θ)
  let z : ℂ := (1 - (p : ℂ)) + (p : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)
  have hz_eq : z = (((1 - p) + p * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) +
      ((p * Real.sin (2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    dsimp [z]
    rw [hexp]
    push_cast
    ring
  have hzre : z.re = (1 - p) + p * Real.cos (2 * Real.pi * θ) := by
    rw [hz_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im]
    ring
  have hzim : z.im = p * Real.sin (2 * Real.pi * θ) := by
    rw [hz_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring
  have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
    rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (Real.pi * θ)]
  change ‖z‖ ^ 2 = _
  rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
  calc ((1 - p) + p * Real.cos (2 * Real.pi * θ)) * ((1 - p) + p * Real.cos (2 * Real.pi * θ)) +
        (p * Real.sin (2 * Real.pi * θ)) * (p * Real.sin (2 * Real.pi * θ))
      = (1 - p) ^ 2 + 2 * p * (1 - p) * Real.cos (2 * Real.pi * θ) +
          p ^ 2 * (Real.cos (2 * Real.pi * θ) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2) := by ring
    _ = (1 - p) ^ 2 + 2 * p * (1 - p) * (1 - 2 * Real.sin (Real.pi * θ) ^ 2) + p ^ 2 := by
        rw [Real.cos_sq_add_sin_sq, mul_one, hcos]
    _ = 1 - 4 * p * (1 - p) * Real.sin (Real.pi * θ) ^ 2 := by ring

/-- Exponential upper bound on the characteristic function of a real-cast Poisson–binomial law. -/
theorem norm_charFun_map_cast_poissonBinomialMeasure_le
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) (θ : ℝ) :
    ‖charFun ((TauCeti.Probability.poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ))
        (2 * Real.pi * θ)‖ ≤
      Real.exp (-2 * poissonBinomialVar p * Real.sin (Real.pi * θ) ^ 2) := by
  rw [TauCeti.Probability.charFun_map_cast_poissonBinomialMeasure, norm_prod]
  have hfac (i : ι) :
      ‖1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * ↑(2 * Real.pi * θ))‖ ≤
        Real.exp (-2 * (p i : ℝ) * (1 - p i) * Real.sin (Real.pi * θ) ^ 2) := by
    have hexp_arg : Complex.I * ↑(2 * Real.pi * θ) = 2 * Real.pi * θ * Complex.I := by
      push_cast; ring
    rw [hexp_arg]
    let a : ℝ := 4 * (p i : ℝ) * (1 - p i) * Real.sin (Real.pi * θ) ^ 2
    have hsq : ‖1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)‖ ^ 2 =
        1 - a := by
      simpa [a, sub_eq_add_neg] using norm_sq_one_sub_add_mul_cexp_two_pi (p i : ℝ) θ
    have hle_exp : 1 - a ≤ Real.exp (-a) := by
      linarith [Real.add_one_le_exp (-a)]
    have hpow : ‖1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)‖ ^ 2 ≤
        (Real.exp (-2 * (p i : ℝ) * (1 - p i) * Real.sin (Real.pi * θ) ^ 2)) ^ 2 := by
      rw [hsq, ← exp_natCast_mul]
      refine hle_exp.trans_eq ?_
      congr 1
      dsimp [a]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp hpow
  calc ∏ i, ‖1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * ↑(2 * Real.pi * θ))‖
      ≤ ∏ i, Real.exp (-2 * (p i : ℝ) * (1 - p i) * Real.sin (Real.pi * θ) ^ 2) := by
        gcongr with i
        exact hfac i
    _ = Real.exp (∑ i, -2 * (p i : ℝ) * (1 - p i) * Real.sin (Real.pi * θ) ^ 2) := by
        rw [Real.exp_sum]
    _ = Real.exp (-2 * poissonBinomialVar p * Real.sin (Real.pi * θ) ^ 2) := by
        congr 1
        rw [poissonBinomialVar_def, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Half-period Fourier bound for singleton masses of a Poisson–binomial distribution. -/
theorem poissonBinomialMeasure_real_singleton_le_two_mul_integral_exp_sin_sq
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) (k : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {k} ≤
      2 * ∫ θ in (0 : ℝ)..(1 / 2),
        Real.exp (-2 * poissonBinomialVar p * Real.sin (Real.pi * θ) ^ 2) := by
  let μ := TauCeti.Probability.poissonBinomialMeasure p
  let f : ℝ → ℂ := fun θ ↦
    Complex.exp (-2 * Real.pi * θ * (k : ℂ) * Complex.I) *
      charFun (μ.map (Nat.cast : ℕ → ℝ)) (2 * Real.pi * θ)
  let g : ℝ → ℝ := fun θ ↦ Real.exp (-2 * poissonBinomialVar p * Real.sin (Real.pi * θ) ^ 2)
  have hf_norm (θ : ℝ) : ‖f θ‖ ≤ g θ := by
    dsimp [f, g]
    have hexp : ‖Complex.exp (-2 * Real.pi * θ * (k : ℂ) * Complex.I)‖ = 1 := by
      rw [show (-2 * Real.pi * θ * (k : ℂ) * Complex.I) =
          ((-2 * Real.pi * θ * k : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hexp, one_mul]
    exact norm_charFun_map_cast_poissonBinomialMeasure_le p θ
  have hf_cont : Continuous f := by
    dsimp [f]
    refine Continuous.mul (by fun_prop) ?_
    have hchar_eq :
        (fun θ : ℝ ↦ charFun (μ.map (Nat.cast : ℕ → ℝ)) (2 * Real.pi * θ)) =
          fun θ : ℝ ↦
            ∏ i, (1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * ↑(2 * Real.pi * θ))) := by
      funext θ
      exact TauCeti.Probability.charFun_map_cast_poissonBinomialMeasure p (2 * Real.pi * θ)
    rw [hchar_eq]
    fun_prop
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have h1 : μ.real {k} ≤ ∫ θ in (0 : ℝ)..1, g θ := by
    rw [poissonBinomialMeasure_real_singleton_eq_integral_charFun]
    calc (∫ θ in (0 : ℝ)..1, f θ).re
        ≤ ‖∫ θ in (0 : ℝ)..1, f θ‖ := Complex.re_le_norm _
      _ ≤ ∫ θ in (0 : ℝ)..1, ‖f θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ θ in (0 : ℝ)..1, g θ :=
          intervalIntegral.integral_mono zero_le_one (hf_cont.norm.intervalIntegrable 0 1)
            (hg_cont.intervalIntegrable 0 1) hf_norm
  have hsymm : ∫ θ in (1 / 2 : ℝ)..1, g θ = ∫ θ in (0 : ℝ)..(1 / 2), g θ := by
    have hcongr : ∫ θ in (1 / 2 : ℝ)..1, g θ = ∫ θ in (1 / 2 : ℝ)..1, g (1 - θ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [g]
      rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub]
    rw [hcongr, intervalIntegral.integral_comp_sub_left g 1]
    norm_num
  have hsplit : ∫ θ in (0 : ℝ)..1, g θ = 2 * ∫ θ in (0 : ℝ)..(1 / 2), g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (1 / 2)) (hg_cont.intervalIntegrable (1 / 2) 1), hsymm, two_mul]
  exact h1.trans_eq hsplit

end FourierInversion

/-! ### 3. Non-asymptotic anti-concentration bounds -/

section NonAsymptoticBounds

/-- Helper bound: on `[0, δ]` with `0 ≤ δ`, if `c * θ ≤ sin (π θ)`, the Gaussian-sine integral
over `[0, δ]` is controlled by the half-line Gaussian integral. -/
private lemma two_mul_integral_exp_sin_sq_le_of_mul_le_sin {v c δ : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hδ0 : 0 ≤ δ) (hsin : ∀ θ ∈ Set.Icc (0 : ℝ) δ, c * θ ≤ Real.sin (Real.pi * θ)) :
    2 * ∫ θ in (0 : ℝ)..δ, Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2) ≤
      Real.sqrt (Real.pi / (2 * c ^ 2 * v)) := by
  let b : ℝ := 2 * c ^ 2 * v
  have hb : 0 < b := by positivity
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) δ,
      Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2) ≤ Real.exp (-b * θ ^ 2) := by
    intro θ hθ
    apply Real.exp_le_exp.mpr
    have hsq : c ^ 2 * θ ^ 2 ≤ Real.sin (Real.pi * θ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg hc.le hθ.1) (hsin θ hθ) 2
      simpa [mul_pow] using h1
    dsimp [b]
    nlinarith
  have hcont1 : Continuous fun θ : ℝ ↦ Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2) := by
    fun_prop
  have hcont2 : Continuous fun θ : ℝ ↦ Real.exp (-b * θ ^ 2) := by fun_prop
  have hmono :
      ∫ θ in (0 : ℝ)..δ, Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2) ≤
        ∫ θ in (0 : ℝ)..δ, Real.exp (-b * θ ^ 2) := by
    refine intervalIntegral.integral_mono_on hδ0 (hcont1.intervalIntegrable 0 δ)
      (hcont2.intervalIntegrable 0 δ) hpt
  have hIoi : ∫ θ in (0 : ℝ)..δ, Real.exp (-b * θ ^ 2) ≤
      ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-b * θ ^ 2) := by
    rw [intervalIntegral.integral_of_le hδ0]
    exact setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
      (ae_of_all _ fun θ ↦ Real.exp_nonneg _) (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
  calc 2 * ∫ θ in (0 : ℝ)..δ, Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2)
      ≤ 2 * ∫ θ in (0 : ℝ)..δ, Real.exp (-b * θ ^ 2) := by gcongr
    _ ≤ 2 * ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-b * θ ^ 2) := by gcongr
    _ = 2 * (Real.sqrt (Real.pi / b) / 2) := by rw [integral_gaussian_Ioi]
    _ = Real.sqrt (Real.pi / (2 * c ^ 2 * v)) := by ring

/-- **Non-asymptotic Fourier anti-concentration bound (unguarded multiplicative form)** for
`TauCeti.Probability.poissonBinomialMeasure`: holds unconditionally for all `ι, p, k`, including
the degenerate zero-variance case `σ = 0`. -/
theorem poissonBinomialStdDev_mul_measureReal_singleton_le
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) (k : ℕ) :
    poissonBinomialStdDev p * (TauCeti.Probability.poissonBinomialMeasure p).real {k} ≤
      Real.sqrt Real.pi / (2 * Real.sqrt 2) := by
  rcases eq_or_lt_of_le (poissonBinomialStdDev_nonneg p) with hσ0 | hσ
  · rw [← hσ0, zero_mul]
    positivity
  · have hv : 0 < poissonBinomialVar p := by
      rw [← sq_poissonBinomialStdDev]
      exact pow_pos hσ 2
    have hsin : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2), 2 * θ ≤ Real.sin (Real.pi * θ) := by
      intro θ hθ
      have hJ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hθ.1)
        (by nlinarith [Real.pi_pos, hθ.2])
      have hcoef : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hint := (poissonBinomialMeasure_real_singleton_le_two_mul_integral_exp_sin_sq p k).trans
      (two_mul_integral_exp_sin_sq_le_of_mul_le_sin hv two_pos (by norm_num) hsin)
    have hsqrt : Real.sqrt (Real.pi / (2 * (2 : ℝ) ^ 2 * poissonBinomialVar p)) =
        (Real.sqrt Real.pi / (2 * Real.sqrt 2)) / poissonBinomialStdDev p := by
      have hdiv : Real.pi / (2 * (2 : ℝ) ^ 2 * poissonBinomialVar p) =
          Real.pi / ((2 ^ 2 * 2) * poissonBinomialStdDev p ^ 2) := by
        rw [sq_poissonBinomialStdDev]
        ring
      rw [hdiv, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
        Real.sqrt_sq hσ.le]
      ring
    rw [hsqrt] at hint
    rw [mul_comm]
    exact (le_div_iff₀ hσ).mp hint

/-- **Non-asymptotic Fourier anti-concentration bound (guarded division form)** for
`TauCeti.Probability.poissonBinomialMeasure`: for `0 < poissonBinomialStdDev p`, every singleton
mass is at most `(√π / (2 √2)) / poissonBinomialStdDev p`. -/
theorem poissonBinomialMeasure_real_singleton_le_div_stdDev
    {ι : Type*} [Fintype ι] {p : ι → unitInterval} (hσ : 0 < poissonBinomialStdDev p) (k : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {k} ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2)) / poissonBinomialStdDev p :=
  (le_div_iff₀ hσ).mpr (by
    rw [mul_comm]
    exact poissonBinomialStdDev_mul_measureReal_singleton_le p k)

/-- **Independent event-count anti-concentration (unguarded multiplicative form)**: for mutually
independent random variables `X i` with `X i ∼ μ i` and measurable events `s i`, the count
`#{i | X i ω ∈ s i}` satisfies `σ · P(#{i | X i ∈ s i} = k) ≤ √π / (2 √2)`. -/
theorem iIndepFun.stdDev_mul_measureReal_card_filter_mem_le
    {ι Ω : Type*} {α : ι → Type*} [Fintype ι] [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (α i)] {P : Measure Ω} {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω → α i}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (μ i) P)
    {s : ∀ i, Set (α i)} [∀ i, DecidablePred (· ∈ s i)]
    (hs : ∀ i, MeasurableSet (s i)) (k : ℕ) :
    poissonBinomialStdDev (fun i ↦ ⟨(μ i).real (s i), by simp⟩) *
        P.real {ω | #{i | X i ω ∈ s i} = k} ≤
      Real.sqrt Real.pi / (2 * Real.sqrt 2) := by
  have hlaw := hindep.hasLaw_card_filter_mem hX hs
  rw [hlaw.measureReal_eq (measurableSet_singleton k)]
  exact poissonBinomialStdDev_mul_measureReal_singleton_le _ k

/-- **Independent event-count anti-concentration (guarded division form)**: when the event-count
standard deviation `σ` is strictly positive, `P(#{i | X i ∈ s i} = k) ≤ (√π / (2 √2)) / σ`. -/
theorem iIndepFun.measureReal_card_filter_mem_le_div_stdDev
    {ι Ω : Type*} {α : ι → Type*} [Fintype ι] [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (α i)] {P : Measure Ω} {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω → α i}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (μ i) P)
    {s : ∀ i, Set (α i)} [∀ i, DecidablePred (· ∈ s i)]
    (hs : ∀ i, MeasurableSet (s i))
    (hσ : 0 < poissonBinomialStdDev (fun i ↦ ⟨(μ i).real (s i), by simp⟩)) (k : ℕ) :
    P.real {ω | #{i | X i ω ∈ s i} = k} ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2)) /
        poissonBinomialStdDev (fun i ↦ ⟨(μ i).real (s i), by simp⟩) :=
  (le_div_iff₀ hσ).mpr (by
    rw [mul_comm]
    exact hindep.stdDev_mul_measureReal_card_filter_mem_le hX hs k)

end NonAsymptoticBounds

/-! ### 4. Asymptotically sharp `1 / √(2π) + o(1)` anti-concentration -/

section AsymptoticSharpness

universe u

/-- **Asymptotically sharp Poisson–binomial anti-concentration (multiplicative form)**: for every
`ε > 0`, there exists a uniform threshold `σ₀ > 0` (independent of `ι`, `p`, and `k`) such that
whenever `σ₀ ≤ poissonBinomialStdDev p`, we have `σ · P({k}) ≤ 1 / √(2π) + ε`. -/
theorem exists_stdDev_ge_poissonBinomialStdDev_mul_measureReal_singleton_le :
    ∀ ε > (0 : ℝ), ∃ σ₀ > (0 : ℝ), ∀ {ι : Type u} [Fintype ι] (p : ι → unitInterval) (k : ℕ),
      σ₀ ≤ poissonBinomialStdDev p →
        poissonBinomialStdDev p * (TauCeti.Probability.poissonBinomialMeasure p).real {k} ≤
          1 / Real.sqrt (2 * Real.pi) + ε := by
  intro ε hε
  let c₀ : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let d : ℝ := c₀ + ε / 2
  have hd_pos : 0 < d := by dsimp [d]; positivity
  let η : ℝ := c₀ / d
  have hη_pos : 0 < η := div_pos hc₀_pos hd_pos
  have hη_lt1 : η < 1 := (div_lt_one hd_pos).mpr (by dsimp [d]; linarith)
  have hcont : ContinuousAt (fun θ : ℝ ↦ Real.sinc (Real.pi * θ)) 0 :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ :=
    Metric.continuousAt_iff.mp hcont (1 - η) (sub_pos.mpr hη_lt1)
  let δ : ℝ := min (1 / 4) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ₁_pos)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := hδ_le_quarter.trans (by norm_num)
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
  let a : ℝ := 8 * δ ^ 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let σ₀ : ℝ := max 1 (2 / (a * ε))
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨σ₀, hσ₀_pos, ?_⟩
  intro ι _ p k hσ_ge
  have hσ : 0 < poissonBinomialStdDev p := hσ₀_pos.trans_le hσ_ge
  have hv : 0 < poissonBinomialVar p := by
    rw [← sq_poissonBinomialStdDev]
    exact pow_pos hσ 2
  let g : ℝ → ℝ := fun θ ↦ Real.exp (-2 * poissonBinomialVar p * Real.sin (Real.pi * θ) ^ 2)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hsplit : ∫ θ in (0 : ℝ)..(1 / 2), g θ =
      (∫ θ in (0 : ℝ)..δ, g θ) + ∫ θ in δ..(1 / 2), g θ :=
    (intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable 0 δ)
      (hg_cont.intervalIntegrable δ (1 / 2))).symm
  have hsin_near : ∀ θ ∈ Set.Icc (0 : ℝ) δ, η * Real.pi * θ ≤ Real.sin (Real.pi * θ) := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · simp
    · have hdist : dist θ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
        exact hθ.2.trans_lt hδ_lt_δ₁
      have hsinc_ball := hδ₁_ball hdist
      rw [mul_zero, Real.sinc_zero, Real.dist_eq] at hsinc_ball
      have hη_le : η ≤ Real.sinc (Real.pi * θ) := by linarith [(abs_lt.mp hsinc_ball).1]
      rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hθ_pos.ne'),
        le_div_iff₀ (mul_pos Real.pi_pos hθ_pos)] at hη_le
      linarith
  have hmain_int : 2 * ∫ θ in (0 : ℝ)..δ, g θ ≤ (c₀ + ε / 2) / poissonBinomialStdDev p := by
    have h1 := two_mul_integral_exp_sin_sq_le_of_mul_le_sin hv (mul_pos hη_pos Real.pi_pos)
      hδ_pos.le hsin_near
    have hsqrt : Real.sqrt (Real.pi / (2 * (η * Real.pi) ^ 2 * poissonBinomialVar p)) =
        (c₀ + ε / 2) / poissonBinomialStdDev p := by
      have hc₀η : c₀ / η = c₀ + ε / 2 := by
        dsimp [η, d]
        field_simp [hc₀_pos.ne']
      have hdiv : Real.pi / (2 * (η * Real.pi) ^ 2 * poissonBinomialVar p) =
          1 / ((2 * Real.pi) * η ^ 2 * poissonBinomialStdDev p ^ 2) := by
        rw [sq_poissonBinomialStdDev]
        field_simp [Real.pi_ne_zero]
      rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hη_pos.le, Real.sqrt_sq hσ.le, ← hc₀η]
      dsimp [c₀]
      ring
    exact h1.trans_eq hsqrt
  have htail_pt : ∀ θ ∈ Set.Icc δ (1 / 2), g θ ≤ Real.exp (-a * poissonBinomialVar p) := by
    intro θ hθ
    apply Real.exp_le_exp.mpr
    have hJ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (hδ_pos.le.trans hθ.1))
      (by nlinarith [Real.pi_pos, hθ.2])
    have h2δ_le : 2 * δ ≤ Real.sin (Real.pi * θ) := by
      have hcoef : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp [Real.pi_ne_zero]
      linarith [hθ.1]
    have hsq : 4 * δ ^ 2 ≤ Real.sin (Real.pi * θ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) h2δ_le 2
      linarith
    dsimp [a]
    nlinarith [hv.le]
  have htail_int : 2 * ∫ θ in δ..(1 / 2), g θ ≤ (ε / 2) / poissonBinomialStdDev p := by
    have hmono : ∫ θ in δ..(1 / 2), g θ ≤
        ∫ _ in δ..(1 / 2), Real.exp (-a * poissonBinomialVar p) :=
      intervalIntegral.integral_mono_on hδ_le_half (hg_cont.intervalIntegrable δ (1 / 2))
        intervalIntegrable_const htail_pt
    have hconst : ∫ _ in δ..(1 / 2), Real.exp (-a * poissonBinomialVar p) =
        (1 / 2 - δ) * Real.exp (-a * poissonBinomialVar p) := by
      simp [smul_eq_mul]
    have hlen : (1 / 2 - δ) * Real.exp (-a * poissonBinomialVar p) ≤
        (1 / 2) * Real.exp (-a * poissonBinomialVar p) :=
      mul_le_mul_of_nonneg_right (by linarith [hδ_pos]) (Real.exp_nonneg _)
    have hexp_bound : Real.exp (-a * poissonBinomialVar p) ≤
        (a * poissonBinomialVar p)⁻¹ := by
      rw [show (-a * poissonBinomialVar p) = -(a * poissonBinomialVar p) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (a * poissonBinomialVar p)])
    have hσ_tail : (a * poissonBinomialVar p)⁻¹ ≤ (ε / 2) / poissonBinomialStdDev p := by
      have hge2 : 2 / (a * ε) ≤ poissonBinomialStdDev p := (le_max_right _ _).trans hσ_ge
      have h1 : 1 / (a * poissonBinomialStdDev p) ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h2 := (div_le_iff₀ (by positivity : 0 < a * ε)).mp hge2
        nlinarith
      rw [← sq_poissonBinomialStdDev, inv_eq_one_div]
      calc 1 / (a * poissonBinomialStdDev p ^ 2)
          = (1 / (a * poissonBinomialStdDev p)) / poissonBinomialStdDev p := by ring
        _ ≤ (ε / 2) / poissonBinomialStdDev p := div_le_div_of_nonneg_right h1 hσ.le
    calc 2 * ∫ θ in δ..(1 / 2), g θ
        ≤ 2 * ((1 / 2) * Real.exp (-a * poissonBinomialVar p)) := by linarith [hmono, hconst, hlen]
      _ = Real.exp (-a * poissonBinomialVar p) := by ring
      _ ≤ (a * poissonBinomialVar p)⁻¹ := hexp_bound
      _ ≤ (ε / 2) / poissonBinomialStdDev p := hσ_tail
  have hprob : (TauCeti.Probability.poissonBinomialMeasure p).real {k} ≤
      (c₀ + ε) / poissonBinomialStdDev p := by
    calc (TauCeti.Probability.poissonBinomialMeasure p).real {k}
        ≤ 2 * ∫ θ in (0 : ℝ)..(1 / 2), g θ :=
          poissonBinomialMeasure_real_singleton_le_two_mul_integral_exp_sin_sq p k
      _ = 2 * (∫ θ in (0 : ℝ)..δ, g θ) + 2 * (∫ θ in δ..(1 / 2), g θ) := by
          rw [hsplit, mul_add]
      _ ≤ (c₀ + ε / 2) / poissonBinomialStdDev p + (ε / 2) / poissonBinomialStdDev p :=
          add_le_add hmain_int htail_int
      _ = (c₀ + ε) / poissonBinomialStdDev p := by ring
  dsimp only [c₀] at hprob
  rw [mul_comm]
  exact (le_div_iff₀ hσ).mp hprob

/-- **Asymptotically sharp Poisson–binomial anti-concentration (division form)**: for every
`ε > 0`, there exists a uniform threshold `σ₀ > 0` (independent of `ι`, `p`, and `k`) such that
whenever `σ₀ ≤ poissonBinomialStdDev p`, we have `P({k}) ≤ (1 / √(2π) + ε) / σ`. -/
theorem exists_stdDev_ge_poissonBinomialMeasure_real_singleton_le :
    ∀ ε > (0 : ℝ), ∃ σ₀ > (0 : ℝ), ∀ {ι : Type u} [Fintype ι] (p : ι → unitInterval) (k : ℕ),
      σ₀ ≤ poissonBinomialStdDev p →
        (TauCeti.Probability.poissonBinomialMeasure p).real {k} ≤
          (1 / Real.sqrt (2 * Real.pi) + ε) / poissonBinomialStdDev p := by
  intro ε hε
  obtain ⟨σ₀, hσ₀_pos, hbound⟩ :=
    exists_stdDev_ge_poissonBinomialStdDev_mul_measureReal_singleton_le.{u} ε hε
  refine ⟨σ₀, hσ₀_pos, fun p k hσ_ge ↦ ?_⟩
  have hσ : 0 < poissonBinomialStdDev p := hσ₀_pos.trans_le hσ_ge
  exact (le_div_iff₀ hσ).mpr (by rw [mul_comm]; exact hbound p k hσ_ge)

end AsymptoticSharpness

/-! ### 5. Non-degenerate and zero-variance sharpness witnesses -/

section Witnesses

/-- Concrete non-degenerate `Fin 2` witness `p = ![1/2, 1/3]` verifying
`0 < poissonBinomialStdDev p`, positive point mass at `1`, and the non-asymptotic point-mass
upper bound. -/
theorem poissonBinomial_anticoncentration_fin2_witness :
    ∃ p : Fin 2 → unitInterval,
      (p 0 : ℝ) = 1 / 2 ∧ (p 1 : ℝ) = 1 / 3 ∧
      0 < poissonBinomialStdDev p ∧
      0 < (TauCeti.Probability.poissonBinomialMeasure p).real {1} ∧
      ∀ k : ℕ,
        (TauCeti.Probability.poissonBinomialMeasure p).real {k} ≤
          (Real.sqrt Real.pi / (2 * Real.sqrt 2)) / poissonBinomialStdDev p := by
  let p : Fin 2 → unitInterval :=
    ![⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩]
  have hp0 : (p 0 : ℝ) = 1 / 2 := rfl
  have hp1 : (p 1 : ℝ) = 1 / 3 := rfl
  have hσ : 0 < poissonBinomialStdDev p :=
    (poissonBinomialStdDev_pos_iff p).mpr ⟨0, by rw [hp0]; norm_num⟩
  refine ⟨p, hp0, hp1, hσ, ?_, fun k ↦ poissonBinomialMeasure_real_singleton_le_div_stdDev hσ k⟩
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton]
  have hs : ({0} : Finset (Fin 2)) ∈ Finset.univ.powersetCard 1 := by simp
  have hw : 0 < (TauCeti.Probability.poissonBinomialWeight p {0} : ℝ) := by
    rw [NNReal.coe_pos, pos_iff_ne_zero, TauCeti.Probability.poissonBinomialWeight_ne_zero_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hi]
      intro h0
      have hval : (p 0 : ℝ) = 0 := congrArg Subtype.val h0
      rw [hp0] at hval
      norm_num at hval
    · intro h1
      have hval : (p i : ℝ) = 1 := congrArg Subtype.val h1
      fin_cases i
      · simp at hi
      · dsimp at hval
        rw [hp1] at hval
        norm_num at hval
  exact lt_of_lt_of_le hw (Finset.single_le_sum
    (fun s _ ↦ NNReal.coe_nonneg (TauCeti.Probability.poissonBinomialWeight p s)) hs)

/-- Zero-variance sharpness witness on `Fin 1` (`p = fun _ ↦ 0`) showing
`poissonBinomialStdDev p = 0`, `(poissonBinomialMeasure p).real {0} = 1`, and that no unguarded
bound `P({0}) ≤ C₁ / σ` can hold (highlighting the necessity of `0 < poissonBinomialStdDev p`
under Lean's totalized `/ 0 = 0`). -/
theorem poissonBinomial_anticoncentration_zero_sharpness_witness :
    poissonBinomialStdDev (fun _ : Fin 1 ↦ (0 : unitInterval)) = 0 ∧
    (TauCeti.Probability.poissonBinomialMeasure (fun _ : Fin 1 ↦ (0 : unitInterval))).real {0} = 1 ∧
    ¬ ∃ C₁ > (0 : ℝ),
      (TauCeti.Probability.poissonBinomialMeasure
        (fun _ : Fin 1 ↦ (0 : unitInterval))).real {0} ≤
        C₁ / poissonBinomialStdDev (fun _ : Fin 1 ↦ (0 : unitInterval)) := by
  let p : Fin 1 → unitInterval := fun _ ↦ 0
  have hσ : poissonBinomialStdDev p = 0 := by
    simp [poissonBinomialStdDev_def, poissonBinomialVar_def, p]
  have hmass : (TauCeti.Probability.poissonBinomialMeasure p).real {0} = 1 := by
    rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton]
    have hpow : Finset.univ.powersetCard 0 = ({∅} : Finset (Finset (Fin 1))) := by
      ext s
      simp
    rw [hpow, Finset.sum_singleton]
    simp [TauCeti.Probability.poissonBinomialWeight_def, p]
  refine ⟨hσ, hmass, ?_⟩
  rintro ⟨C₁, _, hle⟩
  rw [hσ, div_zero, hmass] at hle
  norm_num at hle

end Witnesses

end ProbabilityTheory
