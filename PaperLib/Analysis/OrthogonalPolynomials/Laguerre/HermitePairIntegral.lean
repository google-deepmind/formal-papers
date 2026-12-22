module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian Integral of Shifted Physicists' Hermite Pairs

This module establishes the integrability and exact closed-form evaluation of the Fourier-weighted
Gaussian integral of shifted pairs of physicists' Hermite polynomials
`PaperLib.Polynomial.physicistsHermite`
in terms of the zero-order Laguerre polynomial `Polynomial.genLaguerre ℝ 0 n`.

1. **Integrability and closed-form evaluation**: for all `n : ℕ` and `u, v : ℝ`, the function
   `s ↦ exp (-s^2 - 2 i v s) * H_n(u - s) * H_n(u + s)` is Lebesgue integrable on `ℝ` with
   integral `(-1)^n * 2^n * n! * √π * exp (-v^2) * L_n^{(0)}(2(u^2 + v^2))`.
2. **Low-degree specializations**: explicit evaluations at `n = 0` and `n = 1`.

## Main declarations

* `Polynomial.integrable_cexp_neg_sq_mul_physicistsHermite`: integrability of the Gaussian
  Hermite-pair integrand on `ℝ`.
* `Polynomial.integral_cexp_neg_sq_mul_physicistsHermite`: exact evaluation of the Gaussian
  Hermite-pair integral in terms of `genLaguerre ℝ 0 n`.
* `Polynomial.integral_cexp_neg_sq_mul_physicistsHermite_zero`,
  `Polynomial.integral_cexp_neg_sq_mul_physicistsHermite_one`: explicit specializations at
  `n = 0` and `n = 1`.

## References

* S. M. Nagiyev, A. M. Jafarova, E. I. Jafarov, *The Wigner function of a semiconfined harmonic
  oscillator model with a position-dependent effective mass*, arXiv:2302.12673 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory
open scoped Nat Topology ContDiff

namespace Polynomial

/-! ### 1. Gaussian Integral of Shifted Physicists' Hermite Pairs -/

section GaussianHermitePair

private lemma hasDerivAt_aeval_sub_ofReal (P : ℤ[X]) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (aeval (z - (w : ℂ)) P : ℂ))
      (-(aeval (z - (t : ℂ)) (derivative P) : ℂ)) t := by
  have hlin : HasDerivAt (fun w : ℝ ↦ z - (w : ℂ)) (-1 : ℂ) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_sub z
  have hsum : HasDerivAt (fun w : ℝ ↦ ∑ j ∈ range (P.natDegree + 1),
        (P.coeff j : ℂ) * (z - (w : ℂ)) ^ j)
      (∑ j ∈ range (P.natDegree + 1),
        (P.coeff j : ℂ) * ((j : ℂ) * (z - (t : ℂ)) ^ (j - 1) * (-1))) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hlin.fun_pow j).const_mul (P.coeff j : ℂ)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · rw [aeval_def, eval₂_eq_sum_range]; simp only [eq_intCast]
  · rcases eq_or_ne P.natDegree 0 with h0 | hne
    · have hP : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero h0
      conv_rhs => rw [hP, derivative_C]
      rw [h0, range_one, sum_singleton]; simp
    · rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℤ ℂ) (natDegree_derivative_lt hne)
          (z - (t : ℂ)), sum_range_succ', ← sum_neg_distrib]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [eq_intCast, coeff_derivative]; push_cast; ring

private lemma hasDerivAt_cexp_two_mul_sub_sq (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Complex.exp (2 * z * (w : ℂ) - (w : ℂ) ^ 2))
      (Complex.exp (2 * z * (t : ℂ) - (t : ℂ) ^ 2) * (2 * (z - (t : ℂ)))) t := by
  have hof : HasDerivAt (fun w : ℝ ↦ (w : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
  have h1 : HasDerivAt (fun w : ℝ ↦ 2 * z * (w : ℂ)) (2 * z) t := by
    simpa using hof.const_mul (2 * z)
  have h2 : HasDerivAt (fun w : ℝ ↦ (w : ℂ) ^ 2) (2 * (t : ℂ)) t := by
    simpa using hof.fun_pow 2
  exact ((h1.sub h2).congr_deriv (by ring)).cexp

private lemma hasDerivAt_physicistsHermite_cexp (n : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt
      (fun w : ℝ ↦ (aeval (z - (w : ℂ)) (physicistsHermite n) : ℂ) *
        Complex.exp (2 * z * (w : ℂ) - (w : ℂ) ^ 2))
      ((aeval (z - (t : ℂ)) (physicistsHermite (n + 1)) : ℂ) *
        Complex.exp (2 * z * (t : ℂ) - (t : ℂ) ^ 2)) t := by
  have hmul := (hasDerivAt_aeval_sub_ofReal (physicistsHermite n) z t).mul
    (hasDerivAt_cexp_two_mul_sub_sq z t)
  refine hmul.congr_deriv ?_
  rw [physicistsHermite_succ_eq_two_mul_X_sub_derivative]
  simp only [map_sub, map_mul, map_ofNat, aeval_X]; ring

private lemma norm_cexp_neg_sq_sub_two_I_mul (v s : ℝ) :
    ‖Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ))‖ = Real.exp (-s ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [sq, Complex.mul_re]

private lemma integrable_pow_mul_cexp_neg_sq_add (M : ℕ) (a : ℝ) :
    Integrable (fun s : ℝ ↦ (1 + |s|) ^ M * Real.exp (-s ^ 2 + a * |s|)) := by
  let C : ℝ := Real.exp ((a + (M : ℝ)) ^ 2 / 2)
  have hle : ∀ s : ℝ, (1 + |s|) ^ M * Real.exp (-s ^ 2 + a * |s|) ≤
      C * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
    intro s
    have h1 : (1 + |s|) ^ M ≤ Real.exp ((M : ℝ) * |s|) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |s|]) M
    have h2 : (M : ℝ) * |s| + (-s ^ 2 + a * |s|) ≤
        (a + (M : ℝ)) ^ 2 / 2 + -(1 / 2 : ℝ) * s ^ 2 := by
      have hsq : 0 ≤ (|s| - (a + (M : ℝ))) ^ 2 := sq_nonneg _
      nlinarith [sq_abs s]
    calc (1 + |s|) ^ M * Real.exp (-s ^ 2 + a * |s|)
        ≤ Real.exp ((M : ℝ) * |s|) * Real.exp (-s ^ 2 + a * |s|) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Real.exp ((M : ℝ) * |s| + (-s ^ 2 + a * |s|)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((a + (M : ℝ)) ^ 2 / 2 + -(1 / 2 : ℝ) * s ^ 2) := Real.exp_le_exp.mpr h2
      _ = C * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := Real.exp_add _ _
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle s)

private lemma continuous_aeval_physicistsHermite (k : ℕ) :
    Continuous fun w : ℂ ↦ (aeval w (physicistsHermite k) : ℂ) := by
  have h : (fun w : ℂ ↦ (aeval w (physicistsHermite k) : ℂ)) = fun w : ℂ ↦
      ∑ j ∈ range (k + 1), ((physicistsHermite k).coeff j : ℂ) * w ^ j := by
    ext w; rw [aeval_def, eval₂_eq_sum_range, natDegree_physicistsHermite]; simp only [eq_intCast]
  rw [h]; fun_prop

private lemma norm_aeval_physicistsHermite_sub_le (k : ℕ) {u₀ c t : ℝ} (hu₀ : 0 ≤ u₀)
    {s : ℝ} (hc : |c| ≤ u₀ + |s|) (ht : |t| ≤ 1) :
    ‖(aeval ((c : ℂ) - (t : ℂ)) (physicistsHermite k) : ℂ)‖ ≤
      (∑ j ∈ range (k + 1), ‖((physicistsHermite k).coeff j : ℂ)‖ * (u₀ + 1) ^ j) *
        (1 + |s|) ^ k := by
  have hrew : (aeval ((c : ℂ) - (t : ℂ)) (physicistsHermite k) : ℂ) =
      ∑ j ∈ range (k + 1), ((physicistsHermite k).coeff j : ℂ) * ((c : ℂ) - (t : ℂ)) ^ j := by
    rw [aeval_def, eval₂_eq_sum_range, natDegree_physicistsHermite]; simp only [eq_intCast]
  have hw : ‖(c : ℂ) - (t : ℂ)‖ ≤ (u₀ + 1) * (1 + |s|) := by
    calc ‖(c : ℂ) - (t : ℂ)‖ = |c - t| := by
          rw [show (c : ℂ) - (t : ℂ) = ((c - t : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |c| + |t| := abs_sub _ _
      _ ≤ (u₀ + |s|) + 1 := add_le_add hc ht
      _ ≤ (u₀ + 1) * (1 + |s|) := by nlinarith [abs_nonneg s]
  rw [hrew]; refine (norm_sum_le _ _).trans ?_; rw [sum_mul]; refine sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hpow : ‖((c : ℂ) - (t : ℂ)) ^ j‖ ≤ ((u₀ + 1) * (1 + |s|)) ^ j := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw j
  have h1s : 1 ≤ 1 + |s| := le_add_of_nonneg_right (abs_nonneg s)
  calc _ = ‖((physicistsHermite k).coeff j : ℂ)‖ * ‖((c : ℂ) - (t : ℂ)) ^ j‖ := norm_mul _ _
    _ ≤ ‖((physicistsHermite k).coeff j : ℂ)‖ * ((u₀ + 1) * (1 + |s|)) ^ j := by gcongr
    _ = ‖((physicistsHermite k).coeff j : ℂ)‖ * (u₀ + 1) ^ j * (1 + |s|) ^ j := by
        rw [mul_pow]; ring
    _ ≤ ‖((physicistsHermite k).coeff j : ℂ)‖ * (u₀ + 1) ^ j * (1 + |s|) ^ k := by gcongr

private lemma norm_kernel_mul_hermite_cexp_le {K : ℝ → ℂ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {M : ℕ} {a : ℝ} (hK : ∀ s : ℝ, ‖K s‖ ≤ C₀ * (1 + |s|) ^ M * Real.exp (-s ^ 2 + a * |s|))
    {u₀ : ℝ} (hu₀ : 0 ≤ u₀) {c : ℝ → ℝ} (hc : ∀ s : ℝ, |c s| ≤ u₀ + |s|) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : ℝ), |t| ≤ 1 →
      ‖K s * (aeval ((c s : ℂ) - (t : ℂ)) (physicistsHermite k) : ℂ) *
          Complex.exp (2 * (c s : ℂ) * (t : ℂ) - (t : ℂ) ^ 2)‖ ≤
        C * ((1 + |s|) ^ (M + k) * Real.exp (-s ^ 2 + (a + 2) * |s|)) := by
  let C₁ : ℝ := ∑ j ∈ range (k + 1), ‖((physicistsHermite k).coeff j : ℂ)‖ * (u₀ + 1) ^ j
  refine ⟨C₀ * C₁ * Real.exp (2 * u₀), by positivity, fun s t ht ↦ ?_⟩
  have hP_s := norm_aeval_physicistsHermite_sub_le k hu₀ (hc s) ht
  have hE_s : ‖Complex.exp (2 * (c s : ℂ) * (t : ℂ) - (t : ℂ) ^ 2)‖ ≤
      Real.exp (2 * u₀) * Real.exp (2 * |s|) := by
    have hre : (2 * (c s : ℂ) * (t : ℂ) - (t : ℂ) ^ 2).re = 2 * c s * t - t ^ 2 := by norm_cast
    rw [Complex.norm_exp, hre, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hct : |c s| * |t| ≤ (u₀ + |s|) * 1 := mul_le_mul (hc s) ht (abs_nonneg t) (by positivity)
    have h2ct : 2 * c s * t ≤ 2 * |c s| * |t| := (le_abs_self _).trans (by simp [abs_mul])
    nlinarith [sq_nonneg t]
  have hexp_eq : Real.exp (-s ^ 2 + a * |s|) * Real.exp (2 * |s|) =
      Real.exp (-s ^ 2 + (a + 2) * |s|) := by rw [← Real.exp_add]; congr 1; ring
  calc _ = ‖K s‖ * ‖(aeval ((c s : ℂ) - (t : ℂ)) (physicistsHermite k) : ℂ)‖ *
          ‖Complex.exp (2 * (c s : ℂ) * (t : ℂ) - (t : ℂ) ^ 2)‖ := by rw [norm_mul, norm_mul]
    _ ≤ (C₀ * (1 + |s|) ^ M * Real.exp (-s ^ 2 + a * |s|)) *
          (C₁ * (1 + |s|) ^ k) * (Real.exp (2 * u₀) * Real.exp (2 * |s|)) := by
        have hK_s := hK s; gcongr
    _ = C₀ * C₁ * Real.exp (2 * u₀) *
          ((1 + |s|) ^ (M + k) * (Real.exp (-s ^ 2 + a * |s|) * Real.exp (2 * |s|))) := by
        rw [pow_add]; ring
    _ = _ := by rw [hexp_eq]

private lemma integrable_kernel_mul_hermite_cexp {K : ℝ → ℂ} (hKm : AEStronglyMeasurable K volume)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {M : ℕ} {a : ℝ}
    (hK : ∀ s : ℝ, ‖K s‖ ≤ C₀ * (1 + |s|) ^ M * Real.exp (-s ^ 2 + a * |s|))
    {u₀ : ℝ} (hu₀ : 0 ≤ u₀) {c : ℝ → ℝ} (hc : ∀ s : ℝ, |c s| ≤ u₀ + |s|) (hm : Continuous c)
    (k : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    Integrable fun s : ℝ ↦
      K s * (aeval ((c s : ℂ) - (t : ℂ)) (physicistsHermite k) : ℂ) *
        Complex.exp (2 * (c s : ℂ) * (t : ℂ) - (t : ℂ) ^ 2) := by
  obtain ⟨C, _, hC⟩ := norm_kernel_mul_hermite_cexp_le hC₀ hK hu₀ hc k
  have hpoly : Continuous fun s : ℝ ↦ (aeval ((c s : ℂ) - (t : ℂ)) (physicistsHermite k) : ℂ) :=
    (continuous_aeval_physicistsHermite k).comp
      ((Complex.continuous_ofReal.comp hm).sub continuous_const)
  have hexp : Continuous fun s : ℝ ↦ Complex.exp (2 * (c s : ℂ) * (t : ℂ) - (t : ℂ) ^ 2) := by
    fun_prop
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
      K s * (aeval ((c s : ℂ) - (t : ℂ)) (physicistsHermite k) : ℂ) *
        Complex.exp (2 * (c s : ℂ) * (t : ℂ) - (t : ℂ) ^ 2)) volume :=
    (hKm.mul (hpoly.mul hexp).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun s ↦ (mul_assoc _ _ _).symm)
  exact ((integrable_pow_mul_cexp_neg_sq_add (M + k) (a + 2)).const_mul C).mono'
    hmeas (Filter.Eventually.of_forall fun s ↦ hC s t ht)

private lemma iteratedDeriv_integral_kernel_mul_cexp {K : ℝ → ℂ}
    (hKm : AEStronglyMeasurable K volume) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {M : ℕ} {a : ℝ}
    (hK : ∀ s : ℝ, ‖K s‖ ≤ C₀ * (1 + |s|) ^ M * Real.exp (-s ^ 2 + a * |s|))
    {u₀ : ℝ} (hu₀ : 0 ≤ u₀) {c : ℝ → ℝ} (hc : ∀ s : ℝ, |c s| ≤ u₀ + |s|) (hm : Continuous c)
    (n : ℕ) :
    ∀ t ∈ Metric.ball (0 : ℝ) 1,
      iteratedDeriv n (fun w : ℝ ↦
          ∫ s : ℝ, K s * Complex.exp (2 * (c s : ℂ) * (w : ℂ) - (w : ℂ) ^ 2)) t =
        ∫ s : ℝ, K s * (aeval ((c s : ℂ) - (t : ℂ)) (physicistsHermite n) : ℂ) *
          Complex.exp (2 * (c s : ℂ) * (t : ℂ) - (t : ℂ) ^ 2) := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have hball : ∀ {w : ℝ}, w ∈ Metric.ball (0 : ℝ) 1 → |w| ≤ 1 := fun hw ↦ by
      have := Metric.mem_ball.mp hw; rw [Real.dist_eq, sub_zero] at this; exact this.le
    have hev : iteratedDeriv n (fun w : ℝ ↦
          ∫ s : ℝ, K s * Complex.exp (2 * (c s : ℂ) * (w : ℂ) - (w : ℂ) ^ 2)) =ᶠ[𝓝 t]
        fun w : ℝ ↦ ∫ s : ℝ, K s * (aeval ((c s : ℂ) - (w : ℂ)) (physicistsHermite n) : ℂ) *
          Complex.exp (2 * (c s : ℂ) * (w : ℂ) - (w : ℂ) ^ 2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with w hw; exact ih w hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    obtain ⟨C, _, hC⟩ := norm_kernel_mul_hermite_cexp_le hC₀ hK hu₀ hc (n + 1)
    have hint_t := integrable_kernel_mul_hermite_cexp hKm hC₀ hK hu₀ hc hm n (hball ht)
    have hint_t' := integrable_kernel_mul_hermite_cexp hKm hC₀ hK hu₀ hc hm (n + 1) (hball ht)
    have hF_meas : ∀ᶠ (w : ℝ) in 𝓝 t, AEStronglyMeasurable (fun s : ℝ ↦
        K s * (aeval ((c s : ℂ) - (w : ℂ)) (physicistsHermite n) : ℂ) *
          Complex.exp (2 * (c s : ℂ) * (w : ℂ) - (w : ℂ) ^ 2)) volume := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with w hw
      exact
        (integrable_kernel_mul_hermite_cexp hKm hC₀ hK hu₀ hc hm n (hball hw)).aestronglyMeasurable
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
      (F := fun (w : ℝ) (s : ℝ) ↦ K s * (aeval ((c s : ℂ) - (w : ℂ)) (physicistsHermite n) : ℂ) *
        Complex.exp (2 * (c s : ℂ) * (w : ℂ) - (w : ℂ) ^ 2))
      (F' := fun (w : ℝ) (s : ℝ) ↦ K s *
        (aeval ((c s : ℂ) - (w : ℂ)) (physicistsHermite (n + 1)) : ℂ) *
        Complex.exp (2 * (c s : ℂ) * (w : ℂ) - (w : ℂ) ^ 2))
      (s := Metric.ball (0 : ℝ) 1) (Metric.isOpen_ball.mem_nhds ht)
      hF_meas hint_t hint_t'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s (w : ℝ) hw ↦ hC s w (hball hw))
      ((integrable_pow_mul_cexp_neg_sq_add (M + (n + 1)) (a + 2)).const_mul C)
      (Filter.Eventually.of_forall fun s (w : ℝ) _ ↦ by
        simpa only [mul_assoc] using
          (hasDerivAt_physicistsHermite_cexp n (c s : ℂ) w).const_mul (K s))
    exact hdiff.2.deriv

private lemma cexp_neg_sq_mul_hermite_meas (n : ℕ) (u v : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦
      Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
        (aeval ((u : ℂ) - (s : ℂ)) (physicistsHermite n) : ℂ)) volume := by
  have hpoly : Continuous fun s : ℝ ↦ (aeval ((u : ℂ) - (s : ℂ)) (physicistsHermite n) : ℂ) :=
    (continuous_aeval_physicistsHermite n).comp (continuous_const.sub Complex.continuous_ofReal)
  have hexp : Continuous fun s : ℝ ↦
      Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) := by fun_prop
  exact (hexp.mul hpoly).aestronglyMeasurable

private lemma norm_cexp_neg_sq_mul_hermite_le (n : ℕ) (u v s : ℝ) :
    ‖Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
        (aeval ((u : ℂ) - (s : ℂ)) (physicistsHermite n) : ℂ)‖ ≤
      (∑ j ∈ range (n + 1), ‖((physicistsHermite n).coeff j : ℂ)‖ * (|u| + 1) ^ j) *
        (1 + |s|) ^ n * Real.exp (-s ^ 2 + 0 * |s|) := by
  have hP : ‖(aeval ((u : ℂ) - (s : ℂ)) (physicistsHermite n) : ℂ)‖ ≤
      (∑ j ∈ range (n + 1), ‖((physicistsHermite n).coeff j : ℂ)‖ * (|u| + 1) ^ j) *
        (1 + |s|) ^ n := by
    simpa only [Complex.ofReal_zero, sub_zero, Complex.ofReal_sub] using
      norm_aeval_physicistsHermite_sub_le n (abs_nonneg u) (abs_sub u s) (t := 0) (by norm_num)
  rw [norm_mul, norm_cexp_neg_sq_sub_two_I_mul, zero_mul, add_zero]
  calc Real.exp (-s ^ 2) * ‖(aeval ((u : ℂ) - (s : ℂ)) (physicistsHermite n) : ℂ)‖
      ≤ Real.exp (-s ^ 2) * _ := mul_le_mul_of_nonneg_left hP (Real.exp_nonneg _)
    _ = _ := by ring

private lemma ofReal_aeval_physicistsHermite (n : ℕ) (x : ℝ) :
    ((aeval x (physicistsHermite n) : ℝ) : ℂ) = aeval (x : ℂ) (physicistsHermite n) :=
  (aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) x (physicistsHermite n)).symm

private lemma integrable_cexp_neg_sq_mul_physicistsHermite_core (n : ℕ) (u v : ℝ) :
    Integrable fun s : ℝ ↦
      Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
        (aeval ((u : ℂ) - (s : ℂ)) (physicistsHermite n) : ℂ) *
        (aeval ((u : ℂ) + (s : ℂ)) (physicistsHermite n) : ℂ) := by
  have hint := integrable_kernel_mul_hermite_cexp (cexp_neg_sq_mul_hermite_meas n u v)
    (by positivity) (norm_cexp_neg_sq_mul_hermite_le n u v) (abs_nonneg u)
    (fun s ↦ abs_add_le u s) (continuous_const.add continuous_id) n (t := 0) (by norm_num)
  simpa only [Complex.ofReal_zero, sub_zero, mul_zero, sq, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_add] using hint

/-- For all `n : ℕ` and `u, v : ℝ`, the shifted Gaussian Hermite-pair function
`s ↦ exp (-s^2 - 2 i v s) * H_n(u - s) * H_n(u + s)` is integrable on `ℝ`. -/
theorem integrable_cexp_neg_sq_mul_physicistsHermite (n : ℕ) (u v : ℝ) :
    Integrable fun s : ℝ ↦
      Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
        (aeval (u - s) (physicistsHermite n) : ℂ) *
        (aeval (u + s) (physicistsHermite n) : ℂ) := by
  simpa only [ofReal_aeval_physicistsHermite, Complex.ofReal_sub, Complex.ofReal_add] using
    integrable_cexp_neg_sq_mul_physicistsHermite_core n u v

private lemma iteratedDeriv_cexp_const_mul_ofReal (c : ℂ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun w : ℝ ↦ Complex.exp (c * (w : ℂ))) t =
      c ^ n * Complex.exp (c * (t : ℂ)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hfun : (iteratedDeriv n fun w : ℝ ↦ Complex.exp (c * (w : ℂ))) =
        fun w : ℝ ↦ c ^ n * Complex.exp (c * (w : ℂ)) := by ext w; exact ih w
    have hd : HasDerivAt (fun w : ℝ ↦ c ^ n * Complex.exp (c * (w : ℂ)))
        (c ^ n * (Complex.exp (c * (t : ℂ)) * c)) t := by
      have h1 : HasDerivAt (fun w : ℝ ↦ c * (w : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      exact h1.cexp.const_mul (c ^ n)
    rw [iteratedDeriv_succ, hfun, hd.deriv, pow_succ]; ring

private lemma iteratedDeriv_sub_ofReal_pow (z : ℂ) (n k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun w : ℝ ↦ (z - (w : ℂ)) ^ n) t =
      (-1 : ℂ) ^ k * (n.descFactorial k : ℂ) * (z - (t : ℂ)) ^ (n - k) := by
  induction k generalizing n t with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero =>
      simp only [pow_zero, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_pos k), Nat.cast_zero,
        mul_zero, zero_mul]
      rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim]
    | succ m =>
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun w : ℝ ↦ (z - (w : ℂ)) ^ (m + 1)) =
          fun w : ℝ ↦ -((m + 1 : ℂ) * (z - (w : ℂ)) ^ m) := by
        ext w
        have hlin : HasDerivAt (fun x : ℝ ↦ z - (x : ℂ)) (-1 : ℂ) w := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).const_sub z
        rw [(hlin.fun_pow (m + 1)).deriv]; push_cast; ring
      have hdesc : ((m + 1 - k : ℕ) : ℂ) * ((m + 1).descFactorial k : ℂ) =
          ((m + 1 : ℕ) : ℂ) * (m.descFactorial k : ℂ) := by
        exact_mod_cast (by rw [← Nat.descFactorial_succ, ← Nat.succ_descFactorial_succ] :
          (m + 1 - k) * (m + 1).descFactorial k = (m + 1) * m.descFactorial k)
      rw [hderiv, iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field, ih m t,
        Nat.descFactorial_succ, Nat.succ_sub_succ, pow_succ]
      push_cast
      calc _ = -((-1 : ℂ) ^ k * (((m + 1 : ℕ) : ℂ) * (m.descFactorial k : ℂ)) *
              (z - (t : ℂ)) ^ (m - k)) := by push_cast; ring
        _ = -((-1 : ℂ) ^ k * (((m + 1 - k : ℕ) : ℂ) * ((m + 1).descFactorial k : ℂ)) *
              (z - (t : ℂ)) ^ (m - k)) := by rw [hdesc]
        _ = _ := by ring

private lemma gaussian_generating_integral_formula (u v a b : ℝ) :
    ∫ s : ℝ, Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ) +
        2 * ((u : ℂ) - (s : ℂ)) * (a : ℂ) - (a : ℂ) ^ 2 +
        2 * ((u : ℂ) + (s : ℂ)) * (b : ℂ) - (b : ℂ) ^ 2) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(v : ℂ) ^ 2) *
        Complex.exp (2 * ((u : ℂ) - Complex.I * (v : ℂ)) * (b : ℂ)) *
        Complex.exp (2 * ((u : ℂ) + Complex.I * (v : ℂ) - (b : ℂ)) * (a : ℂ)) := by
  have hfun : (fun s : ℝ ↦ Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ) +
        2 * ((u : ℂ) - (s : ℂ)) * (a : ℂ) - (a : ℂ) ^ 2 +
        2 * ((u : ℂ) + (s : ℂ)) * (b : ℂ) - (b : ℂ) ^ 2)) =
      fun s : ℝ ↦ Complex.exp ((-1 : ℂ) * (s : ℂ) ^ 2 +
        (2 * ((b : ℂ) - (a : ℂ) - Complex.I * (v : ℂ))) * (s : ℂ) +
        (2 * (u : ℂ) * (a : ℂ) - (a : ℂ) ^ 2 + 2 * (u : ℂ) * (b : ℂ) - (b : ℂ) ^ 2)) := by
    ext s; congr 1; ring
  rw [hfun, integral_cexp_quadratic (b := -1) (by norm_num)]
  have hsqrt : ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [neg_neg, div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_nonneg, ← Real.sqrt_eq_rpow]
  rw [hsqrt, mul_assoc _ (Complex.exp _), mul_assoc _ (Complex.exp _),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2; field_simp; ring_nf; simp [Complex.I_sq]; ring

private lemma integral_cexp_hermite_generating_left (n : ℕ) (u v : ℝ)
    {b : ℝ} (hb : b ∈ Metric.ball (0 : ℝ) 1) :
    ∫ s : ℝ, (Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
        (aeval ((u : ℂ) - (s : ℂ)) (physicistsHermite n) : ℂ)) *
        Complex.exp (2 * ((u : ℂ) + (s : ℂ)) * (b : ℂ) - (b : ℂ) ^ 2) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(v : ℂ) ^ 2) *
        Complex.exp (2 * ((u : ℂ) - Complex.I * (v : ℂ)) * (b : ℂ)) *
        (2 * ((u : ℂ) + Complex.I * (v : ℂ) - (b : ℂ))) ^ n := by
  have hb1 : |b| ≤ 1 := by
    have := Metric.mem_ball.mp hb; rw [Real.dist_eq, sub_zero] at this; exact this.le
  let Φ : ℝ → ℂ := fun a ↦
    ∫ s : ℝ, Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ) +
      2 * ((u : ℂ) - (s : ℂ)) * (a : ℂ) - (a : ℂ) ^ 2 +
      2 * ((u : ℂ) + (s : ℂ)) * (b : ℂ) - (b : ℂ) ^ 2)
  let K₁ : ℝ → ℂ := fun s ↦
    Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
      Complex.exp (2 * ((u : ℂ) + (s : ℂ)) * (b : ℂ) - (b : ℂ) ^ 2)
  have hK₁bd : ∀ s : ℝ, ‖K₁ s‖ ≤ Real.exp (2 * |u|) * (1 + |s|) ^ 0 *
      Real.exp (-s ^ 2 + 2 * |s|) := by
    intro s; rw [pow_zero, mul_one]
    have h2 : ‖Complex.exp (2 * ((u : ℂ) + (s : ℂ)) * (b : ℂ) - (b : ℂ) ^ 2)‖ ≤
        Real.exp (2 * |u|) * Real.exp (2 * |s|) := by
      have hre : (2 * ((u : ℂ) + (s : ℂ)) * (b : ℂ) - (b : ℂ) ^ 2).re =
          2 * (u + s) * b - b ^ 2 := by norm_cast
      rw [Complex.norm_exp, hre, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h2us : 2 * (u + s) * b ≤ 2 * (|u| + |s|) * |b| :=
        (le_abs_self _).trans (by simp only [abs_mul, Nat.abs_ofNat]; gcongr; exact abs_add_le u s)
      have husb : (|u| + |s|) * |b| ≤ (|u| + |s|) * 1 :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
      nlinarith [sq_nonneg b]
    rw [show K₁ s = _ from rfl, norm_mul, norm_cexp_neg_sq_sub_two_I_mul]
    calc Real.exp (-s ^ 2) *
          ‖Complex.exp (2 * ((u : ℂ) + (s : ℂ)) * (b : ℂ) - (b : ℂ) ^ 2)‖
        ≤ Real.exp (-s ^ 2) * (Real.exp (2 * |u|) * Real.exp (2 * |s|)) := by gcongr
      _ = Real.exp (2 * |u|) * Real.exp (-s ^ 2 + 2 * |s|) := by rw [Real.exp_add]; ring
  have hid_a := iteratedDeriv_integral_kernel_mul_cexp
    (by fun_prop : Continuous K₁).aestronglyMeasurable (by positivity) hK₁bd (abs_nonneg u)
    (fun s ↦ abs_sub u s) (continuous_const.sub continuous_id) n 0
    (Metric.mem_ball_self zero_lt_one)
  have hlhs : iteratedDeriv n Φ 0 =
      ∫ s : ℝ, (Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
          (aeval ((u : ℂ) - (s : ℂ)) (physicistsHermite n) : ℂ)) *
          Complex.exp (2 * ((u : ℂ) + (s : ℂ)) * (b : ℂ) - (b : ℂ) ^ 2) := by
    have hfunΦ : Φ = fun w : ℝ ↦
        ∫ s : ℝ, K₁ s * Complex.exp (2 * ((u - s : ℝ) : ℂ) * (w : ℂ) - (w : ℂ) ^ 2) := by
      ext w; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [K₁]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfunΦ, hid_a]; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [K₁, Complex.ofReal_zero, sub_zero, mul_zero, sq, Complex.exp_zero, mul_one,
      Complex.ofReal_sub]; ring
  have hrhs : iteratedDeriv n Φ 0 =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(v : ℂ) ^ 2) *
        Complex.exp (2 * ((u : ℂ) - Complex.I * (v : ℂ)) * (b : ℂ)) *
        (2 * ((u : ℂ) + Complex.I * (v : ℂ) - (b : ℂ))) ^ n := by
    have hfun : Φ = fun w : ℝ ↦
        ((Real.sqrt Real.pi : ℂ) * Complex.exp (-(v : ℂ) ^ 2) *
          Complex.exp (2 * ((u : ℂ) - Complex.I * (v : ℂ)) * (b : ℂ))) *
          Complex.exp (2 * ((u : ℂ) + Complex.I * (v : ℂ) - (b : ℂ)) * (w : ℂ)) := by
      ext w; exact gaussian_generating_integral_formula u v w b
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul_ofReal]; simp
  exact hlhs.symm.trans hrhs

private lemma iteratedDeriv_hermite_generating_rhs (n : ℕ) (u v : ℝ) :
    iteratedDeriv n (fun b : ℝ ↦
        ((Real.sqrt Real.pi : ℂ) * Complex.exp (-(v : ℂ) ^ 2)) *
          (Complex.exp (2 * ((u : ℂ) - Complex.I * (v : ℂ)) * (b : ℂ)) *
            ((2 : ℂ) ^ n * ((u : ℂ) + Complex.I * (v : ℂ) - (b : ℂ)) ^ n))) 0 =
      (-1 : ℂ) ^ n * (2 : ℂ) ^ n * (n ! : ℂ) * (Real.sqrt Real.pi : ℂ) *
        Complex.exp (-(v : ℂ) ^ 2) *
        (((genLaguerre ℝ 0 n).eval (2 * (u ^ 2 + v ^ 2)) : ℝ) : ℂ) := by
  rw [iteratedDeriv_const_mul_field]
  have hf1 : ContDiffAt ℝ n
      (fun b : ℝ ↦ Complex.exp (2 * ((u : ℂ) - Complex.I * (v : ℂ)) * (b : ℂ))) 0 :=
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).of_le le_top).contDiffAt
  have hf2 : ContDiffAt ℝ n
      (fun b : ℝ ↦ (2 : ℂ) ^ n * ((u : ℂ) + Complex.I * (v : ℂ) - (b : ℂ)) ^ n) 0 :=
    ((contDiff_const.mul ((contDiff_const.sub Complex.ofRealCLM.contDiff).pow n)).of_le
      le_top).contDiffAt
  rw [iteratedDeriv_fun_mul hf1 hf2]
  have hterm : ∀ k ∈ range (n + 1),
      (n.choose k : ℂ) *
          iteratedDeriv k (fun b : ℝ ↦
            Complex.exp (2 * ((u : ℂ) - Complex.I * (v : ℂ)) * (b : ℂ))) 0 *
          iteratedDeriv (n - k) (fun b : ℝ ↦
            (2 : ℂ) ^ n * ((u : ℂ) + Complex.I * (v : ℂ) - (b : ℂ)) ^ n) 0 =
        (-1 : ℂ) ^ n * (2 : ℂ) ^ n * (n ! : ℂ) *
          (((-1 : ℂ) ^ k * (n.choose (n - k) : ℂ) / (k ! : ℂ)) *
            (2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) ^ k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [iteratedDeriv_cexp_const_mul_ofReal, iteratedDeriv_const_mul_field,
      iteratedDeriv_sub_ofReal_pow, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, sub_zero, Nat.sub_sub_self hkn]
    have hdesc : (n.descFactorial (n - k) : ℂ) * (k ! : ℂ) = (n ! : ℂ) := by
      have h1 : n.descFactorial (n - k) * k ! = n ! := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hkn]
        calc (n - k)! * n.choose k * k ! = n.choose k * k ! * (n - k)! := by ring
          _ = n ! := Nat.choose_mul_factorial_mul_factorial hkn
      exact_mod_cast h1
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have huv : ((u : ℂ) - Complex.I * (v : ℂ)) * ((u : ℂ) + Complex.I * (v : ℂ)) =
        (u : ℂ) ^ 2 + (v : ℂ) ^ 2 := by linear_combination -(v : ℂ) ^ 2 * Complex.I_sq
    have hpow_neg : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
      have h2 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ (2 * k) := by rw [h2, mul_one]
        _ = (-1 : ℂ) ^ (n + k) := by rw [← pow_add, show n - k + 2 * k = n + k by omega]
        _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := pow_add _ _ _
    have hfact : (n.choose k : ℂ) * (n.descFactorial (n - k) : ℂ) =
        (n ! : ℂ) * (n.choose (n - k) : ℂ) / (k ! : ℂ) := by
      rw [Nat.choose_symm hkn]; field_simp; rw [mul_assoc, hdesc]
    have hpows : (2 : ℂ) ^ k * (((u : ℂ) - Complex.I * (v : ℂ)) ^ k *
          ((u : ℂ) + Complex.I * (v : ℂ)) ^ k) = (2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) ^ k := by
      rw [← mul_pow, huv, ← mul_pow]
    calc _ = (-1 : ℂ) ^ n * (2 : ℂ) ^ n *
            ((n.choose k : ℂ) * (n.descFactorial (n - k) : ℂ)) * (-1 : ℂ) ^ k *
            ((2 : ℂ) ^ k * (((u : ℂ) - Complex.I * (v : ℂ)) ^ k *
              ((u : ℂ) + Complex.I * (v : ℂ)) ^ k)) := by
          rw [hpow_neg, mul_pow]; ring
      _ = _ := by rw [hfact, hpows]; ring
  have hsum :
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) *
          iteratedDeriv k (fun b : ℝ ↦
            Complex.exp (2 * ((u : ℂ) - Complex.I * (v : ℂ)) * (b : ℂ))) 0 *
          iteratedDeriv (n - k) (fun b : ℝ ↦
            (2 : ℂ) ^ n * ((u : ℂ) + Complex.I * (v : ℂ) - (b : ℂ)) ^ n) 0 =
        (-1 : ℂ) ^ n * (2 : ℂ) ^ n * (n ! : ℂ) *
          (((genLaguerre ℝ 0 n).eval (2 * (u ^ 2 + v ^ 2)) : ℝ) : ℂ) := by
    rw [sum_congr rfl hterm, ← mul_sum]; congr 1
    rw [genLaguerre_def, eval_finsetSum, Complex.ofReal_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, zero_add, Ring.choose_natCast]; push_cast; ring
  rw [hsum]; ring

/-- **Gaussian integral of shifted physicists' Hermite pairs**: for all `n : ℕ` and `u, v : ℝ`,
`∫ s, exp (-s^2 - 2 i v s) * H_n(u - s) * H_n(u + s) =
(-1)^n * 2^n * n! * √π * exp (-v^2) * L_n^{(0)}(2(u^2 + v^2))`. -/
theorem integral_cexp_neg_sq_mul_physicistsHermite (n : ℕ) (u v : ℝ) :
    ∫ s : ℝ, Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
        (aeval (u - s) (physicistsHermite n) : ℂ) *
        (aeval (u + s) (physicistsHermite n) : ℂ) =
      (-1 : ℂ) ^ n * (2 : ℂ) ^ n * (n ! : ℂ) * (Real.sqrt Real.pi : ℂ) *
        Complex.exp (-(v : ℂ) ^ 2) *
        (((genLaguerre ℝ 0 n).eval (2 * (u ^ 2 + v ^ 2)) : ℝ) : ℂ) := by
  let K₂ : ℝ → ℂ := fun s ↦ Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
    (aeval ((u : ℂ) - (s : ℂ)) (physicistsHermite n) : ℂ)
  have hid_b := iteratedDeriv_integral_kernel_mul_cexp (cexp_neg_sq_mul_hermite_meas n u v)
    (by positivity) (norm_cexp_neg_sq_mul_hermite_le n u v) (abs_nonneg u)
    (fun s ↦ abs_add_le u s) (continuous_const.add continuous_id) n 0
    (Metric.mem_ball_self zero_lt_one)
  have hev_b : (fun b : ℝ ↦ ∫ s : ℝ, K₂ s *
        Complex.exp (2 * ((u + s : ℝ) : ℂ) * (b : ℂ) - (b : ℂ) ^ 2)) =ᶠ[𝓝 (0 : ℝ)]
      fun b : ℝ ↦ ((Real.sqrt Real.pi : ℂ) * Complex.exp (-(v : ℂ) ^ 2)) *
        (Complex.exp (2 * ((u : ℂ) - Complex.I * (v : ℂ)) * (b : ℂ)) *
          ((2 : ℂ) ^ n * ((u : ℂ) + Complex.I * (v : ℂ) - (b : ℂ)) ^ n)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with b hb
    calc _ = ∫ s : ℝ, (Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
            (aeval ((u : ℂ) - (s : ℂ)) (physicistsHermite n) : ℂ)) *
            Complex.exp (2 * ((u : ℂ) + (s : ℂ)) * (b : ℂ) - (b : ℂ) ^ 2) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_); simp [K₂]
      _ = _ := by rw [integral_cexp_hermite_generating_left n u v hb, mul_pow]; ring
  have hlhs_b : iteratedDeriv n (fun b : ℝ ↦ ∫ s : ℝ, K₂ s *
        Complex.exp (2 * ((u + s : ℝ) : ℂ) * (b : ℂ) - (b : ℂ) ^ 2)) 0 =
      ∫ s : ℝ, Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
        (aeval (u - s) (physicistsHermite n) : ℂ) * (aeval (u + s) (physicistsHermite n) : ℂ) := by
    rw [hid_b]; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [ofReal_aeval_physicistsHermite]
  rw [← hlhs_b, hev_b.iteratedDeriv_eq, iteratedDeriv_hermite_generating_rhs]

end GaussianHermitePair

/-! ### 2. Low-Degree Specializations -/

section LowDegree

/-- Specialization of `integral_cexp_neg_sq_mul_physicistsHermite` at `n = 0`:
`∫ s, exp (-s^2 - 2 i v s) * H_0(u - s) * H_0(u + s) = √π * exp (-v^2)`. -/
theorem integral_cexp_neg_sq_mul_physicistsHermite_zero (u v : ℝ) :
    ∫ s : ℝ, Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
        (aeval (u - s) (physicistsHermite 0) : ℂ) *
        (aeval (u + s) (physicistsHermite 0) : ℂ) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(v : ℂ) ^ 2) := by
  simpa using integral_cexp_neg_sq_mul_physicistsHermite 0 u v

/-- Specialization of `integral_cexp_neg_sq_mul_physicistsHermite` at `n = 1`:
`∫ s, exp (-s^2 - 2 i v s) * H_1(u - s) * H_1(u + s) =
-2 * √π * exp (-v^2) * (1 - 2(u^2 + v^2))`. -/
theorem integral_cexp_neg_sq_mul_physicistsHermite_one (u v : ℝ) :
    ∫ s : ℝ, Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
        (aeval (u - s) (physicistsHermite 1) : ℂ) *
        (aeval (u + s) (physicistsHermite 1) : ℂ) =
      -(2 : ℂ) * (Real.sqrt Real.pi : ℂ) * Complex.exp (-(v : ℂ) ^ 2) *
        ((1 - 2 * (u ^ 2 + v ^ 2) : ℝ) : ℂ) := by
  have h := integral_cexp_neg_sq_mul_physicistsHermite 1 u v
  rw [genLaguerre_one] at h; simpa [zero_add] using h

end LowDegree

end Polynomial
