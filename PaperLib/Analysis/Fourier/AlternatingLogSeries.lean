module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Alternating Trigonometric Log, Sawtooth, and Shifted Lerch Fourier Series

Pointwise convergence, uniform and logarithmic-singularity partial-sum bounds, and integrable
dominators for the alternating trigonometric log and sawtooth Fourier series, together with
their shifted Lerch/cotangent extensions on `(-π, π)` and shifted intervals:
1. Alternating log and sawtooth series (`Fourier.log_one_add_cexp_I_mul`,
   `Fourier.tendsto_sum_neg_one_pow_mul_cexp_div`, `..._cos_div`, `..._sin_div`).
2. Partial-sum bounds and integrability (`Fourier.abs_sum_neg_one_pow_mul_sin_div_le`,
   `..._cos_div_le{_of_cos_ne}`, `Fourier.intervalIntegrable_abs_log_one_add_cos`,
   `Fourier.integrableOn_abs_log_one_add_cos`).
3. One-sided Lerch limits (`Fourier.posAlternatingLerchLimit`,
   `Fourier.negAlternatingLerchLimit`, `Fourier.lerchRemainderNormSum`) and integrable bounds.
4. Symmetric Lerch exponential, cosine, and sine Fourier series on `(-π, π)` and `[-π, π]`.
5. Shifted-interval and unalternated Lerch/cotangent exponential Fourier series.

All declarations depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Parker Kuklinski, Michael Warnock, David A. Hague, *A Generalized Lerche-Newberger Formula*,
  arXiv:2201.00630 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval

namespace Fourier

/-! ### 1. Alternating Trigonometric Log and Sawtooth Fourier Series -/

private lemma ccos_mul (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z)) / 2 := by
  rw [Complex.cos]; congr 2 <;> ring_nf

private lemma csin_mul (z : ℂ) :
    Complex.sin z =
      (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) / (2 * Complex.I) := by
  rw [Complex.sin, eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    show -z * Complex.I = -Complex.I * z by ring, show z * Complex.I = Complex.I * z by ring]
  linear_combination (Complex.exp (-Complex.I * z) - Complex.exp (Complex.I * z)) * Complex.I_mul_I

private lemma ccos_nat_mul (k : ℕ) (θ : ℝ) :
    Complex.cos ((k : ℂ) * θ) = (Real.cos ((k : ℝ) * θ) : ℂ) := by
  rw [Complex.ofReal_cos]; push_cast; rfl

private lemma csin_nat_mul (k : ℕ) (θ : ℝ) :
    Complex.sin ((k : ℂ) * θ) = (Real.sin ((k : ℝ) * θ) : ℂ) := by
  rw [Complex.ofReal_sin]; push_cast; rfl

private lemma norm_cexp_I_nat_mul (k : ℕ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖ = 1 := by
  rw [show Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma neg_mem_Ioo_pi {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    -θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

private lemma cos_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

private lemma one_add_cos_eq_two_mul_cos_sq (θ : ℝ) :
    1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
  rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul (θ / 2)]; ring_nf

private lemma one_add_cos_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < 1 + Real.cos θ := by
  rw [one_add_cos_eq_two_mul_cos_sq]
  exact mul_pos two_pos (sq_pos_of_pos (cos_half_pos_of_mem_Ioo hθ))

private lemma cos_ne_neg_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Real.cos θ ≠ -1 := by linarith [one_add_cos_pos_of_mem_Ioo hθ]

private lemma one_add_t_mul_cexp_re (t θ : ℝ) :
    (1 + (t : ℂ) * Complex.exp (Complex.I * θ)).re = 1 + t * Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring

private lemma one_add_t_mul_cexp_mem_slitPlane {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + (t : ℂ) * Complex.exp (Complex.I * θ) ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]; left
  change 0 < (1 + (t : ℂ) * Complex.exp (Complex.I * θ)).re
  rw [one_add_t_mul_cexp_re, show 1 + t * Real.cos θ = (1 - t) + t * (1 + Real.cos θ) by ring]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · linarith [sub_nonneg.mpr ht1, mul_pos ht_pos (one_add_cos_pos_of_mem_Ioo hθ)]

private lemma cos_half_le_norm_one_add_t_mul_cexp (θ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) :
    Real.cos (θ / 2) ≤ ‖1 + (t : ℂ) * Complex.exp (Complex.I * θ)‖ := by
  let c : ℝ := Real.cos (θ / 2); let s : ℝ := Real.sin (θ / 2)
  have him : (1 + (t : ℂ) * Complex.exp (Complex.I * θ)).im = t * Real.sin θ := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]; ring
  have hnorm_sq : ‖1 + (t : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
      (1 + t) ^ 2 * c ^ 2 + (1 - t) ^ 2 * s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, one_add_t_mul_cexp_re, him,
      show Real.cos θ = c ^ 2 - s ^ 2 by rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul'],
      show Real.sin θ = 2 * s * c by rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul] ]
    linear_combination (t ^ 2 * (c ^ 2 + s ^ 2) - 1) * Real.cos_sq_add_sin_sq (θ / 2)
  have hsq : c ^ 2 ≤ ‖1 + (t : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 := by
    rw [hnorm_sq]; have h1 : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
    nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg (1 - t)) (sq_nonneg s)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Principal complex logarithm of `1 + exp (I * θ)` on `θ ∈ (-π, π)`. -/
theorem log_one_add_cexp_I_mul {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Complex.log (1 + Complex.exp (Complex.I * θ)) =
      Real.log (2 * Real.cos (θ / 2)) + Complex.I * (θ / 2) := by
  have hc : 0 < 2 * Real.cos (θ / 2) := mul_pos two_pos (cos_half_pos_of_mem_Ioo hθ)
  let z : ℂ := ((Real.log (2 * Real.cos (θ / 2)) : ℝ) : ℂ) + Complex.I * ((θ : ℂ) / 2)
  have hexp : Complex.exp z = 1 + Complex.exp (Complex.I * θ) := by
    rw [show z = ((Real.log (2 * Real.cos (θ / 2)) : ℝ) : ℂ) + Complex.I * ((θ : ℂ) / 2)
        from rfl, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc,
      show ((2 * Real.cos (θ / 2) : ℝ) : ℂ) = Complex.exp (Complex.I * ((θ : ℂ) / 2)) +
          Complex.exp (-Complex.I * ((θ : ℂ) / 2)) by
        push_cast [Complex.ofReal_cos, ccos_mul]; ring,
      add_mul, ← Complex.exp_add, ← Complex.exp_add,
      show Complex.I * ((θ : ℂ) / 2) + Complex.I * ((θ : ℂ) / 2) = Complex.I * (θ : ℂ) by ring,
      show -Complex.I * ((θ : ℂ) / 2) + Complex.I * ((θ : ℂ) / 2) = 0 by ring, Complex.exp_zero]
    ring
  simpa [z] using (hexp ▸ Complex.log_exp (by simp [z]; linarith [hθ.1, Real.pi_pos])
    (by simp [z]; linarith [hθ.2, Real.pi_pos]))

private lemma sum_Icc_one_eq_sum_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with | zero => simp | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Finset.sum_range_succ, ih]

private lemma sum_Icc_neg_one_pow_mul_cexp_div_eq_integral (N : ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.exp (Complex.I * k * θ) =
      -Complex.log (1 + Complex.exp (Complex.I * θ)) +
        ∫ t in (0 : ℝ)..1,
          Complex.exp (Complex.I * θ) * (-(t : ℂ) * Complex.exp (Complex.I * θ)) ^ N /
            (1 + (t : ℂ) * Complex.exp (Complex.I * θ)) := by
  let w : ℂ := Complex.exp (Complex.I * θ)
  have hne : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 1 + (t : ℂ) * w ≠ 0 := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact Complex.slitPlane_ne_zero (one_add_t_mul_cexp_mem_slitPlane hθ ht.1 ht.2)
  have hterm (j : ℕ) : (-1 : ℂ) ^ (j + 1) / ((j + 1 : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((j + 1 : ℕ) : ℂ) * θ) =
      -∫ t in (0 : ℝ)..1, w * (-(t : ℂ) * w) ^ j := by
    rw [show ∫ t in (0 : ℝ)..1, w * (-(t : ℂ) * w) ^ j =
        (w * (-w) ^ j) * ∫ t in (0 : ℝ)..1, ((t ^ j : ℝ) : ℂ) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          rw [show -(t : ℂ) * w = (t : ℂ) * (-w) by ring, mul_pow]; push_cast; ring,
      show ∫ t in (0 : ℝ)..1, ((t ^ j : ℝ) : ℂ) = (1 : ℂ) / ((j + 1 : ℕ) : ℂ) by
        rw [intervalIntegral.integral_ofReal, integral_pow]; simp,
      show (-w) ^ j = (-1 : ℂ) ^ j * w ^ j by rw [← mul_pow]; ring,
      show Complex.exp (Complex.I * ((j + 1 : ℕ) : ℂ) * θ) = w ^ (j + 1) by
        rw [← exp_natCast_mul]; congr 1; push_cast; ring,
      show (-1 : ℂ) ^ (j + 1) = -(-1 : ℂ) ^ j by ring]; ring
  have hsum_int : ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.exp (Complex.I * k * θ) =
      -∫ t in (0 : ℝ)..1, w * ∑ j ∈ Finset.range N, (-(t : ℂ) * w) ^ j := by
    rw [sum_Icc_one_eq_sum_range]
    induction N with | zero => simp | succ n ih =>
      rw [Finset.sum_range_succ, ih, hterm n]; simp_rw [Finset.sum_range_succ, mul_add]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; ring
  have hgeom : ∀ t ∈ Set.uIcc (0 : ℝ) 1, w * ∑ j ∈ Finset.range N, (-(t : ℂ) * w) ^ j =
      w / (1 + (t : ℂ) * w) - w * (-(t : ℂ) * w) ^ N / (1 + (t : ℂ) * w) := fun t ht ↦ by
    have hg := geom_sum_mul_neg (-(t : ℂ) * w) N
    rw [show 1 - (-(t : ℂ) * w) = 1 + (t : ℂ) * w by ring] at hg
    rw [← sub_div, eq_div_iff (hne t ht)]; linear_combination w * hg
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ w / (1 + (t : ℂ) * w)) volume 0 1 :=
    (continuousOn_const.div (Continuous.continuousOn (by fun_prop)) hne).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ w * (-(t : ℂ) * w) ^ N / (1 + (t : ℂ) * w)) volume 0 1 :=
    ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      hne).intervalIntegrable
  have hftc : ∫ t in (0 : ℝ)..1, w / (1 + (t : ℂ) * w) = Complex.log (1 + w) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.log (1 + (s : ℂ) * w)) (w / (1 + (t : ℂ) * w)) t := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      have hin : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * w) w t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).const_add 1
      refine ((Complex.hasDerivAt_log (one_add_t_mul_cexp_mem_slitPlane hθ ht.1 ht.2)).comp
        (𝕜 := ℝ) t hin).congr_deriv ?_; dsimp [w]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]; simp [Complex.log_one]
  rw [hsum_int, intervalIntegral.integral_congr hgeom,
    intervalIntegral.integral_sub hint1 hint2, hftc]; ring

/-- Convergence of the complex alternating logarithmic Fourier series on `(-π, π)`. -/
theorem tendsto_sum_neg_one_pow_mul_cexp_div {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ k / (k : ℂ) * Complex.exp (Complex.I * k * θ))
      atTop (𝓝 (-Complex.log (1 + Complex.exp (Complex.I * θ)))) := by
  simp_rw [fun N ↦ sum_Icc_neg_one_pow_mul_cexp_div_eq_integral N hθ]
  suffices hrem : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..1,
      Complex.exp (Complex.I * θ) * (-(t : ℂ) * Complex.exp (Complex.I * θ)) ^ N /
        (1 + (t : ℂ) * Complex.exp (Complex.I * θ))) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.add hrem
  have hc : 0 < Real.cos (θ / 2) := cos_half_pos_of_mem_Ioo hθ
  have hbound (N : ℕ) : ‖∫ t in (0 : ℝ)..1,
      Complex.exp (Complex.I * θ) * (-(t : ℂ) * Complex.exp (Complex.I * θ)) ^ N /
        (1 + (t : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ (Real.cos (θ / 2))⁻¹ / ((N : ℝ) + 1) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hcexp_norm : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
    have hmono : ∫ t in (0 : ℝ)..1, ‖Complex.exp (Complex.I * θ) *
          (-(t : ℂ) * Complex.exp (Complex.I * θ)) ^ N /
          (1 + (t : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        ∫ t in (0 : ℝ)..1, (Real.cos (θ / 2))⁻¹ * t ^ N := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht ↦ ?_
      · refine ContinuousOn.intervalIntegrable (ContinuousOn.norm ((Continuous.continuousOn
          (by fun_prop)).div (Continuous.continuousOn (by fun_prop)) fun s hs ↦ ?_))
        rw [Set.uIcc_of_le zero_le_one] at hs
        exact Complex.slitPlane_ne_zero (one_add_t_mul_cexp_mem_slitPlane hθ hs.1 hs.2)
      · have hden := cos_half_le_norm_one_add_t_mul_cexp θ ht.1
        rw [norm_div, norm_mul, hcexp_norm, one_mul, norm_pow, norm_mul, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hcexp_norm, mul_one,
          div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hc.trans_le hden) hc).mpr hden)
          (pow_nonneg ht.1 N)
    exact hmono.trans_eq
      (by rw [intervalIntegral.integral_const_mul, integral_pow]; simp [div_eq_mul_inv])
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (by simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))

private lemma sum_neg_one_pow_mul_cexp_div_eq (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.exp (Complex.I * k * θ) =
      ((∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ) : ℝ) : ℂ) + Complex.I *
        ((∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * θ) : ℝ) : ℂ) := by
  push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

/-- Pointwise alternating cosine logarithmic Fourier series on `(-π, π)`. -/
theorem tendsto_sum_neg_one_pow_mul_cos_div {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ))
      atTop (𝓝 (-Real.log (Real.cos (θ / 2)) - Real.log 2)) := by
  have hre_sum (N : ℕ) :
      (∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.exp (Complex.I * k * θ)).re =
        ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ) := by
    rw [sum_neg_one_pow_mul_cexp_div_eq]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hre_lim : (-Complex.log (1 + Complex.exp (Complex.I * θ))).re =
      -Real.log (Real.cos (θ / 2)) - Real.log 2 := by
    rw [log_one_add_cexp_I_mul hθ, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      show (Complex.I * ((θ : ℂ) / 2)).re = 0 by simp, add_zero,
      Real.log_mul two_ne_zero (cos_half_pos_of_mem_Ioo hθ).ne']; ring
  simpa only [Function.comp_def, hre_sum, hre_lim] using
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_sum_neg_one_pow_mul_cexp_div hθ)

/-- Pointwise alternating sawtooth sine Fourier series on `(-π, π)`. -/
theorem tendsto_sum_neg_one_pow_mul_sin_div {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * θ))
      atTop (𝓝 (-θ / 2)) := by
  have him_sum (N : ℕ) :
      (∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.exp (Complex.I * k * θ)).im =
        ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * θ) := by
    rw [sum_neg_one_pow_mul_cexp_div_eq]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have him_lim : (-Complex.log (1 + Complex.exp (Complex.I * θ))).im = -θ / 2 := by
    rw [log_one_add_cexp_I_mul hθ]; simp [neg_div]
  simpa only [Function.comp_def, him_sum, him_lim] using
    Complex.continuous_im.continuousAt.tendsto.comp (tendsto_sum_neg_one_pow_mul_cexp_div hθ)

/-! ### 2. Uniform Sawtooth Bound, Logarithmic-Singularity Bound, and Integrability -/

private lemma sum_Ioc_telesc (f : ℕ → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ k ∈ Finset.Ioc M N, (f k - f (k - 1)) = f N - f M := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [show Finset.Ioc M (n + 1) = insert (n + 1) (Finset.Ioc M n) by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Nat.add_sub_cancel]; ring

private lemma abs_sum_Ioc_inv_by_parts {M N : ℕ} (hMN : M < N) {g : ℕ → ℝ} {B : ℝ}
    (hpart : ∀ k : ℕ, M ≤ k → |∑ j ∈ Finset.Ioc M k, g j| ≤ B) :
    |∑ k ∈ Finset.Ioc M N, (k : ℝ)⁻¹ * g k| ≤ B / ((M : ℝ) + 1) := by
  let g' : ℕ → ℝ := fun k ↦ if k ≤ M then 0 else g k
  have hG (k : ℕ) (hk : M ≤ k) : ∑ i ∈ Finset.range (k + 1), g' i = ∑ j ∈ Finset.Ioc M k, g j := by
    rw [show Finset.range (k + 1) = Finset.Iic M ∪ Finset.Ioc M k by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioc]
        omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_Iic, Finset.mem_Ioc] at h1 h2; omega),
      Finset.sum_eq_zero (fun i hi ↦ by simp [g', Finset.mem_Iic.mp hi]), zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [g', not_le.mpr (Finset.mem_Ioc.mp hi).1]
  have hcong : ∑ k ∈ Finset.Ioc M N, (k : ℝ)⁻¹ * g k = ∑ k ∈ Finset.Ioc M N, (k : ℝ)⁻¹ * g' k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [g', not_le.mpr (Finset.mem_Ioc.mp hk).1]
  have hbp := Finset.sum_Ioc_by_parts (fun k : ℕ ↦ (k : ℝ)⁻¹) g' hMN
  simp only [smul_eq_mul] at hbp
  rw [hcong, hbp, hG M le_rfl, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_zero]
  have h1 : |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), g' i| ≤ (N : ℝ)⁻¹ * B := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), hG N hMN.le]
    exact mul_le_mul_of_nonneg_left (hpart N hMN.le) (inv_nonneg.mpr (Nat.cast_nonneg N))
  have h2 : |∑ i ∈ Finset.Ioc M (N - 1), (((i + 1 : ℕ) : ℝ)⁻¹ - (i : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (i + 1), g' j| ≤ (((M + 1 : ℕ) : ℝ)⁻¹ - (N : ℝ)⁻¹) * B := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        (g := fun i : ℕ ↦ ((i : ℝ)⁻¹ - ((i + 1 : ℕ) : ℝ)⁻¹) * B) fun i hi ↦ ?_)).trans_eq ?_
    · have hiM := (Finset.mem_Ioc.mp hi).1
      have hi_le : ((i + 1 : ℕ) : ℝ)⁻¹ ≤ (i : ℝ)⁻¹ := inv_anti₀
        (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le M) hiM)) (by exact_mod_cast Nat.le_succ i)
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi_le), hG i hiM.le]
      exact mul_le_mul_of_nonneg_left (hpart i hiM.le) (sub_nonneg.mpr hi_le)
    · rw [← Finset.sum_mul, show ∑ i ∈ Finset.Ioc M (N - 1), ((i : ℝ)⁻¹ - ((i + 1 : ℕ) : ℝ)⁻¹) =
          -(∑ i ∈ Finset.Ioc M (N - 1), (((i + 1 : ℕ) : ℝ)⁻¹ - (((i - 1) + 1 : ℕ) : ℝ)⁻¹)) by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le M) (Finset.mem_Ioc.mp hi).1)]; ring,
        sum_Ioc_telesc (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ)⁻¹) (Nat.le_sub_one_of_lt hMN),
        Nat.sub_add_cancel (Nat.one_le_of_lt hMN)]; ring
  exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by push_cast; ring)

private lemma sum_Icc_eq_Iic_union_Ioc {E : Type*} [AddCommMonoid E] (f : ℕ → E) {M N : ℕ}
    (hMN : M < N) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.Icc 1 M, f k + ∑ k ∈ Finset.Ioc M N, f k := by
  rw [show Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N by ext; simp; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ ↦ by simp; omega)]

private lemma abs_sum_sin_div_le_of_mem_Ioc {N : ℕ} {ψ : ℝ} (hψ : ψ ∈ Set.Ioc 0 Real.pi) :
    |∑ k ∈ Finset.Icc 1 N, Real.sin (k * ψ) / k| ≤ 1 + Real.pi := by
  let M : ℕ := Nat.floor (1 / ψ); have hψ_pos : 0 < ψ := hψ.1
  have hM_le : (M : ℝ) ≤ 1 / ψ := Nat.floor_le (by positivity)
  have hlt_M : 1 / ψ < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / ψ)
  have hpref (K : ℕ) (hKM : K ≤ M) : |∑ k ∈ Finset.Icc 1 K, Real.sin (k * ψ) / k| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ : ℕ ↦ ψ) fun k hk ↦ ?_).trans ?_)
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      rw [abs_div, abs_of_pos hk_pos]
      refine (div_le_div_of_nonneg_right Real.abs_sin_le_abs hk_pos.le).trans_eq ?_
      rw [abs_mul, abs_of_pos hk_pos, abs_of_pos hψ_pos, mul_div_cancel_left₀ _ hk_pos.ne']
    · simpa [Finset.sum_const, Nat.card_Icc] using (mul_le_mul_of_nonneg_right
        ((by exact_mod_cast hKM : (K : ℝ) ≤ M).trans hM_le) hψ_pos.le).trans_eq
        (one_div_mul_cancel hψ_pos.ne')
  rcases le_or_gt N M with hNM | hMN
  · exact (hpref N hNM).trans (le_add_of_nonneg_right Real.pi_pos.le)
  · rw [sum_Icc_eq_Iic_union_Ioc _ hMN]
    have hsin_half : ψ / Real.pi ≤ Real.sin (ψ / 2) := by
      have hj := Real.mul_le_sin (by positivity : 0 ≤ ψ / 2)
        (by linarith [hψ.2] : ψ / 2 ≤ Real.pi / 2)
      have h2pi : 2 / Real.pi * (ψ / 2) = ψ / Real.pi := by field_simp [Real.pi_ne_zero]
      linarith
    have hsin_pos : 0 < Real.sin (ψ / 2) := lt_of_lt_of_le (div_pos hψ_pos Real.pi_pos) hsin_half
    have hpart (k : ℕ) (hk : M ≤ k) : |∑ j ∈ Finset.Ioc M k, Real.sin (j * ψ)| ≤ Real.pi / ψ := by
      let v : ℕ → ℝ := fun m ↦ -Real.cos (((m : ℝ) + 1 / 2) * ψ)
      have htel : 2 * Real.sin (ψ / 2) * ∑ j ∈ Finset.Ioc M k, Real.sin (j * ψ) = v k - v M := by
        rw [Finset.mul_sum, ← sum_Ioc_telesc v hk]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := lt_of_le_of_lt (Nat.zero_le M) (Finset.mem_Ioc.mp hj).1
        dsimp only [v]
        rw [show ((j - 1 : ℕ) : ℝ) + 1 / 2 = (j : ℝ) - 1 / 2 by
            rw [Nat.cast_sub hj1, Nat.cast_one]; ring,
          show ((j : ℝ) + 1 / 2) * ψ = (j : ℝ) * ψ + ψ / 2 by ring,
          show ((j : ℝ) - 1 / 2) * ψ = (j : ℝ) * ψ - ψ / 2 by ring,
          Real.cos_add, Real.cos_sub]; ring
      have hv (m : ℕ) : |v m| ≤ 1 := by simpa [v] using Real.abs_cos_le_one _
      have hnum : 2 * Real.sin (ψ / 2) * |∑ j ∈ Finset.Ioc M k, Real.sin (j * ψ)| ≤ 2 := by
        rw [← abs_of_pos (mul_pos two_pos hsin_pos), ← abs_mul, htel]
        exact (abs_sub _ _).trans (by linarith [hv k, hv M])
      exact ((le_div_iff₀ hsin_pos).mpr (by linarith)).trans ((div_le_div_of_nonneg_left zero_le_one
        (div_pos hψ_pos Real.pi_pos) hsin_half).trans_eq (one_div_div ψ Real.pi))
    have htail : |∑ k ∈ Finset.Ioc M N, Real.sin (k * ψ) / k| ≤ Real.pi := by
      simp_rw [div_eq_inv_mul]; refine (abs_sum_Ioc_inv_by_parts hMN hpart).trans ?_
      rw [div_le_iff₀ (by positivity), div_le_iff₀ hψ_pos]
      have hlt' : 1 < ((M : ℝ) + 1) * ψ := (div_lt_iff₀ hψ_pos).mp hlt_M; nlinarith [Real.pi_pos]
    exact (abs_add_le _ _).trans (add_le_add (hpref M le_rfl) htail)

private lemma abs_sum_neg_one_pow_mul_sin_div_le_of_mem_Ioc (N : ℕ) (φ : ℝ)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * φ)| ≤ 1 + Real.pi := by
  wlog hφ0 : 0 ≤ φ generalizing φ
  · have hneg := this (-φ) ⟨by linarith [Real.pi_pos, hφ0], by linarith [hφ.1]⟩ (by linarith)
    rwa [show ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * (-φ)) =
        -(∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * φ)) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, Real.sin_neg]; ring, abs_neg] at hneg
  let ψ : ℝ := Real.pi - φ
  rw [show ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * φ) =
      -(∑ k ∈ Finset.Icc 1 N, Real.sin (k * ψ) / k) by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsin : Real.sin ((k : ℝ) * φ) = -((-1 : ℝ) ^ k * Real.sin ((k : ℝ) * ψ)) := by
      rw [show (k : ℝ) * φ = (k : ℝ) * Real.pi - (k : ℝ) * ψ by simp [ψ]; ring,
        Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
    rw [hsin, show (-1 : ℝ) ^ k / (k : ℝ) * -((-1 : ℝ) ^ k * Real.sin ((k : ℝ) * ψ)) =
      -((-1 : ℝ) ^ k * (-1 : ℝ) ^ k * Real.sin ((k : ℝ) * ψ) / (k : ℝ)) by ring,
      show (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 by rw [← mul_pow]; simp, one_mul], abs_neg]
  by_cases hψ0 : ψ = 0
  · simp [hψ0]; linarith [Real.pi_pos]
  · exact abs_sum_sin_div_le_of_mem_Ioc
      ⟨lt_of_le_of_ne (sub_nonneg.mpr hφ.2) (Ne.symm hψ0), by linarith⟩

private lemma exists_mem_Ioc_two_pi (θ : ℝ) :
    ∃ φ ∈ Set.Ioc (-Real.pi) Real.pi, ∃ m : ℤ, θ = φ + (m : ℝ) * (2 * Real.pi) := by
  refine ⟨toIocMod Real.two_pi_pos (-Real.pi) θ, ?_, toIocDiv Real.two_pi_pos (-Real.pi) θ, ?_⟩
  · simpa [neg_add_eq_sub, show 2 * Real.pi - Real.pi = Real.pi by ring] using
      toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) θ
  · have h := (toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) θ).symm
    simp [zsmul_eq_mul] at h ⊢

/-- Uniform bound for the partial sums of the alternating sawtooth Fourier series. -/
theorem abs_sum_neg_one_pow_mul_sin_div_le (N : ℕ) (θ : ℝ) :
    |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * θ)| ≤ 1 + Real.pi := by
  obtain ⟨φ, hφ, m, hm⟩ := exists_mem_Ioc_two_pi θ
  rw [Finset.sum_congr rfl fun k _ ↦ by
    rw [hm, mul_add, ← mul_assoc,
      show (k : ℝ) * (m : ℝ) * (2 * Real.pi) = (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_int_mul_two_pi] ]
  exact abs_sum_neg_one_pow_mul_sin_div_le_of_mem_Ioc N φ hφ

private lemma sum_Icc_one_div_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k ≤ 1 + Real.log K := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk)]
    have hlog := Real.one_sub_inv_le_log_of_pos
      (div_pos (by positivity : (0 : ℝ) < k + 1) (Nat.cast_pos.mpr hk))
    rw [show 1 - (((k : ℝ) + 1) / k)⁻¹ = 1 / ((k : ℝ) + 1) by
        field_simp [(Nat.cast_pos.mpr hk).ne', (by positivity : (0 : ℝ) < k + 1).ne']; ring,
      Real.log_div (by positivity : ((k : ℝ) + 1) ≠ 0) (Nat.cast_pos.mpr hk).ne'] at hlog
    push_cast; linarith

/-- Logarithmic-singularity bound for the partial sums of the alternating cosine series on
`(-π, π)`. -/
theorem abs_sum_neg_one_pow_mul_cos_div_le (N : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ)| ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + (3 + Real.log 2) := by
  set c : ℝ := Real.cos (θ / 2); have hc_pos : 0 < c := cos_half_pos_of_mem_Ioo hθ
  have hneg_log_c : 0 ≤ -Real.log c :=
    neg_nonneg.mpr (Real.log_nonpos hc_pos.le (Real.cos_le_one (θ / 2)))
  let M : ℕ := Nat.floor (1 / c); have hM_le : (M : ℝ) ≤ 1 / c := Nat.floor_le (by positivity)
  have hlt_M : 1 / c < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / c)
  have hmain :
      |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ)| ≤ 2 - Real.log c := by
    have hpref (K : ℕ) (hKM : K ≤ M) :
        |∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ)| ≤ 1 - Real.log c := by
      rcases Nat.eq_zero_or_pos K with rfl | hKpos
      · simp; linarith
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans
          ((sum_Icc_one_div_le_one_add_log hKpos).trans ?_))
        · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hk_pos]
          exact mul_le_of_le_one_right (div_nonneg zero_le_one hk_pos.le) (Real.abs_cos_le_one _)
        · rw [sub_eq_add_neg, ← Real.log_inv, ← one_div]; gcongr
          exact (by exact_mod_cast hKM : (K : ℝ) ≤ M).trans hM_le
    rcases le_or_gt N M with hNM | hMN
    · exact (hpref N hNM).trans (by linarith)
    · rw [sum_Icc_eq_Iic_union_Ioc _ hMN]
      let u : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * Real.cos (((j : ℝ) + 1 / 2) * θ)
      have hpart (k : ℕ) (hk : M ≤ k) :
          |∑ j ∈ Finset.Ioc M k, (-1 : ℝ) ^ j * Real.cos (j * θ)| ≤ 1 / c := by
        have htel : 2 * c * ∑ j ∈ Finset.Ioc M k, (-1 : ℝ) ^ j * Real.cos (j * θ) = u k - u M := by
          rw [Finset.mul_sum, ← sum_Ioc_telesc u hk]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : 1 ≤ j := lt_of_le_of_lt (Nat.zero_le M) (Finset.mem_Ioc.mp hj).1
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0); dsimp only [u]
          rw [show ((j - 1 : ℕ) : ℝ) + 1 / 2 = (j : ℝ) - 1 / 2 by
              rw [Nat.cast_sub hj1, Nat.cast_one]; ring,
            show (-1 : ℝ) ^ (j - 1) = -(-1 : ℝ) ^ j by simp [hm, pow_succ],
            show ((j : ℝ) + 1 / 2) * θ = (j : ℝ) * θ + θ / 2 by ring,
            show ((j : ℝ) - 1 / 2) * θ = (j : ℝ) * θ - θ / 2 by ring, Real.cos_add, Real.cos_sub]
          simp only [c]; ring
        have hu (m : ℕ) : |u m| ≤ 1 := by simpa [u] using Real.abs_cos_le_one _
        exact (le_div_iff₀ hc_pos).mpr (by
          have hnum : |2 * c * ∑ j ∈ Finset.Ioc M k, (-1 : ℝ) ^ j * Real.cos (j * θ)| ≤ 2 :=
            htel ▸ (abs_sub _ _).trans (by linarith [hu k, hu M])
          rw [abs_mul, abs_of_pos (mul_pos two_pos hc_pos)] at hnum; linarith)
      have htail : |∑ k ∈ Finset.Ioc M N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ)| ≤ 1 := by
        rw [show ∑ k ∈ Finset.Ioc M N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ) =
            ∑ k ∈ Finset.Ioc M N, (k : ℝ)⁻¹ * ((-1 : ℝ) ^ k * Real.cos (k * θ)) from
          Finset.sum_congr rfl fun _ _ ↦ by ring]
        exact (abs_sum_Ioc_inv_by_parts hMN hpart).trans ((div_le_one (by positivity)).mpr hlt_M.le)
      exact (abs_add_le _ _).trans (by linarith [hpref M le_rfl])
  have hlog_eq : Real.log (1 + Real.cos θ) + Real.log 2 = 2 * (Real.log c + Real.log 2) := by
    rw [one_add_cos_eq_two_mul_cos_sq θ, Real.log_mul two_ne_zero (sq_pos_of_pos hc_pos).ne',
      Real.log_pow]; push_cast; ring
  have hlog_abs : -Real.log c ≤ (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + Real.log 2 :=
    by rw [hlog_eq, abs_mul, abs_of_pos two_pos]; linarith [neg_le_abs (Real.log c + Real.log 2)]
  linarith

/-- Periodic extension of `Fourier.abs_sum_neg_one_pow_mul_cos_div_le` to all `θ` with
`Real.cos θ ≠ -1`. -/
theorem abs_sum_neg_one_pow_mul_cos_div_le_of_cos_ne (N : ℕ) {θ : ℝ} (hθ : Real.cos θ ≠ -1) :
    |∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ)| ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + (3 + Real.log 2) := by
  obtain ⟨φ, hφ_ioc, m, hm⟩ := exists_mem_Ioc_two_pi θ
  have hcos_eq : Real.cos θ = Real.cos φ := by rw [hm, Real.cos_add_int_mul_two_pi]
  rw [Finset.sum_congr rfl fun k _ ↦ by
      rw [hm, mul_add, ← mul_assoc,
        show (k : ℝ) * (m : ℝ) * (2 * Real.pi) = (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_int_mul_two_pi], hcos_eq]
  exact abs_sum_neg_one_pow_mul_cos_div_le N ⟨hφ_ioc.1, lt_of_le_of_ne hφ_ioc.2
    (fun hpi ↦ hθ (by rw [hcos_eq, hpi, Real.cos_pi]))⟩

/-- Interval integrability of `θ ↦ |Real.log (1 + Real.cos θ) + Real.log 2|` on `[a, b]`. -/
theorem intervalIntegrable_abs_log_one_add_cos (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ |Real.log (1 + Real.cos θ) + Real.log 2|) volume a b := by
  have hcos_half : IntervalIntegrable (fun θ : ℝ ↦ Real.log (Real.cos (θ / 2))) volume a b := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, one_div] using
      (intervalIntegrable_log_cos (a := a / 2) (b := b / 2)).comp_mul_left (c := (1 / 2 : ℝ))
        (by norm_num)
  refine ((hcos_half.abs.const_mul 2).add (intervalIntegrable_const (c := 2 * Real.log 2))).mono_fun
    ((continuous_abs.measurable.comp
      (((Real.continuous_cos.measurable.const_add 1).log).add_const _)).aestronglyMeasurable) ?_
  filter_upwards with θ; have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbound : |Real.log (1 + Real.cos θ) + Real.log 2| ≤
      2 * |Real.log (Real.cos (θ / 2))| + 2 * Real.log 2 := by
    rw [one_add_cos_eq_two_mul_cos_sq]
    by_cases hcz : Real.cos (θ / 2) = 0
    · simp [hcz, abs_of_nonneg hlog2]; linarith
    · rw [Real.log_mul two_ne_zero (pow_ne_zero 2 hcz), Real.log_pow,
        show Real.log 2 + ((2 : ℕ) : ℝ) * Real.log (Real.cos (θ / 2)) + Real.log 2 =
          2 * Real.log (Real.cos (θ / 2)) + 2 * Real.log 2 by push_cast; ring]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hlog2])
  simpa [Real.norm_eq_abs, abs_abs, abs_of_nonneg (by positivity :
    0 ≤ 2 * |Real.log (Real.cos (θ / 2))| + 2 * Real.log 2)] using hbound

/-- Local `L¹` integrability of `θ ↦ |Real.log (1 + Real.cos θ) + Real.log 2|` on `Set.Icc a b`. -/
theorem integrableOn_abs_log_one_add_cos (a b : ℝ) :
    MeasureTheory.IntegrableOn
      (fun θ : ℝ ↦ |Real.log (1 + Real.cos θ) + Real.log 2|) (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_abs_log_one_add_cos a b)).congr_set_ae Ioc_ae_eq_Icc.symm
  · rw [Set.Icc_eq_empty_of_lt hba]; exact integrableOn_empty

/-! ### 3. One-Sided Lerch/Cotangent Series, Limits, and Integrable Bounds -/

/-- Convergent limit of the positive-frequency alternating Lerch/cotangent exponential series
`∑_{k=1}^∞ (-1)^k / (k + μ) * exp (I * k * θ)` on `(-π, π)`. -/
def posAlternatingLerchLimit (μ : ℂ) (θ : ℝ) : ℂ :=
  -Complex.log (1 + Complex.exp (Complex.I * θ)) +
    ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
      (-μ / (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + μ))) *
      Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * θ)

/-- Definitional formula for `Fourier.posAlternatingLerchLimit`. -/
theorem posAlternatingLerchLimit_def (μ : ℂ) (θ : ℝ) :
    posAlternatingLerchLimit μ θ =
      -Complex.log (1 + Complex.exp (Complex.I * θ)) +
        ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
          (-μ / (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + μ))) *
          Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * θ) := by rfl

/-- Specialization of `Fourier.posAlternatingLerchLimit` at `μ = 0`. -/
@[simp]
theorem posAlternatingLerchLimit_zero (θ : ℝ) :
    posAlternatingLerchLimit 0 θ = -Complex.log (1 + Complex.exp (Complex.I * θ)) := by
  simp [posAlternatingLerchLimit_def]

/-- Convergent limit of the negative-frequency alternating Lerch/cotangent exponential series
`∑_{k=1}^∞ (-1)^(-k) / (-k + μ) * exp (-I * k * θ)` on `(-π, π)`. -/
def negAlternatingLerchLimit (μ : ℂ) (θ : ℝ) : ℂ := -posAlternatingLerchLimit (-μ) (-θ)

/-- Definitional formula for `Fourier.negAlternatingLerchLimit`. -/
theorem negAlternatingLerchLimit_def (μ : ℂ) (θ : ℝ) :
    negAlternatingLerchLimit μ θ = -posAlternatingLerchLimit (-μ) (-θ) := by rfl

/-- Specialization of `Fourier.negAlternatingLerchLimit` at `μ = 0`. -/
@[simp]
theorem negAlternatingLerchLimit_zero (θ : ℝ) :
    negAlternatingLerchLimit 0 θ = Complex.log (1 + Complex.exp (-(Complex.I * θ))) := by
  simp [negAlternatingLerchLimit_def]

/-- Uniform `O(k⁻²)` remainder norm sum `∑_{k=1}^∞ ‖μ‖ / (k * ‖k + μ‖)`. -/
def lerchRemainderNormSum (μ : ℂ) : ℝ :=
  ∑' k : ℕ, ‖μ‖ / (((k + 1 : ℕ) : ℝ) * ‖((k + 1 : ℕ) : ℂ) + μ‖)

/-- Definitional formula for `Fourier.lerchRemainderNormSum`. -/
theorem lerchRemainderNormSum_def (μ : ℂ) :
    lerchRemainderNormSum μ =
      ∑' k : ℕ, ‖μ‖ / (((k + 1 : ℕ) : ℝ) * ‖((k + 1 : ℕ) : ℂ) + μ‖) := by rfl

/-- Vanishing of `Fourier.lerchRemainderNormSum` at `μ = 0`. -/
@[simp]
theorem lerchRemainderNormSum_zero : lerchRemainderNormSum 0 = 0 := by
  simp [lerchRemainderNormSum_def]

/-- Nonnegativity of `Fourier.lerchRemainderNormSum`. -/
theorem lerchRemainderNormSum_nonneg (μ : ℂ) : 0 ≤ lerchRemainderNormSum μ := by
  rw [lerchRemainderNormSum_def]; exact tsum_nonneg fun _ ↦ by positivity

private lemma neg_one_zpow_neg_nat (k : ℕ) : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, zpow_natCast]; exact inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; simp)

private lemma int_add_ne_zero {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (n : ℤ) : (n : ℂ) + μ ≠ 0 :=
  fun h ↦ hμ (-n) (by push_cast; linear_combination h)

private lemma add_nat_succ_ne_zero {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) + μ ≠ 0 := by simpa using int_add_ne_zero hμ ((k + 1 : ℕ) : ℤ)

private lemma neg_mem_ne_int {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) : ∀ k : ℤ, -μ ≠ k :=
  fun k h ↦ hμ (-k) (by push_cast; linear_combination -h)

private lemma div_add_sub_div (a b : ℂ) (ha : a ≠ 0) (hb : a + b ≠ 0) :
    1 / (a + b) - 1 / a = -b / (a * (a + b)) := by field_simp [ha, hb]; ring

private lemma norm_inv_add_sub_inv_eq (μ : ℂ) {n : ℤ} (hn : n ≠ 0) (hnm : (n : ℂ) + μ ≠ 0) :
    ‖(-1 : ℂ) ^ n / ((n : ℂ) + μ) - (-1 : ℂ) ^ n / (n : ℂ)‖ =
      ‖μ‖ / (‖(n : ℂ)‖ * ‖(n : ℂ) + μ‖) := by
  have hn_c : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [show (-1 : ℂ) ^ n / ((n : ℂ) + μ) - (-1 : ℂ) ^ n / (n : ℂ) =
      (-1 : ℂ) ^ n * (-μ / ((n : ℂ) * ((n : ℂ) + μ))) by field_simp [hn_c, hnm]; ring,
    norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_div, norm_neg, norm_mul]

private lemma summable_lerch_remainder_norm (μ : ℂ) :
    Summable (fun k : ℕ ↦ ‖μ‖ / (((k + 1 : ℕ) : ℝ) * ‖((k + 1 : ℕ) : ℂ) + μ‖)) := by
  refine ((summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
    (2 * ‖μ‖))).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]; refine ⟨Nat.ceil (2 * ‖μ‖), fun k hk ↦ ?_⟩
  have hk_cast : 2 * ‖μ‖ ≤ (k : ℝ) := (Nat.le_ceil (2 * ‖μ‖)).trans (by exact_mod_cast hk)
  have hsub := norm_sub_le (((k + 1 : ℕ) : ℂ) + μ) μ
  rw [add_sub_cancel_right, Complex.norm_natCast] at hsub
  have hhalf : ((k + 1 : ℕ) : ℝ) / 2 ≤ ‖((k + 1 : ℕ) : ℂ) + μ‖ := by push_cast at hsub ⊢; linarith
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_left (norm_nonneg μ) (by positivity)
    (mul_le_mul_of_nonneg_left hhalf (by positivity))).trans_eq (by ring)

private lemma summable_lerch_remainder_cexp (μ : ℂ) (θ : ℝ) :
    Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) *
      (-μ / (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + μ))) *
      Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) := by
  refine (summable_lerch_remainder_norm μ).of_norm_bounded fun k ↦ ?_
  rw [norm_mul, norm_mul, show ‖(-1 : ℂ) ^ (k + 1)‖ = 1 by simp, one_mul,
    norm_cexp_I_nat_mul, mul_one, norm_div, norm_neg, norm_mul]; norm_cast

/-- Convergence of the positive-frequency alternating Lerch/cotangent exponential partial sums on
`(-π, π)` to `Fourier.posAlternatingLerchLimit`. -/
theorem tendsto_sum_pos_neg_one_pow_div_add_mul_cexp {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.exp (Complex.I * k * θ))
      atTop (𝓝 (posAlternatingLerchLimit μ θ)) := by
  have hdecomp (N : ℕ) :
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.exp (Complex.I * k * θ) =
        (∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.exp (Complex.I * k * θ)) +
          ∑ k ∈ Finset.range N, (-1 : ℂ) ^ (k + 1) *
            (-μ / (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + μ))) *
            Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * θ) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    linear_combination ((-1 : ℂ) ^ (k + 1) * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) *
      div_add_sub_div ((k + 1 : ℕ) : ℂ) μ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
        (add_nat_succ_ne_zero hμ k)
  simp_rw [hdecomp]; rw [posAlternatingLerchLimit_def]
  exact (tendsto_sum_neg_one_pow_mul_cexp_div hθ).add
    ((summable_lerch_remainder_cexp μ θ).hasSum.tendsto_sum_nat)

private lemma sum_neg_neg_one_pow_div_add_mul_cexp_eq (μ : ℂ) (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
        Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ) =
      -(∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ k / ((k : ℂ) + (-μ)) * Complex.exp (Complex.I * (k : ℂ) * ((-θ : ℝ) : ℂ))) := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_one_zpow_neg_nat, show (-(k : ℤ) : ℂ) + μ = -((k : ℂ) + (-μ)) by push_cast; ring,
    show Complex.I * (-(k : ℤ) : ℂ) * (θ : ℂ) = Complex.I * (k : ℂ) * ((-θ : ℝ) : ℂ) by
      push_cast; ring, div_neg]; ring

/-- Convergence of the negative-frequency alternating Lerch/cotangent exponential partial sums on
`(-π, π)` to `Fourier.negAlternatingLerchLimit`. -/
theorem tendsto_sum_neg_neg_one_pow_div_add_mul_cexp {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
          Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ))
      atTop (𝓝 (negAlternatingLerchLimit μ θ)) := by
  simp_rw [sum_neg_neg_one_pow_div_add_mul_cexp_eq]; rw [negAlternatingLerchLimit_def]
  exact (tendsto_sum_pos_neg_one_pow_div_add_mul_cexp (neg_mem_ne_int hμ) (neg_mem_Ioo_pi hθ)).neg

/-- Negative-interval partial-sum form of `Fourier.tendsto_sum_neg_neg_one_pow_div_add_mul_cexp`
over `Finset.Icc (-(N : ℤ)) (-1)`. -/
theorem tendsto_sum_Icc_neg_neg_one_pow_div_add_mul_cexp {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (-1),
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ))
      atTop (𝓝 (negAlternatingLerchLimit μ θ)) := by
  have hsum (N : ℕ) : ∑ n ∈ Finset.Icc (-(N : ℤ)) (-1),
      (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ) =
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
        Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ) := by
    symm; refine Finset.sum_bij (fun k _ ↦ -(k : ℤ))
      (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; exact ⟨n.natAbs,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ by push_cast; rfl)
  simp_rw [hsum]; exact tendsto_sum_neg_neg_one_pow_div_add_mul_cexp hμ hθ

private lemma norm_sum_lerch_remainder_le {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) (f : ℕ → ℂ)
    (hf : ∀ k : ℕ, ‖f k‖ ≤ 1) :
    ‖∑ k ∈ Finset.Icc 1 N, ((-1 : ℂ) ^ k / ((k : ℂ) + μ) - (-1 : ℂ) ^ k / (k : ℂ)) * f k‖ ≤
      lerchRemainderNormSum μ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun k : ℕ ↦ ‖μ‖ / ((k : ℝ) * ‖(k : ℂ) + μ‖)) fun k hk ↦ ?_).trans ?_)
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hnorm := norm_inv_add_sub_inv_eq μ (n := (k : ℤ)) (by omega)
      (by simpa using int_add_ne_zero hμ (k : ℤ))
    simp only [zpow_natCast, Int.cast_natCast, Complex.norm_natCast] at hnorm
    rw [norm_mul, hnorm]; exact mul_le_of_le_one_right (by positivity) (hf k)
  · rw [sum_Icc_one_eq_sum_range (fun k : ℕ ↦ ‖μ‖ / ((k : ℝ) * ‖(k : ℂ) + μ‖)) N,
      lerchRemainderNormSum_def]
    exact (summable_lerch_remainder_norm μ).sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)

private lemma norm_sum_pos_lerch_le_of_bound {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ)
    (f : ℕ → ℂ) (hf : ∀ k : ℕ, ‖f k‖ ≤ 1) {B : ℝ}
    (hB : ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * f k‖ ≤ B) :
    ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * f k‖ ≤ B + lerchRemainderNormSum μ := by
  rw [show ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * f k =
      (∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * f k) +
        ∑ k ∈ Finset.Icc 1 N, ((-1 : ℂ) ^ k / ((k : ℂ) + μ) - (-1 : ℂ) ^ k / (k : ℂ)) * f k by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact (norm_add_le _ _).trans (add_le_add hB (norm_sum_lerch_remainder_le hμ N f hf))

/-- Uniform-in-`N` logarithmic-singularity bound for positive-frequency alternating Lerch
exponential partial sums whenever `Real.cos θ ≠ -1`. -/
theorem norm_sum_pos_neg_one_pow_div_add_mul_cexp_le_of_cos_ne
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) {θ : ℝ} (hθ : Real.cos θ ≠ -1) :
    ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.exp (Complex.I * k * θ)‖ ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| +
        (4 + Real.pi + Real.log 2 + lerchRemainderNormSum μ) := by
  have hB : ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.exp (Complex.I * k * θ)‖ ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + (4 + Real.pi + Real.log 2) := by
    rw [sum_neg_one_pow_mul_cexp_div_eq]
    have h1 := norm_add_le ((∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ) : ℝ) :
        ℂ) (Complex.I * ((∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * θ) : ℝ) : ℂ))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [abs_sum_neg_one_pow_mul_cos_div_le_of_cos_ne N hθ,
      abs_sum_neg_one_pow_mul_sin_div_le N θ]
  refine (norm_sum_pos_lerch_le_of_bound hμ N (fun k ↦ Complex.exp (Complex.I * k * θ))
    (fun k ↦ (norm_cexp_I_nat_mul k θ).le) hB).trans_eq (by ring)

/-- Logarithmic-singularity bound for positive-frequency alternating Lerch exponential partial
sums on `(-π, π)`. -/
theorem norm_sum_pos_neg_one_pow_div_add_mul_cexp_le
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.exp (Complex.I * k * θ)‖ ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| +
        (4 + Real.pi + Real.log 2 + lerchRemainderNormSum μ) :=
  norm_sum_pos_neg_one_pow_div_add_mul_cexp_le_of_cos_ne hμ N (cos_ne_neg_one_of_mem_Ioo hθ)

/-- Uniform-in-`N` logarithmic-singularity bound for negative-frequency alternating Lerch
exponential partial sums whenever `Real.cos θ ≠ -1`. -/
theorem norm_sum_neg_neg_one_pow_div_add_mul_cexp_le_of_cos_ne
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) {θ : ℝ} (hθ : Real.cos θ ≠ -1) :
    ‖∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
          Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ)‖ ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| +
        (4 + Real.pi + Real.log 2 + lerchRemainderNormSum (-μ)) := by
  have hle := norm_sum_pos_neg_one_pow_div_add_mul_cexp_le_of_cos_ne (neg_mem_ne_int hμ) N
    (θ := -θ) (by simpa [Real.cos_neg] using hθ)
  rw [Real.cos_neg] at hle; rwa [sum_neg_neg_one_pow_div_add_mul_cexp_eq, norm_neg]

/-- Logarithmic-singularity bound for negative-frequency alternating Lerch exponential partial
sums on `(-π, π)`. -/
theorem norm_sum_neg_neg_one_pow_div_add_mul_cexp_le
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ‖∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
          Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ)‖ ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| +
        (4 + Real.pi + Real.log 2 + lerchRemainderNormSum (-μ)) :=
  norm_sum_neg_neg_one_pow_div_add_mul_cexp_le_of_cos_ne hμ N (cos_ne_neg_one_of_mem_Ioo hθ)

/-- Uniform-in-`N` logarithmic-singularity bound for positive-frequency alternating Lerch cosine
partial sums whenever `Real.cos θ ≠ -1`. -/
theorem norm_sum_pos_neg_one_pow_div_add_mul_cos_le_of_cos_ne
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) {θ : ℝ} (hθ : Real.cos θ ≠ -1) :
    ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.cos (k * θ)‖ ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| +
        (3 + Real.log 2 + lerchRemainderNormSum μ) := by
  have hB : ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.cos (k * θ)‖ ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + (3 + Real.log 2) := by
    rw [show ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.cos (k * θ) =
        ((∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.cos (k * θ) : ℝ) : ℂ) by
        push_cast; exact Finset.sum_congr rfl fun k _ ↦ by rw [ccos_nat_mul],
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_sum_neg_one_pow_mul_cos_div_le_of_cos_ne N hθ
  refine (norm_sum_pos_lerch_le_of_bound hμ N (fun k ↦ Complex.cos (k * θ)) (fun k ↦ by
    rw [ccos_nat_mul, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    hB).trans_eq (by ring)

/-- Logarithmic-singularity bound for positive-frequency alternating Lerch cosine partial sums on
`(-π, π)`. -/
theorem norm_sum_pos_neg_one_pow_div_add_mul_cos_le
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.cos (k * θ)‖ ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| +
        (3 + Real.log 2 + lerchRemainderNormSum μ) :=
  norm_sum_pos_neg_one_pow_div_add_mul_cos_le_of_cos_ne hμ N (cos_ne_neg_one_of_mem_Ioo hθ)

private lemma sum_neg_neg_one_pow_div_add_mul_cos_eq (μ : ℂ) (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) * Complex.cos ((-(k : ℤ) : ℂ) * θ) =
      -(∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + (-μ)) * Complex.cos (k * θ)) := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_one_zpow_neg_nat, show (-(k : ℤ) : ℂ) + μ = -((k : ℂ) + (-μ)) by push_cast; ring,
    show (-(k : ℤ) : ℂ) * (θ : ℂ) = -((k : ℂ) * (θ : ℂ)) by push_cast; ring,
    Complex.cos_neg, div_neg]; ring

/-- Uniform-in-`N` logarithmic-singularity bound for negative-frequency alternating Lerch cosine
partial sums whenever `Real.cos θ ≠ -1`. -/
theorem norm_sum_neg_neg_one_pow_div_add_mul_cos_le_of_cos_ne
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) {θ : ℝ} (hθ : Real.cos θ ≠ -1) :
    ‖∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) * Complex.cos ((-(k : ℤ) : ℂ) * θ)‖ ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| +
        (3 + Real.log 2 + lerchRemainderNormSum (-μ)) := by
  rw [sum_neg_neg_one_pow_div_add_mul_cos_eq, norm_neg]
  exact norm_sum_pos_neg_one_pow_div_add_mul_cos_le_of_cos_ne (neg_mem_ne_int hμ) N hθ

/-- Logarithmic-singularity bound for negative-frequency alternating Lerch cosine partial sums on
`(-π, π)`. -/
theorem norm_sum_neg_neg_one_pow_div_add_mul_cos_le
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ‖∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) * Complex.cos ((-(k : ℤ) : ℂ) * θ)‖ ≤
      (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| +
        (3 + Real.log 2 + lerchRemainderNormSum (-μ)) :=
  norm_sum_neg_neg_one_pow_div_add_mul_cos_le_of_cos_ne hμ N (cos_ne_neg_one_of_mem_Ioo hθ)

/-- Uniform bound for positive-frequency alternating Lerch sine partial sums across all `θ : ℝ`. -/
theorem norm_sum_pos_neg_one_pow_div_add_mul_sin_le
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) (θ : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.sin (k * θ)‖ ≤
      1 + Real.pi + lerchRemainderNormSum μ := by
  have hB : ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.sin (k * θ)‖ ≤ 1 + Real.pi := by
    rw [show ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / (k : ℂ) * Complex.sin (k * θ) =
        ((∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * θ) : ℝ) : ℂ) by
        push_cast; exact Finset.sum_congr rfl fun k _ ↦ by rw [csin_nat_mul],
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_sum_neg_one_pow_mul_sin_div_le N θ
  exact norm_sum_pos_lerch_le_of_bound hμ N (fun k ↦ Complex.sin (k * θ)) (fun k ↦ by
    rw [csin_nat_mul, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _) hB

private lemma sum_neg_neg_one_pow_div_add_mul_sin_eq (μ : ℂ) (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) * Complex.sin ((-(k : ℤ) : ℂ) * θ) =
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + (-μ)) * Complex.sin (k * θ) :=
  Finset.sum_congr rfl fun k _ ↦ by
    rw [neg_one_zpow_neg_nat, show (-(k : ℤ) : ℂ) + μ = -((k : ℂ) + (-μ)) by push_cast; ring,
      show (-(k : ℤ) : ℂ) * (θ : ℂ) = -((k : ℂ) * (θ : ℂ)) by push_cast; ring,
      Complex.sin_neg, div_neg]; ring

/-- Uniform bound for negative-frequency alternating Lerch sine partial sums across all `θ : ℝ`. -/
theorem norm_sum_neg_neg_one_pow_div_add_mul_sin_le
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) (θ : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) * Complex.sin ((-(k : ℤ) : ℂ) * θ)‖ ≤
      1 + Real.pi + lerchRemainderNormSum (-μ) := by
  rw [sum_neg_neg_one_pow_div_add_mul_sin_eq]
  exact norm_sum_pos_neg_one_pow_div_add_mul_sin_le (neg_mem_ne_int hμ) N θ

private lemma ae_cos_ne_neg_one : ∀ᵐ (θ : ℝ), Real.cos θ ≠ -1 := by
  have hset : {θ : ℝ | ¬ Real.cos θ ≠ -1} =
      Set.range (fun k : ℤ ↦ Real.pi + (k : ℝ) * (2 * Real.pi)) := by
    ext θ; rw [Set.mem_ofPred_eq, not_not, Real.cos_eq_neg_one_iff]; simp [eq_comm]
  rw [ae_iff, hset]; exact (Set.countable_range _).measure_zero volume

private lemma exists_integrableOn_log_bound {C : ℝ} (a b : ℝ) {F : ℕ → ℝ → ℂ}
    (hF : ∀ N θ, Real.cos θ ≠ -1 →
      ‖F N θ‖ ≤ (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + C) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume a b ∧ MeasureTheory.IntegrableOn g (Set.Icc a b) ∧
      (∀ N θ, Real.cos θ ≠ -1 → ‖F N θ‖ ≤ g θ) ∧
      (∀ N, ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Icc a b)), ‖F N θ‖ ≤ g θ) := by
  refine ⟨fun θ ↦ (1 / 2) * |Real.log (1 + Real.cos θ) + Real.log 2| + C,
    ((intervalIntegrable_abs_log_one_add_cos a b).const_mul (1 / 2)).add intervalIntegrable_const,
    ((integrableOn_abs_log_one_add_cos a b).const_mul (1 / 2)).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne)),
    hF, fun N ↦ (ae_restrict_of_ae ae_cos_ne_neg_one).mono (hF N)⟩

/-- Fixed `L¹`-integrable dominator on `[a, b]` for positive-frequency alternating Lerch
exponential partial sums. -/
theorem exists_integrableOn_bound_sum_pos_neg_one_pow_div_add_mul_cexp
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (a b : ℝ) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume a b ∧ MeasureTheory.IntegrableOn g (Set.Icc a b) ∧
      (∀ N : ℕ, ∀ θ : ℝ, Real.cos θ ≠ -1 → ‖∑ k ∈ Finset.Icc 1 N,
          (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.exp (Complex.I * k * θ)‖ ≤ g θ) ∧
      (∀ N : ℕ, ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Icc a b)),
        ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) *
          Complex.exp (Complex.I * k * θ)‖ ≤ g θ) :=
  exists_integrableOn_log_bound a b fun N _ ↦
    norm_sum_pos_neg_one_pow_div_add_mul_cexp_le_of_cos_ne hμ N

/-- Fixed `L¹`-integrable dominator on `[a, b]` for negative-frequency alternating Lerch
exponential partial sums. -/
theorem exists_integrableOn_bound_sum_neg_neg_one_pow_div_add_mul_cexp
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (a b : ℝ) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume a b ∧ MeasureTheory.IntegrableOn g (Set.Icc a b) ∧
      (∀ N : ℕ, ∀ θ : ℝ, Real.cos θ ≠ -1 → ‖∑ k ∈ Finset.Icc 1 N,
          (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
            Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ)‖ ≤ g θ) ∧
      (∀ N : ℕ, ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Icc a b)),
        ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
          Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ)‖ ≤ g θ) :=
  exists_integrableOn_log_bound a b fun N _ ↦
    norm_sum_neg_neg_one_pow_div_add_mul_cexp_le_of_cos_ne hμ N

/-- Fixed `L¹`-integrable dominator on `[a, b]` for positive-frequency alternating Lerch cosine
partial sums. -/
theorem exists_integrableOn_bound_sum_pos_neg_one_pow_div_add_mul_cos
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (a b : ℝ) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume a b ∧ MeasureTheory.IntegrableOn g (Set.Icc a b) ∧
      (∀ N : ℕ, ∀ θ : ℝ, Real.cos θ ≠ -1 → ‖∑ k ∈ Finset.Icc 1 N,
          (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.cos (k * θ)‖ ≤ g θ) ∧
      (∀ N : ℕ, ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Icc a b)),
        ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.cos (k * θ)‖ ≤ g θ) :=
  exists_integrableOn_log_bound a b fun N _ ↦
    norm_sum_pos_neg_one_pow_div_add_mul_cos_le_of_cos_ne hμ N

/-- Fixed `L¹`-integrable dominator on `[a, b]` for negative-frequency alternating Lerch cosine
partial sums. -/
theorem exists_integrableOn_bound_sum_neg_neg_one_pow_div_add_mul_cos
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (a b : ℝ) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume a b ∧ MeasureTheory.IntegrableOn g (Set.Icc a b) ∧
      (∀ N : ℕ, ∀ θ : ℝ, Real.cos θ ≠ -1 → ‖∑ k ∈ Finset.Icc 1 N,
          (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
            Complex.cos ((-(k : ℤ) : ℂ) * θ)‖ ≤ g θ) ∧
      (∀ N : ℕ, ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Icc a b)),
        ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
          Complex.cos ((-(k : ℤ) : ℂ) * θ)‖ ≤ g θ) :=
  exists_integrableOn_log_bound a b fun N _ ↦
    norm_sum_neg_neg_one_pow_div_add_mul_cos_le_of_cos_ne hμ N

/-- Constant `L¹`-integrable dominator on `[a, b]` for positive-frequency alternating Lerch sine
partial sums. -/
theorem exists_integrableOn_bound_sum_pos_neg_one_pow_div_add_mul_sin
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (a b : ℝ) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume a b ∧ MeasureTheory.IntegrableOn g (Set.Icc a b) ∧
      (∀ N : ℕ, ∀ θ : ℝ,
        ‖∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.sin (k * θ)‖ ≤ g θ) :=
  ⟨fun _ ↦ 1 + Real.pi + lerchRemainderNormSum μ, intervalIntegrable_const,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    norm_sum_pos_neg_one_pow_div_add_mul_sin_le hμ⟩

/-- Constant `L¹`-integrable dominator on `[a, b]` for negative-frequency alternating Lerch sine
partial sums. -/
theorem exists_integrableOn_bound_sum_neg_neg_one_pow_div_add_mul_sin
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (a b : ℝ) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume a b ∧ MeasureTheory.IntegrableOn g (Set.Icc a b) ∧
      (∀ N : ℕ, ∀ θ : ℝ, ‖∑ k ∈ Finset.Icc 1 N,
          (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
            Complex.sin ((-(k : ℤ) : ℂ) * θ)‖ ≤ g θ) :=
  ⟨fun _ ↦ 1 + Real.pi + lerchRemainderNormSum (-μ), intervalIntegrable_const,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    norm_sum_neg_neg_one_pow_div_add_mul_sin_le hμ⟩

/-! ### 4. Symmetric Lerch/Cotangent Exponential, Cosine, and Sine Fourier Series -/

private lemma sin_pi_mul_ne_zero {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) :
    Complex.sin (Real.pi * μ) ≠ 0 := fun h ↦ by
  rcases Complex.sin_eq_zero_iff.mp h with ⟨k, hk⟩
  exact hμ k (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (hk.trans (mul_comm _ _)))

private lemma cexp_I_mul_int_mul_pi (n : ℤ) :
    Complex.exp (Complex.I * (n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
  rw [show Complex.I * (n : ℂ) * (Real.pi : ℂ) = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
    exp_intCast_mul, Complex.exp_pi_mul_I]

private lemma cexp_neg_I_mul_int_mul_pi (n : ℤ) :
    Complex.exp (-Complex.I * (n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
  rw [neg_mul, neg_mul, Complex.exp_neg, cexp_I_mul_int_mul_pi]
  exact inv_eq_of_mul_eq_one_right (by rw [← mul_zpow]; simp)

private lemma cexp_neg_I_mul_add_pi (z : ℂ) (n : ℤ) :
    Complex.exp ((-Complex.I * ((n : ℂ) + z)) * (Real.pi : ℂ)) =
      (-1 : ℂ) ^ n * Complex.exp (-Complex.I * z * (Real.pi : ℂ)) := by
  rw [show (-Complex.I * ((n : ℂ) + z)) * (Real.pi : ℂ) = -Complex.I * (n : ℂ) * (Real.pi : ℂ) +
      (-Complex.I * z * (Real.pi : ℂ)) by ring, Complex.exp_add, cexp_neg_I_mul_int_mul_pi]

private lemma cexp_neg_I_mul_add_neg_pi (z : ℂ) (n : ℤ) :
    Complex.exp ((-Complex.I * ((n : ℂ) + z)) * ((-Real.pi : ℝ) : ℂ)) =
      (-1 : ℂ) ^ n * Complex.exp (Complex.I * z * (Real.pi : ℂ)) := by
  rw [show (-Complex.I * ((n : ℂ) + z)) * ((-Real.pi : ℝ) : ℂ) = Complex.I * (n : ℂ) *
      (Real.pi : ℂ) + Complex.I * z * (Real.pi : ℂ) by push_cast; ring,
    Complex.exp_add, cexp_I_mul_int_mul_pi]

private lemma cexp_neg_sub_cexp_pos_pi (μ : ℂ) :
    Complex.exp (-Complex.I * μ * (Real.pi : ℂ)) -
      Complex.exp (Complex.I * μ * (Real.pi : ℂ)) = -2 * Complex.I * Complex.sin (Real.pi * μ) := by
  rw [csin_mul, show Complex.I * ((Real.pi : ℂ) * μ) = Complex.I * μ * (Real.pi : ℂ) by ring,
    show -Complex.I * ((Real.pi : ℂ) * μ) = -Complex.I * μ * (Real.pi : ℂ) by ring]
  field_simp [Complex.I_ne_zero]; ring

private lemma hasDerivAt_cexp_const_mul (a : ℂ) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (a * (s : ℂ))) (a * Complex.exp (a * (θ : ℂ))) θ :=
  ((Complex.hasDerivAt_exp _).comp θ
    (by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul a)).congr_deriv (by ring)

private def lerchCircleFun (μ : ℂ) (θ : ℝ) : ℂ :=
  Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * θ) + Complex.I * θ

private lemma continuous_lerchCircleFun (μ : ℂ) : Continuous (lerchCircleFun μ) :=
  show Continuous fun θ : ℝ ↦ Real.pi / Complex.sin (Real.pi * μ) *
    Complex.exp (-Complex.I * μ * θ) + Complex.I * θ by fun_prop

private lemma lerchCircleFun_periodic_eq {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) :
    lerchCircleFun μ (-Real.pi) = lerchCircleFun μ (-Real.pi + 2 * Real.pi) := by
  have hsin := sin_pi_mul_ne_zero hμ
  rw [show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring, lerchCircleFun, lerchCircleFun,
    show -Complex.I * μ * ((-Real.pi : ℝ) : ℂ) = Complex.I * μ * (Real.pi : ℂ) by push_cast; ring,
    show Complex.I * ((-Real.pi : ℝ) : ℂ) = -(Complex.I * (Real.pi : ℂ)) by push_cast; ring]
  linear_combination -(Real.pi / Complex.sin (Real.pi * μ)) * cexp_neg_sub_cexp_pos_pi μ +
    (2 * Complex.I) * (div_mul_cancel₀ (Real.pi : ℂ) hsin)

private def lerchCircleCMap {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) : C(AddCircle (2 * Real.pi), ℂ) :=
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  ⟨AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (lerchCircleFun μ), AddCircle.liftIoc_continuous
    (lerchCircleFun_periodic_eq hμ) (continuous_lerchCircleFun μ).continuousOn⟩

private lemma fourier_two_pi_coe (n : ℤ) (θ : ℝ) :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    AddCircle.fourier n (θ : AddCircle (2 * Real.pi)) = Complex.exp (Complex.I * (n : ℂ) * θ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [AddCircle.fourier_coe_apply]; congr 1; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma fourierCoeff_lerchCircleCMap_zero {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    AddCircle.fourierCoeff (lerchCircleCMap hμ) 0 = μ⁻¹ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hsin := sin_pi_mul_ne_zero hμ; have hμ0 : μ ≠ 0 := by simpa using hμ 0
  change AddCircle.fourierCoeff (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (lerchCircleFun μ)) 0 =
    μ⁻¹
  rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral]
  simp only [neg_zero, AddCircle.fourier_zero, one_mul, smul_eq_mul,
    show (-Real.pi + 2 * Real.pi) = Real.pi by ring]
  let c : ℂ := Real.pi / Complex.sin (Real.pi * μ)
  let G : ℝ → ℂ := fun θ ↦
    c / (-Complex.I * μ) * Complex.exp (-Complex.I * μ * θ) + Complex.I / 2 * (θ : ℂ) ^ 2
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt G (lerchCircleFun μ θ) θ := fun θ _ ↦ by
    refine (((hasDerivAt_cexp_const_mul (-Complex.I * μ) θ).const_mul (c / (-Complex.I * μ))).add
      (((Complex.ofRealCLM.hasDerivAt (x := θ)).pow 2).const_mul (Complex.I / 2))).congr_deriv ?_
    dsimp only [lerchCircleFun]
    rw [← mul_assoc, div_mul_cancel₀ c (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hμ0)]
    simp [Complex.ofRealCLM_apply, c]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_lerchCircleFun μ).intervalIntegrable _ _), Complex.real_smul]; dsimp only [G]
  rw [show -Complex.I * μ * ((-Real.pi : ℝ) : ℂ) = Complex.I * μ * (Real.pi : ℂ) by push_cast; ring,
    show ((-Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) ^ 2 by push_cast; ring,
    show ∀ x y z : ℂ, x + z - (y + z) = x - y by intros; ring, ← mul_sub,
    cexp_neg_sub_cexp_pos_pi]
  dsimp only [c]; push_cast
  field_simp [hsin, hμ0, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]; ring

private lemma fourierCoeff_lerchCircleCMap_ne_zero {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {n : ℤ} (hn : n ≠ 0) :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    AddCircle.fourierCoeff (lerchCircleCMap hμ) n =
      (-1 : ℂ) ^ n / ((n : ℂ) + μ) - (-1 : ℂ) ^ n / (n : ℂ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hsin := sin_pi_mul_ne_zero hμ; have hn_c : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hnm : (n : ℂ) + μ ≠ 0 := int_add_ne_zero hμ n
  change AddCircle.fourierCoeff (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (lerchCircleFun μ)) n =
    _
  rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral,
    show (-Real.pi + 2 * Real.pi) - (-Real.pi) = 2 * Real.pi by ring,
    show (-Real.pi + 2 * Real.pi) = Real.pi by ring]
  simp_rw [smul_eq_mul, show ∀ θ : ℝ, AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi)) =
    Complex.exp (-Complex.I * (n : ℂ) * θ) from fun θ ↦ by
    rw [fourier_two_pi_coe]; congr 1; push_cast; ring]
  let c : ℂ := Real.pi / Complex.sin (Real.pi * μ)
  let G : ℝ → ℂ := fun θ ↦
    c / (-Complex.I * ((n : ℂ) + μ)) * Complex.exp (-Complex.I * ((n : ℂ) + μ) * θ) +
      (-(θ : ℂ) / (n : ℂ) + Complex.I / (n : ℂ) ^ 2) * Complex.exp (-Complex.I * (n : ℂ) * θ)
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt G (Complex.exp (-Complex.I * (n : ℂ) * θ) * lerchCircleFun μ θ) θ := fun θ _ ↦ by
    have hb1 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) / (n : ℂ) + Complex.I / (n : ℂ) ^ 2)
        (-(1 : ℂ) / (n : ℂ)) θ := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := θ)).neg).div_const (n : ℂ)).add_const
        (Complex.I / (n : ℂ) ^ 2)
    refine (((hasDerivAt_cexp_const_mul (-Complex.I * ((n : ℂ) + μ)) θ).const_mul
      (c / (-Complex.I * ((n : ℂ) + μ)))).add
      (hb1.mul (hasDerivAt_cexp_const_mul (-Complex.I * (n : ℂ)) θ))).congr_deriv ?_
    dsimp only [lerchCircleFun]
    change _ = Complex.exp (-Complex.I * (n : ℂ) * θ) *
      (c * Complex.exp (-Complex.I * μ * θ) + Complex.I * θ)
    rw [← mul_assoc, div_mul_cancel₀ c (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hnm),
      show Complex.exp (-Complex.I * ((n : ℂ) + μ) * (θ : ℂ)) =
        Complex.exp (-Complex.I * (n : ℂ) * θ) * Complex.exp (-Complex.I * μ * θ) by
        rw [← Complex.exp_add]; congr 1; ring]
    field_simp [hn_c]
    rw [show -(Complex.I * (-((n : ℂ) * (θ : ℂ)) + Complex.I)) =
      Complex.I * (n : ℂ) * (θ : ℂ) - Complex.I * Complex.I by ring, Complex.I_mul_I]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.mul (by fun_prop) (continuous_lerchCircleFun μ)).intervalIntegrable _ _),
    Complex.real_smul]; dsimp only [G]
  rw [cexp_neg_I_mul_add_pi μ n, cexp_neg_I_mul_add_neg_pi μ n, cexp_neg_I_mul_int_mul_pi n,
    show -Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ) = Complex.I * (n : ℂ) * (Real.pi : ℂ) by
      push_cast; ring, cexp_I_mul_int_mul_pi n,
    show c / (-Complex.I * ((n : ℂ) + μ)) *
        ((-1 : ℂ) ^ n * Complex.exp (-Complex.I * μ * (Real.pi : ℂ))) +
      (-(Real.pi : ℂ) / (n : ℂ) + Complex.I / (n : ℂ) ^ 2) * (-1 : ℂ) ^ n -
      (c / (-Complex.I * ((n : ℂ) + μ)) *
        ((-1 : ℂ) ^ n * Complex.exp (Complex.I * μ * (Real.pi : ℂ))) +
        (-((-Real.pi : ℝ) : ℂ) / (n : ℂ) + Complex.I / (n : ℂ) ^ 2) * (-1 : ℂ) ^ n) =
      c / (-Complex.I * ((n : ℂ) + μ)) * (-1 : ℂ) ^ n * (Complex.exp (-Complex.I * μ *
        (Real.pi : ℂ)) - Complex.exp (Complex.I * μ * (Real.pi : ℂ))) -
        2 * (Real.pi : ℂ) / (n : ℂ) * (-1 : ℂ) ^ n by push_cast; ring, cexp_neg_sub_cexp_pos_pi]
  dsimp only [c]; push_cast
  field_simp [hsin, hnm, hn_c, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]

private lemma summable_fourierCoeff_lerchCircleCMap {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    Summable (AddCircle.fourierCoeff (lerchCircleCMap hμ)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hpos : Summable (fun k : ℕ ↦ ‖AddCircle.fourierCoeff (lerchCircleCMap hμ) (k : ℤ)‖) := by
    refine (summable_nat_add_iff 1).mp
      ((summable_lerch_remainder_norm μ).of_norm_bounded fun k ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _),
      fourierCoeff_lerchCircleCMap_ne_zero hμ (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0)]
    have hnorm := norm_inv_add_sub_inv_eq μ (n := ((k + 1 : ℕ) : ℤ))
      (by omega) (add_nat_succ_ne_zero hμ k)
    rw [Int.cast_natCast, zpow_natCast, Complex.norm_natCast] at hnorm; exact hnorm.le
  have hneg : Summable (fun k : ℕ ↦ ‖AddCircle.fourierCoeff (lerchCircleCMap hμ) (-(k : ℤ))‖) := by
    refine (summable_nat_add_iff 1).mp
      ((summable_lerch_remainder_norm (-μ)).of_norm_bounded fun k ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _),
      fourierCoeff_lerchCircleCMap_ne_zero hμ (by omega : -((k + 1 : ℕ) : ℤ) ≠ 0)]
    have hnorm := norm_inv_add_sub_inv_eq μ (n := -((k + 1 : ℕ) : ℤ)) (by omega)
      (int_add_ne_zero hμ (-((k + 1 : ℕ) : ℤ)))
    rw [Int.cast_neg, Int.cast_natCast] at hnorm ⊢
    rw [norm_neg, Complex.norm_natCast, ← norm_neg μ, show ‖-(((k + 1 : ℕ) : ℂ)) + μ‖ =
      ‖((k + 1 : ℕ) : ℂ) + (-μ)‖ by rw [← norm_neg (-(((k + 1 : ℕ) : ℂ)) + μ)]; congr 1; ring]
      at hnorm
    exact hnorm.le
  exact (summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩).of_norm

private lemma tendsto_Icc_neg_to_pos_of_hasSum {a : ℤ → ℂ} {L : ℂ} (h : HasSum a L) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n) atTop (𝓝 L) := by
  refine h.comp ?_; rw [SummationFilter.unconditional_filter, Filter.tendsto_atTop]
  refine fun s ↦ Filter.eventually_atTop.mpr ⟨s.sup Int.natAbs, fun N hN n hn ↦ ?_⟩
  rw [Finset.mem_Icc]; have hle := (Finset.le_sup (f := Int.natAbs) hn).trans hN; omega

private lemma sum_Icc_neg_to_pos_split {E : Type*} [AddCommGroup E] (N : ℕ) (f : ℤ → E) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, f n =
      f 0 + (∑ k ∈ Finset.Icc 1 N, f (k : ℤ)) + ∑ k ∈ Finset.Icc 1 N, f (-(k : ℤ)) := by
  induction N with | zero => simp | succ N ih =>
    rw [show Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) = insert (-(N + 1 : ℤ))
        (insert (N + 1 : ℤ) (Finset.Icc (-(N : ℤ)) N)) by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]; push_cast; abel

private lemma sum_Icc_neg_to_pos_sawtooth_eq (N : ℕ) (θ : ℝ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n / (n : ℂ) * Complex.exp (Complex.I * n * θ)) =
      2 * Complex.I *
        ((∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * θ) : ℝ) : ℂ) := by
  rw [sum_Icc_neg_to_pos_split N]; simp only [↓reduceIte, zero_add]; push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : (k : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (neg_ne_zero.mpr hk0 h).elim), neg_one_zpow_neg_nat,
    zpow_natCast, csin_mul,
    show Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ) = Complex.I * ((k : ℂ) * (θ : ℂ)) by ring,
    show Complex.I * -(k : ℂ) * (θ : ℂ) = -Complex.I * ((k : ℂ) * (θ : ℂ)) by ring]
  field_simp [Complex.I_ne_zero, show (k : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]; ring

/-- Symmetric Lerch/cotangent exponential Fourier series on `(-π, π)`. -/
theorem tendsto_sum_neg_one_pow_div_add_mul_cexp {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ))
      atTop (𝓝 (Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * θ))) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hhasSum := AddCircle.hasSum_fourier_series_apply_of_summable
    (summable_fourierCoeff_lerchCircleCMap hμ) (θ : AddCircle (2 * Real.pi))
  dsimp only [lerchCircleCMap, ContinuousMap.coe_mk] at hhasSum
  rw [AddCircle.liftIoc_coe_apply ⟨hθ.1, le_of_lt (by linarith [hθ.2])⟩] at hhasSum
  have hrew (n : ℤ) :
      AddCircle.fourierCoeff (lerchCircleCMap hμ) n • AddCircle.fourier n (θ : AddCircle
        (2 * Real.pi)) +
        (if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n / (n : ℂ) * Complex.exp (Complex.I * n * θ)) =
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ) := by
    rw [smul_eq_mul, fourier_two_pi_coe]; rcases eq_or_ne n 0 with rfl | hn
    · rw [fourierCoeff_lerchCircleCMap_zero hμ]; simp
    · rw [fourierCoeff_lerchCircleCMap_ne_zero hμ hn,
        ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]; ring
  simp_rw [show ∀ N : ℕ, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ) =
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        AddCircle.fourierCoeff (lerchCircleCMap hμ) n • AddCircle.fourier n (θ : AddCircle
          (2 * Real.pi))) +
      2 * Complex.I *
        ((∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (k * θ) : ℝ) : ℂ)
    from fun N ↦ by simp_rw [← hrew, Finset.sum_add_distrib, sum_Icc_neg_to_pos_sawtooth_eq] ]
  rw [show Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * θ) =
      lerchCircleFun μ θ + 2 * Complex.I * ((-θ / 2 : ℝ) : ℂ) by
    dsimp only [lerchCircleFun]; push_cast; ring]
  exact (tendsto_Icc_neg_to_pos_of_hasSum hhasSum).add ((tendsto_const_nhds (x :=
    (2 * Complex.I : ℂ))).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_sum_neg_one_pow_mul_sin_div hθ)))

/-- Decomposition `S⁺(μ, θ) + S⁻(μ, θ) + μ⁻¹ = π / sin (π * μ) * exp (-I * μ * θ)` on
`(-π, π)`. -/
theorem posAlternatingLerchLimit_add_negAlternatingLerchLimit_add_inv
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    posAlternatingLerchLimit μ θ + negAlternatingLerchLimit μ θ + μ⁻¹ =
      Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * θ) := by
  have hsymm := ((tendsto_const_nhds (x := μ⁻¹)).add
    (tendsto_sum_pos_neg_one_pow_div_add_mul_cexp hμ hθ)).add
    (tendsto_sum_neg_neg_one_pow_div_add_mul_cexp hμ hθ)
  simp_rw [show ∀ N : ℕ, μ⁻¹ +
      (∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.exp (Complex.I * k * θ)) +
      (∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) *
        Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ) from fun N ↦ by
    simpa [Int.cast_natCast] using (sum_Icc_neg_to_pos_split N
      (fun n : ℤ ↦ (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ))).symm]
    at hsymm
  linear_combination tendsto_nhds_unique hsymm (tendsto_sum_neg_one_pow_div_add_mul_cexp hμ hθ)

private lemma sum_mul_ccos_eq {ι : Type*} (s : Finset ι) (c f : ι → ℂ) (θ : ℝ) :
    ∑ i ∈ s, c i * Complex.cos (f i * θ) =
      ((∑ i ∈ s, c i * Complex.exp (Complex.I * f i * θ)) +
        ∑ i ∈ s, c i * Complex.exp (Complex.I * f i * (-θ : ℝ))) / 2 := by
  rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ccos_mul, show Complex.I * (f i * (θ : ℂ)) = Complex.I * f i * (θ : ℂ) by ring,
    show -Complex.I * (f i * (θ : ℂ)) = Complex.I * f i * ((-θ : ℝ) : ℂ) by push_cast; ring]; ring

private lemma sum_mul_csin_eq {ι : Type*} (s : Finset ι) (c f : ι → ℂ) (θ : ℝ) :
    ∑ i ∈ s, c i * Complex.sin (f i * θ) =
      ((∑ i ∈ s, c i * Complex.exp (Complex.I * f i * θ)) -
        ∑ i ∈ s, c i * Complex.exp (Complex.I * f i * (-θ : ℝ))) / (2 * Complex.I) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [csin_mul, show Complex.I * (f i * (θ : ℂ)) = Complex.I * f i * (θ : ℂ) by ring,
    show -Complex.I * (f i * (θ : ℂ)) = Complex.I * f i * ((-θ : ℝ) : ℂ) by push_cast; ring]; ring

private lemma ccos_mu_theta (μ : ℂ) (θ : ℝ) :
    (Complex.exp (-Complex.I * μ * θ) + Complex.exp (-Complex.I * μ * (-θ : ℝ))) / 2 =
      Complex.cos (μ * θ) := by
  rw [ccos_mul (μ * θ), show Complex.I * (μ * (θ : ℂ)) = -Complex.I * μ * ((-θ : ℝ) : ℂ) by
      push_cast; ring, show -Complex.I * (μ * (θ : ℂ)) = -Complex.I * μ * (θ : ℂ) by ring]; ring

private lemma csin_mu_theta (μ : ℂ) (θ : ℝ) :
    (Complex.exp (-Complex.I * μ * θ) - Complex.exp (-Complex.I * μ * (-θ : ℝ))) / (2 * Complex.I) =
      -Complex.sin (μ * θ) := by
  rw [csin_mul (μ * θ), show Complex.I * (μ * (θ : ℂ)) = -Complex.I * μ * ((-θ : ℝ) : ℂ) by
      push_cast; ring, show -Complex.I * (μ * (θ : ℂ)) = -Complex.I * μ * (θ : ℂ) by ring]; ring

private lemma sum_Icc_neg_to_pos_cos_eq {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) (N : ℕ) (θ : ℝ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.cos (n * θ) =
      μ⁻¹ + ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ k * (2 * μ / (μ ^ 2 - (k : ℂ) ^ 2)) * Complex.cos (k * θ) := by
  rw [sum_Icc_neg_to_pos_split N, show (-1 : ℂ) ^ (0 : ℤ) / (((0 : ℤ) : ℂ) + μ) *
    Complex.cos (((0 : ℤ) : ℂ) * θ) = μ⁻¹ by simp, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkp : (k : ℂ) + μ ≠ 0 := by simpa using int_add_ne_zero hμ (k : ℤ)
  have hkn : -(k : ℂ) + μ ≠ 0 := by simpa using int_add_ne_zero hμ (-(k : ℤ))
  push_cast; rw [zpow_natCast, neg_one_zpow_neg_nat, neg_mul, Complex.cos_neg]
  field_simp [hkp, hkn, show μ ^ 2 - (k : ℂ) ^ 2 = ((k : ℂ) + μ) * (-(k : ℂ) + μ) by ring]; ring

private lemma summable_symm_cos_coeff (μ : ℂ) :
    Summable (fun k : ℕ ↦ ‖(-1 : ℂ) ^ (k + 1) * (2 * μ / (μ ^ 2 - ((k + 1 : ℕ) : ℂ) ^ 2))‖) := by
  refine ((summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
    (4 * ‖μ‖))).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]; refine ⟨Nat.ceil (2 * ‖μ‖), fun k hk ↦ ?_⟩
  have hk_cast : 2 * ‖μ‖ ≤ (k : ℝ) := (Nat.le_ceil (2 * ‖μ‖)).trans (by exact_mod_cast hk)
  have hsq : ‖μ‖ ^ 2 ≤ (((k + 1 : ℕ) : ℝ) ^ 2) / 2 := by
    nlinarith [norm_nonneg μ, (by push_cast; linarith : 2 * ‖μ‖ ≤ ((k + 1 : ℕ) : ℝ))]
  have hden : (((k + 1 : ℕ) : ℝ) ^ 2) / 2 ≤ ‖μ ^ 2 - ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
    have h := norm_sub_le (μ ^ 2) (μ ^ 2 - ((k + 1 : ℕ) : ℂ) ^ 2)
    rw [sub_sub_cancel, norm_pow, norm_pow, Complex.norm_natCast] at h; linarith
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, show ‖(-1 : ℂ) ^ (k + 1)‖ = 1 by simp,
    one_mul, norm_div, norm_mul, Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq (by ring)

/-- Symmetric Lerch/cotangent cosine Fourier series on the closed interval `[-π, π]`. -/
theorem tendsto_sum_neg_one_pow_div_add_mul_cos {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.cos (n * θ))
      atTop (𝓝 (Real.pi / Complex.sin (Real.pi * μ) * Complex.cos (μ * θ))) := by
  let term : ℕ → ℝ → ℂ := fun k t ↦ (-1 : ℂ) ^ (k + 1) *
    (2 * μ / (μ ^ 2 - ((k + 1 : ℕ) : ℂ) ^ 2)) * Complex.cos (((k + 1 : ℕ) : ℂ) * t)
  let H : ℝ → ℂ := fun t ↦ μ⁻¹ + ∑' k : ℕ, term k t
  have hterm_bound : ∀ k t,
      ‖term k t‖ ≤ ‖(-1 : ℂ) ^ (k + 1) * (2 * μ / (μ ^ 2 - ((k + 1 : ℕ) : ℂ) ^ 2))‖ := fun k t ↦ by
    dsimp only [term]; rw [norm_mul, ccos_nat_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have htend_H (t : ℝ) : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.cos (n * t)) atTop (𝓝 (H t)) := by
    simp_rw [show ∀ N : ℕ, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.cos (n * t) = μ⁻¹ + ∑ k ∈ Finset.range N, term k t
      from fun N ↦ by rw [sum_Icc_neg_to_pos_cos_eq hμ, sum_Icc_one_eq_sum_range] ]
    exact tendsto_const_nhds.add
      ((summable_symm_cos_coeff μ).of_norm_bounded (fun k ↦ hterm_bound k t)).hasSum.tendsto_sum_nat
  have hioo_eq : ∀ t ∈ Set.Ioo (-Real.pi) Real.pi,
      H t = Real.pi / Complex.sin (Real.pi * μ) * Complex.cos (μ * t) := fun t ht ↦ by
    have havg := ((tendsto_sum_neg_one_pow_div_add_mul_cexp hμ ht).add
      (tendsto_sum_neg_one_pow_div_add_mul_cexp hμ (neg_mem_Ioo_pi ht))).div_const 2
    simp_rw [← sum_mul_ccos_eq] at havg; rw [← mul_add, mul_div_assoc, ccos_mu_theta] at havg
    exact tendsto_nhds_unique (htend_H t) havg
  have hsub_cl : Set.Icc (-Real.pi) Real.pi ⊆
      {t : ℝ | H t = Real.pi / Complex.sin (Real.pi * μ) * Complex.cos (μ * t)} := by
    rw [← closure_Ioo (by linarith [Real.pi_pos] : (-Real.pi : ℝ) ≠ Real.pi)]
    exact (isClosed_eq (continuous_const.add (continuous_tsum (fun k ↦ by fun_prop)
      (summable_symm_cos_coeff μ) hterm_bound)) (by fun_prop)).closure_subset_iff.mpr hioo_eq
  rw [← hsub_cl hθ]; exact htend_H θ

/-- Convergence of the positive-frequency alternating Lerch cosine partial sums on `(-π, π)`. -/
theorem tendsto_sum_pos_neg_one_pow_div_add_mul_cos {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.cos (k * θ))
      atTop (𝓝 ((posAlternatingLerchLimit μ θ + posAlternatingLerchLimit μ (-θ)) / 2)) := by
  simpa only [← sum_mul_ccos_eq] using ((tendsto_sum_pos_neg_one_pow_div_add_mul_cexp hμ hθ).add
    (tendsto_sum_pos_neg_one_pow_div_add_mul_cexp hμ (neg_mem_Ioo_pi hθ))).div_const 2

/-- Convergence of the negative-frequency alternating Lerch cosine partial sums on `(-π, π)`. -/
theorem tendsto_sum_neg_neg_one_pow_div_add_mul_cos {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) * Complex.cos ((-(k : ℤ) : ℂ) * θ))
      atTop (𝓝 ((negAlternatingLerchLimit μ θ + negAlternatingLerchLimit μ (-θ)) / 2)) := by
  have hlim : (negAlternatingLerchLimit μ θ + negAlternatingLerchLimit μ (-θ)) / 2 =
      -((posAlternatingLerchLimit (-μ) θ + posAlternatingLerchLimit (-μ) (-θ)) / 2) := by
    simp only [negAlternatingLerchLimit_def, neg_neg]; ring
  simp_rw [sum_neg_neg_one_pow_div_add_mul_cos_eq, hlim]
  exact (tendsto_sum_pos_neg_one_pow_div_add_mul_cos (neg_mem_ne_int hμ) hθ).neg

/-- Split identity for the one-sided alternating Lerch cosine limits on `(-π, π)`. -/
theorem tendsto_sum_neg_one_pow_div_add_mul_cos_split {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (posAlternatingLerchLimit μ θ + posAlternatingLerchLimit μ (-θ)) / 2 +
      (negAlternatingLerchLimit μ θ + negAlternatingLerchLimit μ (-θ)) / 2 + μ⁻¹ =
      Real.pi / Complex.sin (Real.pi * μ) * Complex.cos (μ * θ) := by
  rw [← ccos_mu_theta μ θ]
  linear_combination (posAlternatingLerchLimit_add_negAlternatingLerchLimit_add_inv hμ hθ +
    posAlternatingLerchLimit_add_negAlternatingLerchLimit_add_inv hμ (neg_mem_Ioo_pi hθ)) / 2

/-- Symmetric Lerch/cotangent sine Fourier series on `(-π, π)`. -/
theorem tendsto_sum_neg_one_pow_div_add_mul_sin {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.sin (n * θ))
      atTop (𝓝 (-Real.pi / Complex.sin (Real.pi * μ) * Complex.sin (μ * θ))) := by
  have hdiff := ((tendsto_sum_neg_one_pow_div_add_mul_cexp hμ hθ).sub
    (tendsto_sum_neg_one_pow_div_add_mul_cexp hμ (neg_mem_Ioo_pi hθ))).div_const (2 * Complex.I)
  simp_rw [← sum_mul_csin_eq] at hdiff; rw [← mul_sub, mul_div_assoc, csin_mu_theta] at hdiff
  simpa [neg_div, neg_mul, mul_neg] using hdiff

/-- Convergence of the positive-frequency alternating Lerch sine partial sums on `(-π, π)`. -/
theorem tendsto_sum_pos_neg_one_pow_div_add_mul_sin {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ k / ((k : ℂ) + μ) * Complex.sin (k * θ))
      atTop
      (𝓝 ((posAlternatingLerchLimit μ θ - posAlternatingLerchLimit μ (-θ)) / (2 * Complex.I))) := by
  simpa only [← sum_mul_csin_eq] using ((tendsto_sum_pos_neg_one_pow_div_add_mul_cexp hμ hθ).sub
    (tendsto_sum_pos_neg_one_pow_div_add_mul_cexp hμ (neg_mem_Ioo_pi hθ))).div_const (2 * Complex.I)

/-- Convergence of the negative-frequency alternating Lerch sine partial sums on `(-π, π)`. -/
theorem tendsto_sum_neg_neg_one_pow_div_add_mul_sin {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (-(k : ℤ)) / ((-(k : ℤ) : ℂ) + μ) * Complex.sin ((-(k : ℤ) : ℂ) * θ))
      atTop
      (𝓝 ((negAlternatingLerchLimit μ θ - negAlternatingLerchLimit μ (-θ)) / (2 * Complex.I))) := by
  have hlim : (negAlternatingLerchLimit μ θ - negAlternatingLerchLimit μ (-θ)) / (2 * Complex.I) =
      (posAlternatingLerchLimit (-μ) θ - posAlternatingLerchLimit (-μ) (-θ)) /
        (2 * Complex.I) := by simp only [negAlternatingLerchLimit_def, neg_neg]; ring
  simp_rw [sum_neg_neg_one_pow_div_add_mul_sin_eq, hlim]
  exact tendsto_sum_pos_neg_one_pow_div_add_mul_sin (neg_mem_ne_int hμ) hθ

/-- Split identity for the one-sided alternating Lerch sine limits on `(-π, π)`. -/
theorem tendsto_sum_neg_one_pow_div_add_mul_sin_split {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (posAlternatingLerchLimit μ θ - posAlternatingLerchLimit μ (-θ)) / (2 * Complex.I) +
      (negAlternatingLerchLimit μ θ - negAlternatingLerchLimit μ (-θ)) / (2 * Complex.I) =
      -Real.pi / Complex.sin (Real.pi * μ) * Complex.sin (μ * θ) := by
  rw [show -Real.pi / Complex.sin (Real.pi * μ) * Complex.sin (μ * θ) =
      Real.pi / Complex.sin (Real.pi * μ) * (-Complex.sin (μ * θ)) by ring, ← csin_mu_theta μ θ]
  linear_combination (posAlternatingLerchLimit_add_negAlternatingLerchLimit_add_inv hμ hθ -
    posAlternatingLerchLimit_add_negAlternatingLerchLimit_add_inv hμ (neg_mem_Ioo_pi hθ)) /
    (2 * Complex.I)

/-! ### 5. Shifted-Interval and Unalternated Lerch/Cotangent Fourier Series -/

private lemma tendsto_lerch_shift {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {θ δ : ℝ}
    (hφ : θ + δ ∈ Set.Ioo (-Real.pi) Real.pi) (c : ℤ → ℂ)
    (hc : ∀ n : ℤ, c n * Complex.exp (Complex.I * n * θ) =
      (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * ((θ + δ : ℝ) : ℂ))) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * Complex.exp (Complex.I * n * θ))
      atTop (𝓝 (Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * (θ + δ)))) := by
  simp_rw [Finset.sum_congr rfl fun n _ ↦ hc n]
  simpa [Complex.ofReal_add] using tendsto_sum_neg_one_pow_div_add_mul_cexp hμ hφ

private lemma cexp_I_int_mul_add_mul_two_pi (n : ℤ) (θ : ℝ) (m : ℤ) :
    Complex.exp (Complex.I * n * θ) =
      Complex.exp (Complex.I * n * ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
  rw [show Complex.I * (n : ℂ) * (θ : ℂ) = Complex.I * (n : ℂ) *
      ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) +
      (-(n * m : ℤ) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Shifted alternating Lerch/cotangent exponential Fourier series on `(π, 3π)`. -/
theorem tendsto_sum_neg_one_pow_div_add_mul_cexp_Ioo_pi_three_pi
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo Real.pi (3 * Real.pi)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ))
      atTop (𝓝 (Real.pi / Complex.sin (Real.pi * μ) *
        Complex.exp (-Complex.I * μ * (θ - 2 * Real.pi)))) := by
  simpa [sub_eq_add_neg] using tendsto_lerch_shift hμ (δ := -(2 * Real.pi))
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (fun n ↦ (-1 : ℂ) ^ n / ((n : ℂ) + μ))
    fun n ↦ by rw [cexp_I_int_mul_add_mul_two_pi n θ (-1)]; simp

/-- Shifted alternating Lerch/cotangent exponential Fourier series on `(-3π, -π)`. -/
theorem tendsto_sum_neg_one_pow_div_add_mul_cexp_Ioo_neg_three_pi_neg_pi
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-3 * Real.pi) (-Real.pi)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ))
      atTop (𝓝 (Real.pi / Complex.sin (Real.pi * μ) *
        Complex.exp (-Complex.I * μ * (θ + 2 * Real.pi)))) := by
  simpa using tendsto_lerch_shift hμ (δ := 2 * Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    (fun n ↦ (-1 : ℂ) ^ n / ((n : ℂ) + μ)) fun n ↦ by
      rw [cexp_I_int_mul_add_mul_two_pi n θ 1]; simp

/-- Unalternated Lerch/cotangent exponential Fourier series on `(0, 2π)`. -/
theorem tendsto_sum_div_add_mul_cexp_pos
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (1 : ℂ) / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ))
      atTop (𝓝 (Real.pi / Complex.sin (Real.pi * μ) *
        Complex.exp (-Complex.I * μ * (θ - Real.pi)))) := by
  simpa [sub_eq_add_neg] using tendsto_lerch_shift hμ (δ := -Real.pi)
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (fun n ↦ (1 : ℂ) / ((n : ℂ) + μ)) fun n ↦ by
      rw [show Complex.I * (n : ℂ) * (θ : ℂ) = Complex.I * (n : ℂ) * ((θ + -Real.pi : ℝ) : ℂ) +
        Complex.I * (n : ℂ) * (Real.pi : ℂ) by push_cast; ring,
        Complex.exp_add, cexp_I_mul_int_mul_pi]; ring

/-- Unalternated Lerch/cotangent exponential Fourier series on `(-2π, 0)`. -/
theorem tendsto_sum_div_add_mul_cexp_neg
    {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-2 * Real.pi) 0) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (1 : ℂ) / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * θ))
      atTop (𝓝 (Real.pi / Complex.sin (Real.pi * μ) *
        Complex.exp (-Complex.I * μ * (θ + Real.pi)))) := by
  simpa using tendsto_lerch_shift hμ (δ := Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    (fun n ↦ (1 : ℂ) / ((n : ℂ) + μ)) fun n ↦ by
      rw [show Complex.I * (n : ℂ) * (θ : ℂ) = Complex.I * (n : ℂ) * ((θ + Real.pi : ℝ) : ℂ) +
        (-Complex.I * (n : ℂ) * (Real.pi : ℂ)) by push_cast; ring,
        Complex.exp_add, cexp_neg_I_mul_int_mul_pi]; ring

end Fourier
end
