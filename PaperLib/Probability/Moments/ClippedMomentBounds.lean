module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.LinearTilt

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.InnerProduct

/-!
# Moment, Bias, and Variance Bounds for Radial Ball Clipping

Reusable probability-theoretic and analytic bounds for the radial ball-clipping operator
`InformationTheory.ballClip R` on normed spaces and real Hilbert spaces:

- Almost-everywhere strong measurability, `L^q` membership, and Bochner integrability of
  `ω ↦ ballClip R (X ω)` on finite measure spaces without requiring `[MeasurableSpace E]` or
  `[BorelSpace E]`, together with the `2 * R` uniform oscillation bound around the clipped
  expectation on probability spaces.
- Pointwise bias and second-moment power-tail bounds for `ballClip R` around an arbitrary center
  `x` with `‖x‖ ≤ R / 2`.
- Integrated bias bound `‖∫ ballClip R (X ω) ∂μ - x‖ ≤ 2 ^ (p - 1) * σ ^ p / R ^ (p - 1)` (and
  the standard `2 ^ p * σ ^ p / R ^ (p - 1)` corollary) in general normed spaces for `1 ≤ p`.
- Integrated mean squared error and centered variance bounds in real inner product spaces for
  `0 ≤ p ≤ 2`, covering both the sharp `(3 / 2) ^ (2 - p)` and `2 ^ (2 - p)` constants and the
  `18 * R ^ (2 - p) * σ ^ p` bound used in heavy-tailed stochastic optimization.
- Two-point `Bool` counterexamples showing tightness of the radius threshold `‖x‖ ≤ R / 2`
  against `‖x‖ ≤ R` and unbounded failure of both the bias and MSE bounds when `‖x‖` is
  unconstrained.

## Main declarations

- `MeasureTheory.aestronglyMeasurable_ballClip`, `MeasureTheory.memLp_ballClip`,
  `MeasureTheory.integrable_ballClip`, `MeasureTheory.norm_integral_ballClip_le`,
  `MeasureTheory.norm_ballClip_sub_expectation_le`: measurability, integrability, and `2 * R`
  uniform oscillation bound.
- `MeasureTheory.norm_ballClip_sub_self_le`, `MeasureTheory.norm_ballClip_sub_self_le_rpow`,
  `MeasureTheory.norm_ballClip_sub_sq_le_rpow`: pointwise clipping-error and MSE estimates.
- `MeasureTheory.norm_integral_ballClip_sub_le_sharp`,
  `MeasureTheory.norm_integral_ballClip_sub_le`: radial clipping bias bounds in normed spaces.
- `MeasureTheory.integral_norm_ballClip_sub_sq_le_sharp`,
  `MeasureTheory.integral_norm_ballClip_sub_sq_le`,
  `MeasureTheory.integral_norm_ballClip_sub_sq_le_eighteen`: uncentered clipped MSE bounds in real
  inner product spaces.
- `MeasureTheory.integral_norm_sub_sq_eq_integral_norm_sub_expectation_sq_add`,
  `MeasureTheory.integral_norm_sub_expectation_sq_le`,
  `MeasureTheory.integral_norm_ballClip_sub_expectation_sq_le_sharp`,
  `MeasureTheory.integral_norm_ballClip_sub_expectation_sq_le`,
  `MeasureTheory.integral_norm_ballClip_sub_expectation_sq_le_eighteen`: Hilbert-space
  bias–variance splitting and centered clipped variance bounds.
- `MeasureTheory.exists_bool_ballClip_radius_threshold_sharp`,
  `MeasureTheory.exists_bool_ballClip_unbounded_mean_counterexample`: two-point threshold
  counterexamples.

## References

* Abdurakhmon Sadiev, Peter Richtárik, Ilyas Fatkhullin, *Second-order Optimization under
  Heavy-Tailed Noise: Hessian Clipping and Sample Complexity Limits*, arXiv:2510.10690 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-! ### Measurability, integrability, and uniform oscillation bounds -/

section UniformOscillation

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Composition with radial ball clipping `InformationTheory.ballClip R` preserves
`AEStronglyMeasurable` for any `0 ≤ R`, without requiring a measurable-space structure on `E`. -/
theorem aestronglyMeasurable_ballClip {X : Ω → E} (hX : AEStronglyMeasurable X μ)
    {R : ℝ} (hR : 0 ≤ R) :
    AEStronglyMeasurable (fun ω ↦ InformationTheory.ballClip R (X ω)) μ :=
  (InformationTheory.continuous_ballClip hR).comp_aestronglyMeasurable hX

/-- On any finite measure space, `ω ↦ InformationTheory.ballClip R (X ω)` belongs to `L^q(μ)` for
every `q : ℝ≥0∞` whenever `0 ≤ R` and `X` is `AEStronglyMeasurable`. -/
theorem memLp_ballClip [IsFiniteMeasure μ] {X : Ω → E} (hX : AEStronglyMeasurable X μ)
    {R : ℝ} (hR : 0 ≤ R) (q : ℝ≥0∞) :
    MemLp (fun ω ↦ InformationTheory.ballClip R (X ω)) q μ :=
  MemLp.of_bound (aestronglyMeasurable_ballClip hX hR) R
    (ae_of_all μ fun ω ↦ InformationTheory.norm_ballClip_le hR (X ω))

/-- On any finite measure space, `ω ↦ InformationTheory.ballClip R (X ω)` is Bochner integrable
whenever `0 ≤ R` and `X` is `AEStronglyMeasurable`. -/
theorem integrable_ballClip [IsFiniteMeasure μ] {X : Ω → E} (hX : AEStronglyMeasurable X μ)
    {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun ω ↦ InformationTheory.ballClip R (X ω)) μ :=
  (memLp_ballClip hX hR 1).integrable le_rfl

/-- On a probability space, the Bochner integral of `InformationTheory.ballClip R (X ω)` has norm
at most `R` whenever `0 ≤ R` and `X` is `AEStronglyMeasurable`. -/
theorem norm_integral_ballClip_le [IsProbabilityMeasure μ] {X : Ω → E}
    (hX : AEStronglyMeasurable X μ) {R : ℝ} (hR : 0 ≤ R) :
    ‖∫ ω, InformationTheory.ballClip R (X ω) ∂μ‖ ≤ R := by
  calc
    ‖∫ ω, InformationTheory.ballClip R (X ω) ∂μ‖
        ≤ ∫ ω, ‖InformationTheory.ballClip R (X ω)‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, R ∂μ :=
          integral_mono (integrable_ballClip hX hR).norm (integrable_const R)
            fun ω ↦ InformationTheory.norm_ballClip_le hR (X ω)
    _ = R := by simp

/-- On a probability space, any radially clipped random vector lies within norm distance `2 * R`
of its expectation: `‖ballClip R (X ω) - ∫ ω', ballClip R (X ω') ∂μ‖ ≤ 2 * R`. -/
theorem norm_ballClip_sub_expectation_le [IsProbabilityMeasure μ] {X : Ω → E}
    (hX : AEStronglyMeasurable X μ) {R : ℝ} (hR : 0 ≤ R) (ω : Ω) :
    ‖InformationTheory.ballClip R (X ω) -
        ∫ ω', InformationTheory.ballClip R (X ω') ∂μ‖ ≤ 2 * R := by
  calc
    ‖InformationTheory.ballClip R (X ω) -
        ∫ ω', InformationTheory.ballClip R (X ω') ∂μ‖
        ≤ ‖InformationTheory.ballClip R (X ω)‖ +
            ‖∫ ω', InformationTheory.ballClip R (X ω') ∂μ‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add (InformationTheory.norm_ballClip_le hR (X ω))
          (norm_integral_ballClip_le hX hR)
    _ = 2 * R := by ring

end UniformOscillation

/-! ### Pointwise clipping-error and power-moment bounds -/

section Pointwise

private lemma norm_ballClip_sub_self_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {y : E} (hy : R < ‖y‖) :
    ‖InformationTheory.ballClip R y - y‖ = ‖y‖ - R := by
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy
  rw [InformationTheory.ballClip_of_lt_norm hy]
  have hsub : (R / ‖y‖) • y - y = (R / ‖y‖ - 1) • y := by rw [sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr ((div_le_one hy_pos).mpr hy.le)),
    neg_sub, one_sub_mul, div_mul_cancel₀ R hy_pos.ne']

/-- Pointwise radial clipping residual bound in any normed space: for `0 ≤ R` and `‖x‖ ≤ R`,
`‖InformationTheory.ballClip R y - y‖ ≤ ‖y - x‖`. -/
theorem norm_ballClip_sub_self_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {x : E} (hx : ‖x‖ ≤ R) (y : E) :
    ‖InformationTheory.ballClip R y - y‖ ≤ ‖y - x‖ := by
  by_cases hy : ‖y‖ ≤ R
  · rw [InformationTheory.ballClip_of_norm_le hy, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [norm_ballClip_sub_self_of_lt hR (not_le.mp hy)]
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
    linarith

/-- Pointwise `p`-th moment clipping residual bound in any normed space: when `0 < R`, `1 ≤ p`,
and `‖x‖ ≤ R / 2`, `‖ballClip R y - y‖ ≤ 2 ^ (p - 1) * ‖y - x‖ ^ p / R ^ (p - 1)`. -/
theorem norm_ballClip_sub_self_le_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R p : ℝ} (hR : 0 < R) (hp : 1 ≤ p) {x : E} (hx : ‖x‖ ≤ R / 2) (y : E) :
    ‖InformationTheory.ballClip R y - y‖ ≤ 2 ^ (p - 1) * ‖y - x‖ ^ p / R ^ (p - 1) := by
  by_cases hy : ‖y‖ ≤ R
  · rw [InformationTheory.ballClip_of_norm_le hy, sub_self, norm_zero]
    positivity
  · have hy_lt : R < ‖y‖ := not_le.mp hy
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
    have hgap : R / 2 < ‖y - x‖ := by linarith
    have hyx_pos : 0 < ‖y - x‖ := lt_trans (half_pos hR) hgap
    have hratio : 1 ≤ 2 * ‖y - x‖ / R := by
      rw [le_div_iff₀ hR]
      linarith
    have hrpow : 1 ≤ (2 * ‖y - x‖ / R) ^ (p - 1) :=
      Real.one_le_rpow hratio (sub_nonneg.mpr hp)
    have hlin : ‖y‖ - R ≤ ‖y - x‖ := by linarith
    have hmul : ‖y‖ - R ≤ ‖y - x‖ * (2 * ‖y - x‖ / R) ^ (p - 1) := by
      calc
        ‖y‖ - R ≤ ‖y - x‖ := hlin
        _ = ‖y - x‖ * 1 := (mul_one _).symm
        _ ≤ ‖y - x‖ * (2 * ‖y - x‖ / R) ^ (p - 1) :=
              mul_le_mul_of_nonneg_left hrpow hyx_pos.le
    rw [norm_ballClip_sub_self_of_lt hR.le hy_lt]
    refine hmul.trans_eq ?_
    rw [Real.div_rpow (by positivity) hR.le, Real.mul_rpow (by norm_num) hyx_pos.le]
    have hpow : ‖y - x‖ * ‖y - x‖ ^ (p - 1) = ‖y - x‖ ^ p := by
      nth_rw 1 [← Real.rpow_one ‖y - x‖]
      rw [← Real.rpow_add hyx_pos, add_sub_cancel]
    calc
      ‖y - x‖ * (2 ^ (p - 1) * ‖y - x‖ ^ (p - 1) / R ^ (p - 1))
          = 2 ^ (p - 1) * (‖y - x‖ * ‖y - x‖ ^ (p - 1)) / R ^ (p - 1) := by ring
      _ = 2 ^ (p - 1) * ‖y - x‖ ^ p / R ^ (p - 1) := by rw [hpow]

/-- Pointwise squared-distance bound in any real inner product space: when `0 ≤ R`, `0 ≤ p ≤ 2`,
and `‖x‖ ≤ R / 2`,
`‖ballClip R y - x‖ ^ 2 ≤ (3 / 2) ^ (2 - p) * R ^ (2 - p) * ‖y - x‖ ^ p`. -/
theorem norm_ballClip_sub_sq_le_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R p : ℝ} (hR : 0 ≤ R) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) {x : E} (hx : ‖x‖ ≤ R / 2) (y : E) :
    ‖InformationTheory.ballClip R y - x‖ ^ 2 ≤
      (3 / 2) ^ (2 - p) * R ^ (2 - p) * ‖y - x‖ ^ p := by
  set d : ℝ := ‖InformationTheory.ballClip R y - x‖
  by_cases hd : d = 0
  · rw [hd, sq, mul_zero]
    positivity
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    have hd_le_R : d ≤ (3 / 2) * R := by
      calc
        d ≤ ‖InformationTheory.ballClip R y‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ R + R / 2 := add_le_add (InformationTheory.norm_ballClip_le hR y) hx
        _ = (3 / 2) * R := by ring
    have hd_le_yx : d ≤ ‖y - x‖ :=
      InformationTheory.norm_ballClip_sub_le (hx.trans (half_le_self hR)) y
    have hsplit : d ^ 2 = d ^ (2 - p) * d ^ p := by
      have htwo : d ^ (2 : ℕ) = d ^ (2 : ℝ) := (Real.rpow_natCast d 2).symm
      rw [htwo, ← Real.rpow_add hd_pos, sub_add_cancel]
    have h1 : d ^ (2 - p) ≤ (3 / 2) ^ (2 - p) * R ^ (2 - p) := by
      calc
        d ^ (2 - p) ≤ ((3 / 2) * R) ^ (2 - p) :=
              Real.rpow_le_rpow hd_pos.le hd_le_R (sub_nonneg.mpr hp₂)
        _ = (3 / 2) ^ (2 - p) * R ^ (2 - p) := Real.mul_rpow (by norm_num) hR
    have h2 : d ^ p ≤ ‖y - x‖ ^ p := Real.rpow_le_rpow hd_pos.le hd_le_yx hp₀
    rw [hsplit]
    calc
      d ^ (2 - p) * d ^ p
          ≤ ((3 / 2) ^ (2 - p) * R ^ (2 - p)) * ‖y - x‖ ^ p :=
            mul_le_mul h1 h2 (Real.rpow_nonneg hd_pos.le p) (by positivity)
      _ = (3 / 2) ^ (2 - p) * R ^ (2 - p) * ‖y - x‖ ^ p := by ring

end Pointwise

/-! ### Integrated bias, MSE, and centered variance bounds -/

section IntegratedBounds

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Sharp bias bound for radial ball clipping on any finite measure space and normed space:
if `∫ ω, X ω ∂μ = x`, `‖x‖ ≤ R / 2`, `0 < R`, `1 ≤ p`, and `∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p`,
then `‖∫ ω, ballClip R (X ω) ∂μ - x‖ ≤ 2 ^ (p - 1) * σ ^ p / R ^ (p - 1)`. -/
theorem norm_integral_ballClip_sub_le_sharp [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Ω → E} (hX_int : Integrable X μ) {x : E} (hx : ∫ ω, X ω ∂μ = x)
    {R σ p : ℝ} (hR : 0 < R) (hp₁ : 1 ≤ p) (hx_norm : ‖x‖ ≤ R / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ‖∫ ω, InformationTheory.ballClip R (X ω) ∂μ - x‖ ≤
      2 ^ (p - 1) * σ ^ p / R ^ (p - 1) := by
  have hclip_int : Integrable (fun ω ↦ InformationTheory.ballClip R (X ω)) μ :=
    integrable_ballClip hX_int.aestronglyMeasurable hR.le
  rw [← hx, ← integral_sub hclip_int hX_int]
  calc
    ‖∫ ω, (InformationTheory.ballClip R (X ω) - X ω) ∂μ‖
        ≤ ∫ ω, ‖InformationTheory.ballClip R (X ω) - X ω‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (2 ^ (p - 1) / R ^ (p - 1)) * ‖X ω - x‖ ^ p ∂μ :=
          integral_mono (hclip_int.sub hX_int).norm (hint_p.const_mul _) fun ω ↦ by
            simpa [mul_div_assoc, mul_comm, mul_left_comm] using
              norm_ballClip_sub_self_le_rpow hR hp₁ hx_norm (X ω)
    _ = (2 ^ (p - 1) / R ^ (p - 1)) * ∫ ω, ‖X ω - x‖ ^ p ∂μ := integral_const_mul _ _
    _ ≤ (2 ^ (p - 1) / R ^ (p - 1)) * σ ^ p :=
          mul_le_mul_of_nonneg_left h_moment (by positivity)
    _ = 2 ^ (p - 1) * σ ^ p / R ^ (p - 1) := by ring

/-- Radial ball-clipping bias bound with standard constant `2 ^ p` (Sadiev et al. 2023,
Lemma 5.1): `‖∫ ω, ballClip R (X ω) ∂μ - x‖ ≤ 2 ^ p * σ ^ p / R ^ (p - 1)`. -/
theorem norm_integral_ballClip_sub_le [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Ω → E} (hX_int : Integrable X μ) {x : E} (hx : ∫ ω, X ω ∂μ = x)
    {R σ p : ℝ} (hR : 0 < R) (hp₁ : 1 ≤ p) (hx_norm : ‖x‖ ≤ R / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ‖∫ ω, InformationTheory.ballClip R (X ω) ∂μ - x‖ ≤
      2 ^ p * σ ^ p / R ^ (p - 1) := by
  have hsharp := norm_integral_ballClip_sub_le_sharp hX_int hx hR hp₁ hx_norm hint_p h_moment
  have hσp_nn : 0 ≤ σ ^ p :=
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p).trans h_moment
  have hpow : (2 : ℝ) ^ (p - 1) ≤ 2 ^ p :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine hsharp.trans ?_
  gcongr

/-- Sharp uncentered MSE bound for radial ball clipping in a real inner product space:
when `0 ≤ R`, `0 ≤ p ≤ 2`, `‖x‖ ≤ R / 2`, and `∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p`,
`∫ ω, ‖ballClip R (X ω) - x‖ ^ 2 ∂μ ≤ (3 / 2) ^ (2 - p) * R ^ (2 - p) * σ ^ p`. -/
theorem integral_norm_ballClip_sub_sq_le_sharp [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) {x : E}
    {R σ p : ℝ} (hR : 0 ≤ R) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) (hx_norm : ‖x‖ ≤ R / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖InformationTheory.ballClip R (X ω) - x‖ ^ 2 ∂μ ≤
      (3 / 2) ^ (2 - p) * R ^ (2 - p) * σ ^ p := by
  have hsq_int : Integrable (fun ω ↦ ‖InformationTheory.ballClip R (X ω) - x‖ ^ 2) μ :=
    ((memLp_ballClip hX hR 2).sub (memLp_const x)).integrable_norm_pow two_ne_zero
  calc
    ∫ ω, ‖InformationTheory.ballClip R (X ω) - x‖ ^ 2 ∂μ
        ≤ ∫ ω, ((3 / 2) ^ (2 - p) * R ^ (2 - p)) * ‖X ω - x‖ ^ p ∂μ :=
          integral_mono hsq_int (hint_p.const_mul _) fun ω ↦ by
            simpa [mul_assoc] using norm_ballClip_sub_sq_le_rpow hR hp₀ hp₂ hx_norm (X ω)
    _ = ((3 / 2) ^ (2 - p) * R ^ (2 - p)) * ∫ ω, ‖X ω - x‖ ^ p ∂μ := integral_const_mul _ _
    _ ≤ ((3 / 2) ^ (2 - p) * R ^ (2 - p)) * σ ^ p :=
          mul_le_mul_of_nonneg_left h_moment (by positivity)
    _ = (3 / 2) ^ (2 - p) * R ^ (2 - p) * σ ^ p := by ring

/-- Uncentered MSE bound for radial ball clipping with constant `2 ^ (2 - p)` in a real inner
product space: `∫ ω, ‖ballClip R (X ω) - x‖ ^ 2 ∂μ ≤ 2 ^ (2 - p) * R ^ (2 - p) * σ ^ p`. -/
theorem integral_norm_ballClip_sub_sq_le [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) {x : E}
    {R σ p : ℝ} (hR : 0 ≤ R) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) (hx_norm : ‖x‖ ≤ R / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖InformationTheory.ballClip R (X ω) - x‖ ^ 2 ∂μ ≤
      2 ^ (2 - p) * R ^ (2 - p) * σ ^ p := by
  have hsharp := integral_norm_ballClip_sub_sq_le_sharp hX hR hp₀ hp₂ hx_norm hint_p h_moment
  have hσp_nn : 0 ≤ σ ^ p :=
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p).trans h_moment
  have hpow : (3 / 2 : ℝ) ^ (2 - p) ≤ 2 ^ (2 - p) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (sub_nonneg.mpr hp₂)
  refine hsharp.trans ?_
  gcongr

/-- Uncentered MSE bound for radial ball clipping with constant `18` (Sadiev et al. 2023,
Lemma 5.1): `∫ ω, ‖ballClip R (X ω) - x‖ ^ 2 ∂μ ≤ 18 * R ^ (2 - p) * σ ^ p`. -/
theorem integral_norm_ballClip_sub_sq_le_eighteen [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) {x : E}
    {R σ p : ℝ} (hR : 0 ≤ R) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) (hx_norm : ‖x‖ ≤ R / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖InformationTheory.ballClip R (X ω) - x‖ ^ 2 ∂μ ≤
      18 * R ^ (2 - p) * σ ^ p := by
  have hsharp := integral_norm_ballClip_sub_sq_le_sharp hX hR hp₀ hp₂ hx_norm hint_p h_moment
  have hσp_nn : 0 ≤ σ ^ p :=
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p).trans h_moment
  have hc : (3 / 2 : ℝ) ^ (2 - p) ≤ 18 := by
    calc
      (3 / 2 : ℝ) ^ (2 - p) ≤ (3 / 2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 9 / 4 := by norm_num
      _ ≤ 18 := by norm_num
  refine hsharp.trans ?_
  gcongr

/-- Orthogonal bias–variance splitting on a probability space with values in a real Hilbert space:
for `Y ∈ L²(μ)` and any deterministic `x : E`,
`∫ ω, ‖Y ω - x‖ ^ 2 ∂μ = ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ + ‖∫ ω', Y ω' ∂μ - x‖ ^ 2`. -/
theorem integral_norm_sub_sq_eq_integral_norm_sub_expectation_sq_add
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : Ω → E} (hY : MemLp Y 2 μ) (x : E) :
    ∫ ω, ‖Y ω - x‖ ^ 2 ∂μ =
      ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ + ‖∫ ω', Y ω' ∂μ - x‖ ^ 2 := by
  have hsplit := TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
    (s := Set.univ) (measure_ne_top μ Set.univ) (hY.integrable one_le_two).integrableOn
    ((hY.sub (memLp_const x)).integrable_norm_pow two_ne_zero).integrableOn
  simpa [Measure.restrict_univ, average_eq_integral] using hsplit

/-- In a real Hilbert space on a probability space, the expectation minimizes squared `L²`
distance: `∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ ≤ ∫ ω, ‖Y ω - x‖ ^ 2 ∂μ` for every
`Y ∈ L²(μ)` and `x : E`. -/
theorem integral_norm_sub_expectation_sq_le [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : Ω → E} (hY : MemLp Y 2 μ) (x : E) :
    ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ ≤ ∫ ω, ‖Y ω - x‖ ^ 2 ∂μ := by
  rw [integral_norm_sub_sq_eq_integral_norm_sub_expectation_sq_add hY x]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Sharp centered variance bound for radial ball clipping in a real Hilbert space:
`∫ ω, ‖ballClip R (X ω) - ∫ ω', ballClip R (X ω') ∂μ‖ ^ 2 ∂μ ≤`
`(3 / 2) ^ (2 - p) * R ^ (2 - p) * σ ^ p`. -/
theorem integral_norm_ballClip_sub_expectation_sq_le_sharp [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) {x : E}
    {R σ p : ℝ} (hR : 0 ≤ R) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) (hx_norm : ‖x‖ ≤ R / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖InformationTheory.ballClip R (X ω) -
        ∫ ω', InformationTheory.ballClip R (X ω') ∂μ‖ ^ 2 ∂μ ≤
      (3 / 2) ^ (2 - p) * R ^ (2 - p) * σ ^ p :=
  (integral_norm_sub_expectation_sq_le (memLp_ballClip hX hR 2) x).trans
    (integral_norm_ballClip_sub_sq_le_sharp hX hR hp₀ hp₂ hx_norm hint_p h_moment)

/-- Centered variance bound for radial ball clipping with constant `2 ^ (2 - p)` in a real
Hilbert space. -/
theorem integral_norm_ballClip_sub_expectation_sq_le [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) {x : E}
    {R σ p : ℝ} (hR : 0 ≤ R) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) (hx_norm : ‖x‖ ≤ R / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖InformationTheory.ballClip R (X ω) -
        ∫ ω', InformationTheory.ballClip R (X ω') ∂μ‖ ^ 2 ∂μ ≤
      2 ^ (2 - p) * R ^ (2 - p) * σ ^ p :=
  (integral_norm_sub_expectation_sq_le (memLp_ballClip hX hR 2) x).trans
    (integral_norm_ballClip_sub_sq_le hX hR hp₀ hp₂ hx_norm hint_p h_moment)

/-- Centered variance bound for radial ball clipping with constant `18` in a real Hilbert space
(Sadiev et al. 2023, Lemma 5.1). -/
theorem integral_norm_ballClip_sub_expectation_sq_le_eighteen [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) {x : E}
    {R σ p : ℝ} (hR : 0 ≤ R) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) (hx_norm : ‖x‖ ≤ R / 2)
    (hint_p : Integrable (fun ω ↦ ‖X ω - x‖ ^ p) μ)
    (h_moment : ∫ ω, ‖X ω - x‖ ^ p ∂μ ≤ σ ^ p) :
    ∫ ω, ‖InformationTheory.ballClip R (X ω) -
        ∫ ω', InformationTheory.ballClip R (X ω') ∂μ‖ ^ 2 ∂μ ≤
      18 * R ^ (2 - p) * σ ^ p :=
  (integral_norm_sub_expectation_sq_le (memLp_ballClip hX hR 2) x).trans
    (integral_norm_ballClip_sub_sq_le_eighteen hX hR hp₀ hp₂ hx_norm hint_p h_moment)

end IntegratedBounds

/-! ### Radius-threshold counterexamples -/

section Counterexamples

private def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp [uniformBoolMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_uniformBoolMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂uniformBoolMeasure = (g true + g false) / 2 := by
  have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  rw [uniformBoolMeasure, integral_add_measure .of_finite .of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  ring

private lemma ballClip_real_of_pos {R y : ℝ} (hR : 0 < R) (hy : R < y) :
    InformationTheory.ballClip R y = R := by
  have hnorm : R < ‖y‖ := by
    rw [Real.norm_eq_abs, abs_of_pos (lt_trans hR hy)]
    exact hy
  rw [InformationTheory.ballClip_of_lt_norm hnorm, Real.norm_eq_abs,
    abs_of_pos (lt_trans hR hy), smul_eq_mul, div_mul_cancel₀ R (lt_trans hR hy).ne']

/-- Tightness of the radius condition `‖x‖ ≤ R / 2`: relaxing it merely to `‖x‖ ≤ R` breaks
the bias bound `2 ^ p * σ ^ p / R ^ (p - 1)` on the uniform two-point space `Bool`. -/
theorem exists_bool_ballClip_radius_threshold_sharp :
    ∃ (μ : Measure Bool) (X : Bool → ℝ) (x R σ p : ℝ),
      IsProbabilityMeasure μ ∧ Integrable X μ ∧ ∫ b, X b ∂μ = x ∧
      0 < R ∧ 1 ≤ p ∧ p ≤ 2 ∧ 0 < σ ∧ ‖x‖ = R ∧
      ∫ b, ‖X b - x‖ ^ p ∂μ = σ ^ p ∧
      2 ^ p * σ ^ p / R ^ (p - 1) <
        ‖∫ b, InformationTheory.ballClip R (X b) ∂μ - x‖ := by
  have _ : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let X : Bool → ℝ := fun b ↦ if b then (17 / 16 : ℝ) else 15 / 16
  have hx : ∫ b, X b ∂uniformBoolMeasure = 1 := by
    rw [integral_uniformBoolMeasure]
    norm_num [X]
  have hclip_t : InformationTheory.ballClip 1 (X true) = 1 :=
    ballClip_real_of_pos (by norm_num) (by norm_num [X])
  have hclip_f : InformationTheory.ballClip 1 (X false) = 15 / 16 :=
    InformationTheory.ballClip_of_norm_le (by norm_num [X])
  have hclip_mean :
      ∫ b, InformationTheory.ballClip 1 (X b) ∂uniformBoolMeasure = 31 / 32 := by
    rw [integral_uniformBoolMeasure, hclip_t, hclip_f]
    norm_num
  have hmom : ∫ b, ‖X b - 1‖ ^ (2 : ℝ) ∂uniformBoolMeasure = (1 / 16 : ℝ) ^ (2 : ℝ) := by
    rw [integral_uniformBoolMeasure]
    norm_num [X]
  refine ⟨uniformBoolMeasure, X, 1, 1, 1 / 16, 2, isProbabilityMeasure_uniformBoolMeasure,
    .of_finite, hx, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hmom, ?_⟩
  rw [hclip_mean]
  norm_num

/-- Necessity of a bounded mean `‖x‖ ≤ R / 2`: for any constant `C : ℝ`, there exists a
non-constant two-point distribution on `Bool` with unit second moment `σ = 1`, `p = 2`, and
`R = 1` violating both the bias bound `C * σ ^ p / R ^ (p - 1)` and the MSE bound
`C * R ^ (2 - p) * σ ^ p`. -/
theorem exists_bool_ballClip_unbounded_mean_counterexample (C : ℝ) :
    ∃ (μ : Measure Bool) (X : Bool → ℝ) (x R σ p : ℝ),
      IsProbabilityMeasure μ ∧ Integrable X μ ∧ ∫ b, X b ∂μ = x ∧
      0 < R ∧ 1 ≤ p ∧ p ≤ 2 ∧ 0 < σ ∧ X true ≠ X false ∧
      ∫ b, ‖X b - x‖ ^ p ∂μ = σ ^ p ∧
      C * σ ^ p / R ^ (p - 1) <
        ‖∫ b, InformationTheory.ballClip R (X b) ∂μ - x‖ ∧
      C * R ^ (2 - p) * σ ^ p <
        ∫ b, ‖InformationTheory.ballClip R (X b) - x‖ ^ 2 ∂μ := by
  have _ : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  set M : ℝ := max C 0 + 3
  let X : Bool → ℝ := fun b ↦ if b then M + 1 else M - 1
  have hC_lt : C < M - 1 := by
    have hle : C ≤ max C 0 := le_max_left C 0
    linarith
  have hM_ge : 3 ≤ M := by
    have hle : 0 ≤ max C 0 := le_max_right C 0
    linarith
  have hx : ∫ b, X b ∂uniformBoolMeasure = M := by
    rw [integral_uniformBoolMeasure]
    dsimp [X]
    ring
  have hclip_t : InformationTheory.ballClip 1 (X true) = 1 :=
    ballClip_real_of_pos (by norm_num) (by dsimp [X]; linarith)
  have hclip_f : InformationTheory.ballClip 1 (X false) = 1 :=
    ballClip_real_of_pos (by norm_num) (by dsimp [X]; linarith)
  have hclip_mean : ∫ b, InformationTheory.ballClip 1 (X b) ∂uniformBoolMeasure = 1 := by
    rw [integral_uniformBoolMeasure, hclip_t, hclip_f]
    norm_num
  have hmom : ∫ b, ‖X b - M‖ ^ (2 : ℝ) ∂uniformBoolMeasure = (1 : ℝ) ^ (2 : ℝ) := by
    rw [integral_uniformBoolMeasure]
    have h1 : ‖X true - M‖ = 1 := by simp [X]
    have h2 : ‖X false - M‖ = 1 := by simp [X]
    rw [h1, h2]
    norm_num
  have hbias : ‖∫ b, InformationTheory.ballClip 1 (X b) ∂uniformBoolMeasure - M‖ = M - 1 := by
    rw [hclip_mean, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
  have hmse :
      ∫ b, ‖InformationTheory.ballClip 1 (X b) - M‖ ^ 2 ∂uniformBoolMeasure = (M - 1) ^ 2 := by
    rw [integral_uniformBoolMeasure, hclip_t, hclip_f, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨uniformBoolMeasure, X, M, 1, 1, 2, isProbabilityMeasure_uniformBoolMeasure,
    .of_finite, hx, by norm_num, by norm_num, by norm_num, by norm_num,
    by dsimp [X]; linarith, hmom, ?_, ?_⟩
  · rw [hbias]
    simpa using hC_lt
  · rw [hmse]
    have hsq : M - 1 < (M - 1) ^ 2 := by nlinarith
    simpa using hC_lt.trans hsq

end Counterexamples

end MeasureTheory
