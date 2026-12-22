module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# One-Sided Laplace Transform, Forward Convolution, and Lerch Uniqueness

This module defines the one-sided Laplace transform `MeasureTheory.laplaceTransform` on `(0, ∞)`
for Banach-space-valued functions, the measure Laplace transform
`MeasureTheory.measureLaplaceTransform` on `[0, ∞)`, and the complex Laplace transform
`MeasureTheory.laplaceTransformℂ`, reusing `MeasureTheory.posConvolution` for causal convolution.

## Main declarations

* `MeasureTheory.laplaceTransform`: one-sided real Laplace transform
  `∫ x in Ioi 0, Real.exp (-(w * x)) • f x`.
* `MeasureTheory.laplaceTransform_add`, `MeasureTheory.laplaceTransform_smul`,
  `MeasureTheory.laplaceTransform_comp_mul_pos`: linearity and positive scaling.
* `MeasureTheory.hasDerivAt_laplaceTransform`: differentiation with respect to the transform
  parameter `w`.
* `MeasureTheory.laplaceTransform_deriv`, `MeasureTheory.laplaceTransform_deriv_mul_id`:
  integration by parts for `f'` and `(x • f x)'` on `[0, ∞)`.
* `MeasureTheory.integrableOn_posConvolution_exp_neg_mul`,
  `MeasureTheory.laplaceTransform_posConvolution`,
  `MeasureTheory.laplaceTransform_posConvolution_mul`: forward convolution theorem on `(0, ∞)`.
* `MeasureTheory.laplaceTransform_exp_neg`, `MeasureTheory.laplaceTransform_rpow_mul_exp_neg`,
  `MeasureTheory.laplaceTransform_gammaPDFReal`, `MeasureTheory.laplaceTransform_gammaPDFReal_nat`,
  `MeasureTheory.laplaceTransform_pow_mul_exp_neg`:
  Laplace transforms of exponentials, power-exponentials, and Gamma densities.
* `MeasureTheory.eqOn_zero_of_laplaceTransform_eq_zero`,
  `MeasureTheory.laplaceTransform_injective_of_continuousOn`: Lerch uniqueness for continuous
  functions on `[0, ∞)` via Stone–Weierstrass polynomial approximation on `[0, 1]`.
* `MeasureTheory.measureLaplaceTransform`, `MeasureTheory.measureLaplaceTransform_dirac`,
  `MeasureTheory.measureLaplaceTransform_withDensity`: measure Laplace transform and Dirac/density
  identities.
* `MeasureTheory.laplaceTransformℂ`, `MeasureTheory.laplaceTransformℂ_ofReal`,
  `MeasureTheory.hasDerivAt_laplaceTransformℂ`, `MeasureTheory.laplaceTransformℂ_gammaPDFReal`,
  `MeasureTheory.laplaceTransformℂ_gammaPDFReal_nat`,
  `MeasureTheory.laplaceTransformℂ_eq_fourier_indicator`:
  complex Laplace transform, analytic differentiation, Gamma density transform, and imaginary-axis
  restriction to the Fourier transform.

## References

* Olga S. Rozanova, *On the solution of the Kolmogorov-Feller equation arising in the model of
  biological evolution*, arXiv:2305.16010 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal FourierTransform

namespace MeasureTheory

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-sided real Laplace transform of `f : ℝ → E` at parameter `w : ℝ`. -/
def laplaceTransform (f : ℝ → E) (w : ℝ) : E :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-(w * x)) • f x

theorem laplaceTransform_def (f : ℝ → E) (w : ℝ) :
    laplaceTransform f w = ∫ x in Ioi (0 : ℝ), Real.exp (-(w * x)) • f x := by
  rw [laplaceTransform]

lemma laplaceTransform_congr {f g : ℝ → E} {w : ℝ} (h : EqOn f g (Ioi 0)) :
    laplaceTransform f w = laplaceTransform g w := by
  rw [laplaceTransform_def, laplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  simp only [h hx]

lemma laplaceTransform_congr_ae {f g : ℝ → E} {w : ℝ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) :
    laplaceTransform f w = laplaceTransform g w := by
  rw [laplaceTransform_def, laplaceTransform_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp only [hx]

@[simp]
lemma laplaceTransform_zero (w : ℝ) : laplaceTransform (fun _ : ℝ ↦ (0 : E)) w = 0 := by
  simp [laplaceTransform_def]

/-- Linearity of the one-sided Laplace transform under addition. -/
theorem laplaceTransform_add {f g : ℝ → E} {w : ℝ}
    (hf : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • f x) (Ioi 0))
    (hg : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • g x) (Ioi 0)) :
    laplaceTransform (f + g) w = laplaceTransform f w + laplaceTransform g w := by
  simp only [laplaceTransform_def, Pi.add_apply, smul_add]
  exact integral_add hf hg

lemma laplaceTransform_sub {f g : ℝ → E} {w : ℝ}
    (hf : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • f x) (Ioi 0))
    (hg : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • g x) (Ioi 0)) :
    laplaceTransform (f - g) w = laplaceTransform f w - laplaceTransform g w := by
  simp only [laplaceTransform_def, Pi.sub_apply, smul_sub]
  exact integral_sub hf hg

/-- Scalar homogeneity of the one-sided Laplace transform. -/
theorem laplaceTransform_smul {f : ℝ → E} (c : ℝ) (w : ℝ) :
    laplaceTransform (fun x ↦ c • f x) w = c • laplaceTransform f w := by
  simp only [laplaceTransform_def, smul_comm (Real.exp (-(w * _))) c]
  exact integral_smul c _

/-- Positive dilation rule `ℒ{f(c ·)}(w) = c⁻¹ ℒ{f}(w / c)` for `c > 0`. -/
theorem laplaceTransform_comp_mul_pos {f : ℝ → E} {c : ℝ} (hc : 0 < c) (w : ℝ) :
    laplaceTransform (fun x ↦ f (c * x)) w = c⁻¹ • laplaceTransform f (w / c) := by
  simp only [laplaceTransform_def]
  have hrew : (fun x ↦ Real.exp (-(w * x)) • f (c * x)) =
      fun x ↦ Real.exp (-((w / c) * (c * x))) • f (c * x) := by
    ext x
    congr 2
    field_simp [hc.ne']
  rw [hrew, integral_comp_mul_left_Ioi (fun y ↦ Real.exp (-((w / c) * y)) • f y) 0 hc,
    mul_zero]

lemma integrableOn_exp_neg_mul_of_le {f : ℝ → E} {w₀ w : ℝ} (hw : w₀ ≤ w)
    (hf : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) • f x) (Ioi 0)) :
    IntegrableOn (fun x ↦ Real.exp (-(w * x)) • f x) (Ioi 0) := by
  refine Integrable.mono hf ?_ ?_
  · have hm := hf.aestronglyMeasurable
    have hcont : Continuous fun x : ℝ ↦ Real.exp (-((w - w₀) * x)) := by fun_prop
    have heq : (fun x ↦ Real.exp (-(w * x)) • f x) =
        fun x ↦ Real.exp (-((w - w₀) * x)) • (Real.exp (-(w₀ * x)) • f x) := by
      ext x
      rw [smul_smul, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact hcont.aestronglyMeasurable.smul hm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (by nlinarith)

lemma integrableOn_mul_pow_exp_neg_mul_of_lt {f : ℝ → E} {w₀ w : ℝ} (hw : w₀ < w) (n : ℕ)
    (hf : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) • f x) (Ioi 0)) :
    IntegrableOn (fun x ↦ x ^ n • (Real.exp (-(w * x)) • f x)) (Ioi 0) := by
  have hδ : 0 < w - w₀ := sub_pos.mpr hw
  obtain ⟨C, hC_pos, hC⟩ : ∃ C > 0, ∀ x ≥ (0 : ℝ), x ^ n * Real.exp (-((w - w₀) * x)) ≤ C := by
    have hpow : ∀ y ≥ (0 : ℝ), y ^ n ≤ (Nat.factorial n : ℝ) * Real.exp y := by
      intro y hy
      have hterm := Real.sum_le_exp_of_nonneg hy (n + 1)
      have hle : y ^ n / (Nat.factorial n : ℝ) ≤
          ∑ k ∈ Finset.range (n + 1), y ^ k / (Nat.factorial k : ℝ) :=
        Finset.single_le_sum (fun k _ ↦ div_nonneg (pow_nonneg hy k) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_self n))
      have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      calc
        y ^ n = (Nat.factorial n : ℝ) * (y ^ n / (Nat.factorial n : ℝ)) := by
          field_simp [hfac.ne']
        _ ≤ (Nat.factorial n : ℝ) * Real.exp y :=
          mul_le_mul_of_nonneg_left (hle.trans hterm) hfac.le
    refine ⟨(Nat.factorial n : ℝ) / (w - w₀) ^ n,
      div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hδ n), fun x hx ↦ ?_⟩
    have h1 := hpow ((w - w₀) * x) (mul_nonneg hδ.le hx)
    rw [mul_pow] at h1
    have h2 : (w - w₀) ^ n * (x ^ n * Real.exp (-((w - w₀) * x))) ≤ (Nat.factorial n : ℝ) := by
      calc
        (w - w₀) ^ n * (x ^ n * Real.exp (-((w - w₀) * x)))
            = ((w - w₀) ^ n * x ^ n) * Real.exp (-((w - w₀) * x)) := by ring
        _ ≤ ((Nat.factorial n : ℝ) * Real.exp ((w - w₀) * x)) *
            Real.exp (-((w - w₀) * x)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (Nat.factorial n : ℝ) *
            (Real.exp ((w - w₀) * x) * Real.exp (-((w - w₀) * x))) := by ring
        _ = (Nat.factorial n : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    exact (le_div_iff₀' (pow_pos hδ n)).mpr h2
  refine Integrable.mono' (hf.norm.const_mul C) ?_ ?_
  · have hm := hf.aestronglyMeasurable
    have hcont : Continuous fun x : ℝ ↦ x ^ n * Real.exp (-((w - w₀) * x)) := by fun_prop
    have heq : (fun x ↦ x ^ n • (Real.exp (-(w * x)) • f x)) =
        fun x ↦ (x ^ n * Real.exp (-((w - w₀) * x))) • (Real.exp (-(w₀ * x)) • f x) := by
      ext x
      rw [smul_smul, smul_smul]
      congr 1
      calc
        x ^ n * Real.exp (-(w * x))
            = x ^ n * (Real.exp (-((w - w₀) * x)) * Real.exp (-(w₀ * x))) := by
          rw [← Real.exp_add]; congr 2; ring
        _ = x ^ n * Real.exp (-((w - w₀) * x)) * Real.exp (-(w₀ * x)) := by ring
    rw [heq]
    exact hcont.aestronglyMeasurable.smul hm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := hx.le
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hx0 n),
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hmul : x ^ n * (Real.exp (-(w * x)) * ‖f x‖) =
        (x ^ n * Real.exp (-((w - w₀) * x))) * (Real.exp (-(w₀ * x)) * ‖f x‖) := by
      calc
        x ^ n * (Real.exp (-(w * x)) * ‖f x‖)
            = x ^ n * (Real.exp (-((w - w₀) * x)) * Real.exp (-(w₀ * x)) * ‖f x‖) := by
          rw [← Real.exp_add]; congr 3; ring
        _ = (x ^ n * Real.exp (-((w - w₀) * x))) * (Real.exp (-(w₀ * x)) * ‖f x‖) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (hC x hx0)
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- Differentiation of the Laplace transform with respect to `w` inside the half-line `(w₀, ∞)`. -/
theorem hasDerivAt_laplaceTransform {f : ℝ → E} {w₀ w : ℝ} (hw : w₀ < w)
    (hf : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) • f x) (Ioi 0)) :
    HasDerivAt (laplaceTransform f) (-laplaceTransform (fun x ↦ x • f x) w) w := by
  set w₁ := (w₀ + w) / 2
  have hw₀₁ : w₀ < w₁ := by dsimp [w₁]; linarith
  have hw₁w : w₁ < w := by dsimp [w₁]; linarith
  set δ := (w - w₁) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set s := Metric.ball w δ
  have hs : s ∈ 𝓝 w := Metric.ball_mem_nhds w hδ
  let F : ℝ → ℝ → E := fun u x ↦ Real.exp (-(u * x)) • f x
  let F' : ℝ → ℝ → E := fun u x ↦ (-(x * Real.exp (-(u * x)))) • f x
  let bound : ℝ → ℝ := fun x ↦ x * Real.exp (-(w₁ * x)) * ‖f x‖
  have hF_meas : ∀ᶠ u in 𝓝 w, AEStronglyMeasurable (F u) (volume.restrict (Ioi 0)) := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have heq : F u = fun x ↦ Real.exp (-((u - w₀) * x)) • (Real.exp (-(w₀ * x)) • f x) := by
      ext x; dsimp [F]; rw [smul_smul, ← Real.exp_add]; congr 2; ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.aestronglyMeasurable
  have hF_int : Integrable (F w) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_mul_of_le hw.le hf
  have hF'_meas : AEStronglyMeasurable (F' w) (volume.restrict (Ioi 0)) := by
    have heq : F' w = fun x ↦ (-x) • (Real.exp (-(w * x)) • f x) := by
      ext x
      dsimp [F']
      rw [smul_smul, neg_mul]
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hF_int.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ u ∈ s, ‖F' u x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
    have hx0 : 0 ≤ x := (hx : 0 < x).le
    have hu_ge : w₁ ≤ u := by
      have hdist : |u - w| < δ := by simpa [s, Metric.mem_ball, Real.dist_eq] using hu
      have h1 := (abs_lt.mp hdist).1
      dsimp [δ] at h1
      linarith
    dsimp [F', bound]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hx0 (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx0
  have h_bound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have h1 := (integrableOn_mul_pow_exp_neg_mul_of_lt hw₀₁ 1 hf).norm
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (hx : 0 < x).le
    simp only [bound, pow_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx0,
      abs_of_nonneg (Real.exp_pos _).le, mul_assoc]
  have h_diff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ u ∈ s, HasDerivAt (F · x) (F' u x) u := by
    filter_upwards with x u _
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u * x))) (-(x * Real.exp (-(u * x)))) u := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -(u * x)) (-x) u := by
        have hlin := (hasDerivAt_id u).mul_const x
        simp only [id_eq, one_mul] at hlin
        exact hlin.neg
      simpa [mul_comm] using h1.exp
    simpa [F, F'] using hd.smul_const (f x)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound h_bound_int h_diff).2
  have heq_int : ∫ x in Ioi (0 : ℝ), F' w x = -laplaceTransform (fun x ↦ x • f x) w := by
    have hfun : (fun x ↦ F' w x) = fun x ↦ -(Real.exp (-(w * x)) • (x • f x)) := by
      ext x
      dsimp [F']
      rw [smul_smul, neg_smul, mul_comm]
    simp only [hfun, integral_neg, laplaceTransform_def]
  have hlhs : (fun u ↦ ∫ x in Ioi (0 : ℝ), F u x) = laplaceTransform f := by
    ext u
    rw [laplaceTransform_def]
  rw [heq_int, hlhs] at hres
  exact hres

/-- Laplace transform of a derivative: `ℒ{f'}(w) = w • ℒ{f}(w) - f 0`. -/
theorem laplaceTransform_deriv {f f' : ℝ → E} {w : ℝ} [CompleteSpace E]
    (hcont : ContinuousWithinAt f (Ici 0) 0)
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hf : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • f x) (Ioi 0))
    (hf' : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • f' x) (Ioi 0))
    (htop : Tendsto (fun x ↦ Real.exp (-(w * x)) • f x) atTop (𝓝 0)) :
    laplaceTransform f' w = w • laplaceTransform f w - f 0 := by
  let g : ℝ → E := fun x ↦ Real.exp (-(w * x)) • f x
  let g' : ℝ → E := fun x ↦ Real.exp (-(w * x)) • f' x - (w * Real.exp (-(w * x))) • f x
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    have he : ContinuousWithinAt (fun x : ℝ ↦ Real.exp (-(w * x))) (Ici 0) 0 := by fun_prop
    exact he.smul hcont
  have hg_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-(w * t))) (-w * Real.exp (-(w * x))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(w * t)) (-w) x := by
        have hlin := (hasDerivAt_id x).const_mul w
        simp only [id_eq, mul_one] at hlin
        exact hlin.neg
      simpa [mul_comm] using h1.exp
    have hsm := he.smul (hderiv x hx)
    convert hsm using 1
    dsimp [g']
    rw [neg_mul, neg_smul, sub_eq_add_neg, add_comm]
  have hg'_int : IntegrableOn g' (Ioi 0) := by
    have h2 : IntegrableOn (fun x ↦ (w * Real.exp (-(w * x))) • f x) (Ioi 0) := by
      have heq : (fun x ↦ (w * Real.exp (-(w * x))) • f x) =
          fun x ↦ w • (Real.exp (-(w * x)) • f x) := by
        ext x; rw [smul_smul]
      rw [heq]
      exact hf.smul w
    exact hf'.sub h2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int htop
  have hg0 : g 0 = f 0 := by simp [g]
  rw [hg0, zero_sub] at hftc
  have hint_sub : ∫ x in Ioi (0 : ℝ), g' x =
      laplaceTransform f' w - w • laplaceTransform f w := by
    have heq : (fun x ↦ (w * Real.exp (-(w * x))) • f x) =
        fun x ↦ w • (Real.exp (-(w * x)) • f x) := by
      ext x; rw [smul_smul]
    dsimp [g']
    rw [integral_sub hf' (by rw [heq]; exact hf.smul w), heq, integral_smul,
      laplaceTransform_def, laplaceTransform_def]
  rw [hint_sub] at hftc
  have h := eq_add_of_sub_eq hftc
  rw [h, add_comm]
  abel

/-- Laplace transform of `(x • f x)' = f x + x • f' x` when `lim_{x → 0+} x • f x = 0`. -/
theorem laplaceTransform_deriv_mul_id {f f' : ℝ → E} {w : ℝ} [CompleteSpace E]
    (hzero : Tendsto (fun x : ℝ ↦ x • f x) (𝓝[>] 0) (𝓝 0))
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hf_mul : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • (x • f x)) (Ioi 0))
    (hderiv_int : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • (f x + x • f' x)) (Ioi 0))
    (htop : Tendsto (fun x ↦ Real.exp (-(w * x)) • (x • f x)) atTop (𝓝 0)) :
    laplaceTransform (fun x ↦ f x + x • f' x) w = w • laplaceTransform (fun x ↦ x • f x) w := by
  have hcont_g : ContinuousWithinAt (fun x : ℝ ↦ x • f x) (Ici 0) 0 := by
    rw [ContinuousWithinAt, zero_smul, ← insert_Ioi, nhdsWithin_insert, Filter.tendsto_sup]
    refine ⟨?_, hzero⟩
    intro s hs
    simp [mem_of_mem_nhds hs]
  have hderiv_g : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ t • f t) (f x + x • f' x) x := by
    intro x hx
    have hsm : HasDerivAt (fun t : ℝ ↦ t • f t) (id x • f' x + (1 : ℝ) • f x) x :=
      (hasDerivAt_id x).smul (hderiv x hx)
    rwa [id_eq, one_smul, add_comm] at hsm
  have hres := laplaceTransform_deriv hcont_g hderiv_g hf_mul hderiv_int htop
  simpa using hres

end Basic

section Convolution

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F]

private lemma exp_smul_posConvolution_eq (L : E →L[ℝ] E' →L[ℝ] F) (f : ℝ → E) (g : ℝ → E')
    (w x : ℝ) :
    Real.exp (-(w * x)) • posConvolution f g L volume x =
      posConvolution (fun t ↦ Real.exp (-(w * t)) • f t)
        (fun t ↦ Real.exp (-(w * t)) • g t) L volume x := by
  simp only [posConvolution, indicator]
  split_ifs with hx
  · rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [map_smul, smul_apply, smul_smul]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  · simp

/-- Exponential integrability of the forward convolution `posConvolution f g L` on `(0, ∞)`. -/
theorem integrableOn_posConvolution_exp_neg_mul (L : E →L[ℝ] E' →L[ℝ] F) {f : ℝ → E}
    {g : ℝ → E'} {w : ℝ}
    (hf : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • f x) (Ioi 0))
    (hg : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • g x) (Ioi 0)) :
    IntegrableOn (fun x ↦ Real.exp (-(w * x)) • posConvolution f g L volume x) (Ioi 0) := by
  have heq : (fun x ↦ Real.exp (-(w * x)) • posConvolution f g L volume x) =
      posConvolution (fun t ↦ Real.exp (-(w * t)) • f t)
        (fun t ↦ Real.exp (-(w * t)) • g t) L volume :=
    funext (exp_smul_posConvolution_eq L f g w)
  rw [heq]
  exact (integrable_posConvolution hf hg L).integrableOn

/-- Forward convolution theorem for the one-sided Laplace transform under a bilinear pairing `L`. -/
theorem laplaceTransform_posConvolution [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F]
    (L : E →L[ℝ] E' →L[ℝ] F) {f : ℝ → E} {g : ℝ → E'} {w : ℝ}
    (hf : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • f x) (Ioi 0))
    (hg : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • g x) (Ioi 0)) :
    laplaceTransform (posConvolution f g L volume) w =
      L (laplaceTransform f w) (laplaceTransform g w) := by
  simp only [laplaceTransform_def]
  have heq : EqOn (fun x ↦ Real.exp (-(w * x)) • posConvolution f g L volume x)
      (fun x ↦ ∫ t in (0 : ℝ)..x,
        L (Real.exp (-(w * t)) • f t) (Real.exp (-(w * (x - t))) • g (x - t))) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [exp_smul_posConvolution_eq, posConvolution, indicator_of_mem hx]
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  exact integral_posConvolution hf hg L

/-- Scalar forward convolution theorem:
`ℒ{x ↦ ∫ z in Ioc 0 x, f z * g (x - z)}(w) = ℒ{f}(w) * ℒ{g}(w)`. -/
theorem laplaceTransform_posConvolution_mul {f g : ℝ → ℝ} {w : ℝ}
    (hf : IntegrableOn (fun x ↦ Real.exp (-(w * x)) * f x) (Ioi 0))
    (hg : IntegrableOn (fun x ↦ Real.exp (-(w * x)) * g x) (Ioi 0)) :
    laplaceTransform (fun x ↦ ∫ z in Ioc (0 : ℝ) x, f z * g (x - z)) w =
      laplaceTransform f w * laplaceTransform g w := by
  have heq : EqOn (fun x ↦ ∫ z in Ioc (0 : ℝ) x, f z * g (x - z))
      (posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [posConvolution, indicator_of_mem hx, intervalIntegral.integral_of_le hx.le]
    rfl
  rw [laplaceTransform_congr heq]
  have hf' : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • f x) (Ioi 0) := hf
  have hg' : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • g x) (Ioi 0) := hg
  simpa using laplaceTransform_posConvolution (ContinuousLinearMap.mul ℝ ℝ) hf' hg'

end Convolution

section SpecialTransforms

/-- Laplace transform of `x ↦ exp (-(k * x))` on `(-k, ∞)`. -/
theorem laplaceTransform_exp_neg {k w : ℝ} (hw : -k < w) :
    laplaceTransform (fun x ↦ Real.exp (-(k * x))) w = (w + k)⁻¹ := by
  simp only [laplaceTransform_def, smul_eq_mul]
  have hrew : (fun x ↦ Real.exp (-(w * x)) * Real.exp (-(k * x))) =
      fun x ↦ Real.exp (-(w + k) * x) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  have hneg : -(w + k) < 0 := by linarith
  rw [hrew, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero]
  have hpos : w + k ≠ 0 := by linarith
  field_simp [hpos]

/-- Laplace transform of `x ↦ x ^ (a - 1) * exp (-(k * x))` for `a > 0` and `w + k > 0`. -/
theorem laplaceTransform_rpow_mul_exp_neg {a k w : ℝ} (ha : 0 < a) (hw : -k < w) :
    laplaceTransform (fun x ↦ x ^ (a - 1) * Real.exp (-(k * x))) w =
      Real.Gamma a / (w + k) ^ a := by
  simp only [laplaceTransform_def, smul_eq_mul]
  have hrew : (fun x ↦ Real.exp (-(w * x)) * (x ^ (a - 1) * Real.exp (-(k * x)))) =
      fun x ↦ x ^ (a - 1) * Real.exp (-((w + k) * x)) := by
    ext x
    calc
      Real.exp (-(w * x)) * (x ^ (a - 1) * Real.exp (-(k * x)))
          = x ^ (a - 1) * (Real.exp (-(w * x)) * Real.exp (-(k * x))) := by ring
      _ = x ^ (a - 1) * Real.exp (-((w + k) * x)) := by rw [← Real.exp_add]; congr 2; ring
  have hwk : 0 < w + k := by linarith
  rw [hrew, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hwk, one_div, Real.inv_rpow hwk.le,
    div_eq_inv_mul]

/-- Laplace transform of the canonical Gamma probability density
`ProbabilityTheory.gammaPDFReal`. -/
theorem laplaceTransform_gammaPDFReal {a k w : ℝ} (ha : 0 < a) (hk : 0 < k) (hw : -k < w) :
    laplaceTransform (ProbabilityTheory.gammaPDFReal a k) w = (k / (w + k)) ^ a := by
  have heq : EqOn (ProbabilityTheory.gammaPDFReal a k)
      (fun x ↦ k ^ a / Real.Gamma a * (x ^ (a - 1) * Real.exp (-(k * x)))) (Ioi 0) := by
    intro x hx
    dsimp only [ProbabilityTheory.gammaPDFReal]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    ring
  rw [laplaceTransform_congr heq]
  have hsmul := laplaceTransform_smul (f := fun x ↦ x ^ (a - 1) * Real.exp (-(k * x)))
    (k ^ a / Real.Gamma a) w
  simp only [smul_eq_mul] at hsmul
  rw [hsmul, laplaceTransform_rpow_mul_exp_neg ha hw]
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hwk : 0 < w + k := by linarith
  rw [Real.div_rpow hk.le hwk.le]
  field_simp [hG, (Real.rpow_pos_of_pos hwk a).ne']

/-- Erlang specialization (`a = n + 1`, `n : ℕ`) of the one-sided real Laplace transform of
`ProbabilityTheory.gammaPDFReal`. -/
theorem laplaceTransform_gammaPDFReal_nat (n : ℕ) {k w : ℝ} (hk : 0 < k) (hw : -k < w) :
    laplaceTransform (ProbabilityTheory.gammaPDFReal ((n + 1 : ℕ) : ℝ) k) w =
      (k / (w + k)) ^ (n + 1) := by
  have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [laplaceTransform_gammaPDFReal ha hk hw, Real.rpow_natCast]

/-- Laplace transform of `x ↦ x ^ n * exp (-(k * x))` for `n : ℕ` and `w + k > 0`. -/
theorem laplaceTransform_pow_mul_exp_neg (n : ℕ) {k w : ℝ} (hw : -k < w) :
    laplaceTransform (fun x ↦ x ^ n * Real.exp (-(k * x))) w =
      (Nat.factorial n : ℝ) / (w + k) ^ (n + 1) := by
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have heq : EqOn (fun x : ℝ ↦ x ^ n * Real.exp (-(k * x)))
      (fun x : ℝ ↦ x ^ (((n : ℝ) + 1) - 1) * Real.exp (-(k * x))) (Ioi 0) := by
    intro x _
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [laplaceTransform_congr heq, laplaceTransform_rpow_mul_exp_neg ha hw,
    Real.Gamma_nat_eq_factorial]
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Real.rpow_natCast]

end SpecialTransforms

section LerchUniqueness

private lemma eq_zero_of_continuousOn_Ioo_forall_integral_mul_eq_zero {H : ℝ → ℝ}
    (hH_int : IntegrableOn H (Icc 0 1))
    (hcont_H : ContinuousOn H (Ioo 0 1))
    (horth : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) → ∫ u in Icc (0 : ℝ) 1, φ u * H u = 0) :
    ∀ u ∈ Ioo (0 : ℝ) 1, H u = 0 := by
  have hpos_lemma : ∀ {G : ℝ → ℝ}, IntegrableOn G (Icc 0 1) → ContinuousOn G (Ioo 0 1) →
      (∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) → ∫ u in Icc (0 : ℝ) 1, φ u * G u = 0) →
      ∀ u₀ ∈ Ioo (0 : ℝ) 1, ¬ (0 < G u₀) := by
    intro G hG_int hcont_G horth_G u₀ hu₀ hpos
    have hcont_at : ContinuousAt G u₀ := hcont_G.continuousAt (isOpen_Ioo.mem_nhds hu₀)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_at (G u₀ / 2) (half_pos hpos)
    set r := min (δ / 2) (min (u₀ / 2) ((1 - u₀) / 2))
    have hr_pos : 0 < r :=
      lt_min (half_pos hδ_pos) (lt_min (half_pos hu₀.1) (half_pos (sub_pos.mpr hu₀.2)))
    have hr_lt_δ : r < δ :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hsub_Icc : Icc (u₀ - r) (u₀ + r) ⊆ Icc 0 1 := by
      intro u hu
      have hr1 : r ≤ u₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hr2 : r ≤ (1 - u₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    let φ : ℝ → ℝ := fun u ↦ max 0 (r - |u - u₀|)
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_nonneg : ∀ u, 0 ≤ φ u := fun u ↦ le_max_left _ _
    have hφ_supp : ∀ u, u ∉ Icc (u₀ - r) (u₀ + r) → φ u = 0 := by
      intro u hu
      have hge : r ≤ |u - u₀| := by
        by_contra hlt
        push Not at hlt
        exact hu ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      exact max_eq_left (sub_nonpos.mpr hge)
    have hG_lower : ∀ u ∈ Icc (u₀ - r) (u₀ + r), G u₀ / 2 ≤ G u := by
      intro u hu
      have hle : |u - u₀| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hdist : dist u u₀ < δ := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hle hr_lt_δ
      have hb := hδ_ball hdist
      rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).1]
    have hφG_nonneg : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ φ u * G u := by
      intro u _
      by_cases hmem : u ∈ Icc (u₀ - r) (u₀ + r)
      · exact mul_nonneg (hφ_nonneg u) (by linarith [hG_lower u hmem])
      · rw [hφ_supp u hmem, zero_mul]
    have hsub_half : Icc (u₀ - r / 2) (u₀ + r / 2) ⊆ Icc 0 1 := fun u hu ↦
      hsub_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hφG_int : IntegrableOn (fun u ↦ φ u * G u) (Icc 0 1) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) 1) hφ_cont.continuousOn
      exact Integrable.bdd_mul hG_int (hφ_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc hM)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (r / 2) * (G u₀ / 2))
        (Icc (u₀ - r / 2) (u₀ + r / 2)) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have hlower_int : ∫ u in Icc (u₀ - r / 2) (u₀ + r / 2), (r / 2) * (G u₀ / 2) ≤
        ∫ u in Icc (0 : ℝ) 1, φ u * G u := by
      have hmono_set : ∫ u in Icc (u₀ - r / 2) (u₀ + r / 2), φ u * G u ≤
          ∫ u in Icc (0 : ℝ) 1, φ u * G u :=
        setIntegral_mono_set hφG_int
          (ae_restrict_of_forall_mem measurableSet_Icc hφG_nonneg)
          (Eventually.of_forall hsub_half)
      refine le_trans ?_ hmono_set
      refine setIntegral_mono_on hconst_int
        (hφG_int.mono_set hsub_half) measurableSet_Icc fun u hu ↦ ?_
      have hmem_r : u ∈ Icc (u₀ - r) (u₀ + r) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hφ_ge : r / 2 ≤ φ u := by
        have habs : |u - u₀| ≤ r / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact le_trans (by linarith) (le_max_right 0 (r - |u - u₀|))
      exact mul_le_mul hφ_ge (hG_lower u hmem_r) (half_pos hpos).le (hφ_nonneg u)
    rw [horth_G φ hφ_cont.continuousOn, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hlower_int
    have hstrict : 0 < ((u₀ + r / 2) - (u₀ - r / 2)) * ((r / 2) * (G u₀ / 2)) := by
      have hlen : (u₀ + r / 2) - (u₀ - r / 2) = r := by ring
      rw [hlen]
      positivity
    linarith
  intro u hu
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hpos_lemma (G := -H) hH_int.neg hcont_H.neg (fun φ hφ ↦ ?_) u hu (neg_pos.mpr hlt)
    simp only [Pi.neg_apply, mul_neg, integral_neg, horth φ hφ, neg_zero]
  · exact hpos_lemma hH_int hcont_H horth u hu hgt

/-- Lerch's theorem: if `f` is continuous on `[0, ∞)`, `exp (-(w₀ * x)) * f x` is integrable on
`(0, ∞)`, and `ℒ{f}(w₀ + 1 + n) = 0` for every `n : ℕ`, then `f = 0` on `[0, ∞)`. -/
theorem eqOn_zero_of_laplaceTransform_eq_zero {f : ℝ → ℝ} {w₀ : ℝ}
    (hcont : ContinuousOn f (Ici 0))
    (hint : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) * f x) (Ioi 0))
    (hzero : ∀ n : ℕ, laplaceTransform f (w₀ + 1 + n) = 0) :
    EqOn f 0 (Ici 0) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-((w₀ + 1) * x)) * f x
  have hint' : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) • f x) (Ioi 0) := hint
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hle : w₀ ≤ w₀ + 1 := by linarith
    exact integrableOn_exp_neg_mul_of_le hle hint'
  let H : ℝ → ℝ := Set.indicator (Ioo (0 : ℝ) 1) (fun u ↦ g (-Real.log u) / u)
  have hmom : ∀ n : ℕ, ∫ u in Icc (0 : ℝ) 1, u ^ n * H u = 0 := by
    intro n
    let k : ℝ → ℝ := Set.indicator (Ioo (0 : ℝ) 1) (fun v ↦ v ^ n * (g (-Real.log v) / v))
    have h_eq_Ioo : ∫ u in Icc (0 : ℝ) 1, u ^ n * H u =
        ∫ u in Ioo (0 : ℝ) 1, u ^ n * (g (-Real.log u) / u) := by
      rw [integral_Icc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      simp [H, indicator_of_mem hu]
    rw [h_eq_Ioo]
    have hexp : ∫ x in Ioi (0 : ℝ), Real.exp (-x) *
        ((Real.exp (-x)) ^ n * (g (-Real.log (Real.exp (-x))) / Real.exp (-x))) =
        ∫ u in Ioo (0 : ℝ) 1, u ^ n * (g (-Real.log u) / u) := by
      have h1 := integral_comp_exp k
      simp only [smul_eq_mul] at h1
      have hneg := integral_neg_eq_self (fun y : ℝ ↦ Real.exp y * k (Real.exp y)) volume
      rw [← hneg] at h1
      have hlhs : ∫ x : ℝ, Real.exp (-x) * k (Real.exp (-x)) =
          ∫ x in Ioi (0 : ℝ), Real.exp (-x) *
            ((Real.exp (-x)) ^ n * (g (-Real.log (Real.exp (-x))) / Real.exp (-x))) := by
        have hsupp : (fun x : ℝ ↦ Real.exp (-x) * k (Real.exp (-x))) =
            Set.indicator (Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x) *
              ((Real.exp (-x)) ^ n * (g (-Real.log (Real.exp (-x))) / Real.exp (-x)))) := by
          ext x
          dsimp only [k]
          by_cases hx : 0 < x
          · have hexp_mem : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
              ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
            have hx_mem : x ∈ Ioi (0 : ℝ) := hx
            rw [indicator_of_mem hexp_mem, indicator_of_mem hx_mem]
          · have hexp_not : Real.exp (-x) ∉ Ioo (0 : ℝ) 1 := fun hm ↦
              hx (neg_lt_zero.mp (Real.exp_lt_one_iff.mp hm.2))
            have hx_not : x ∉ Ioi (0 : ℝ) := hx
            rw [indicator_of_notMem hexp_not, indicator_of_notMem hx_not, mul_zero]
        rw [hsupp, integral_indicator measurableSet_Ioi]
      have hrhs : ∫ u in Ioi (0 : ℝ), k u =
          ∫ u in Ioo (0 : ℝ) 1, u ^ n * (g (-Real.log u) / u) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
        congr 1 with u
        dsimp only [k]
        by_cases hu : u ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hu.1, indicator_of_mem hu]
        · rw [indicator_of_notMem hu]
          by_cases hu0 : u ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem hu0, indicator_of_notMem hu]
          · rw [indicator_of_notMem hu0]
      exact hlhs.symm.trans (h1.trans hrhs)
    rw [← hexp]
    have heq_lap : EqOn (fun x : ℝ ↦ Real.exp (-x) *
        ((Real.exp (-x)) ^ n * (g (-Real.log (Real.exp (-x))) / Real.exp (-x))))
        (fun x : ℝ ↦ Real.exp (-((w₀ + 1 + n) * x)) * f x) (Ioi 0) := by
      intro x _
      dsimp only [g]
      rw [Real.log_exp, neg_neg]
      have hpos_e : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
      have hpow_e : (Real.exp (-x)) ^ n = Real.exp (-(n * x)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      calc
        Real.exp (-x) * ((Real.exp (-x)) ^ n *
            (Real.exp (-((w₀ + 1) * x)) * f x / Real.exp (-x)))
            = (Real.exp (-x)) ^ n * Real.exp (-((w₀ + 1) * x)) * f x := by field_simp [hpos_e]
        _ = Real.exp (-((w₀ + 1 + n) * x)) * f x := by
          rw [hpow_e, ← Real.exp_add]; congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq_lap]
    simpa [laplaceTransform_def, smul_eq_mul] using hzero n
  have hcont_H : ContinuousOn H (Ioo 0 1) := by
    have hg_cont : ContinuousOn g (Ici 0) :=
      (Continuous.continuousOn (by fun_prop)).mul hcont
    have hsub_compl : Ioo (0 : ℝ) 1 ⊆ {0}ᶜ := fun u hu h0 ↦ hu.1.ne' h0
    have hlog_cont : ContinuousOn (fun v : ℝ ↦ -Real.log v) (Ioo 0 1) :=
      (Real.continuousOn_log.mono hsub_compl).neg
    have hmaps : Set.MapsTo (fun v : ℝ ↦ -Real.log v) (Ioo 0 1) (Ici 0) :=
      fun v hv ↦ neg_nonneg.mpr (Real.log_nonpos hv.1.le hv.2.le)
    have hc : ContinuousOn (fun u : ℝ ↦ g (-Real.log u) / u) (Ioo 0 1) :=
      (hg_cont.comp hlog_cont hmaps).div continuousOn_id fun u hu ↦ hu.1.ne'
    exact hc.congr fun u hu ↦ indicator_of_mem hu _
  have hH_int : IntegrableOn H (Icc (0 : ℝ) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    let kabs : ℝ → ℝ := Set.indicator (Ioo (0 : ℝ) 1) (fun v ↦ |g (-Real.log v) / v|)
    have hcomp : Integrable (fun x : ℝ ↦ Real.exp (-x) * kabs (Real.exp (-x))) := by
      have hsupp : (fun x : ℝ ↦ Real.exp (-x) * kabs (Real.exp (-x))) =
          Set.indicator (Ioi (0 : ℝ)) (fun x ↦ |g x|) := by
        ext x
        dsimp only [kabs]
        by_cases hx : 0 < x
        · have hexp_mem : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
            ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
          have hx_mem : x ∈ Ioi (0 : ℝ) := hx
          rw [indicator_of_mem hexp_mem, indicator_of_mem hx_mem, Real.log_exp, neg_neg, abs_div,
            abs_of_pos (Real.exp_pos _), mul_div_cancel₀ _ (Real.exp_pos _).ne']
        · have hexp_not : Real.exp (-x) ∉ Ioo (0 : ℝ) 1 := fun hm ↦
            hx (neg_lt_zero.mp (Real.exp_lt_one_iff.mp hm.2))
          have hx_not : x ∉ Ioi (0 : ℝ) := hx
          rw [indicator_of_notMem hexp_not, indicator_of_notMem hx_not, mul_zero]
      rw [hsupp, integrable_indicator_iff measurableSet_Ioi]
      exact hg_int.norm
    have hneg : Integrable (fun y : ℝ ↦ Real.exp y * kabs (Real.exp y)) := by
      have h1 := Integrable.comp_neg (f := fun x ↦ Real.exp (-x) * kabs (Real.exp (-x))) hcomp
      simpa using h1
    have hexp_iff := (integrable_comp_exp kabs).mp hneg
    have hmeas_H : AEStronglyMeasurable H (volume.restrict (Ioo 0 1)) :=
      hcont_H.aestronglyMeasurable measurableSet_Ioo
    have hnorm_int : IntegrableOn (fun u ↦ ‖H u‖) (Ioo 0 1) := by
      have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := fun u hu ↦ hu.1
      refine (hexp_iff.mono_set hsub).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
      dsimp only [H, kabs]
      rw [indicator_of_mem hu, indicator_of_mem hu, Real.norm_eq_abs]
    exact (integrable_norm_iff hmeas_H).mp hnorm_int
  have hpoly : ∀ p : Polynomial ℝ, ∫ u in Icc (0 : ℝ) 1, p.eval u * H u = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hp_int : IntegrableOn (fun u ↦ p.eval u * H u) (Icc 0 1) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (s := Icc (0 : ℝ) 1) p.continuous.continuousOn
        exact Integrable.bdd_mul hH_int (p.continuous.continuousOn.aestronglyMeasurable
          measurableSet_Icc) (ae_restrict_of_forall_mem measurableSet_Icc hM)
      have hq_int : IntegrableOn (fun u ↦ q.eval u * H u) (Icc 0 1) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (s := Icc (0 : ℝ) 1) q.continuous.continuousOn
        exact Integrable.bdd_mul hH_int (q.continuous.continuousOn.aestronglyMeasurable
          measurableSet_Icc) (ae_restrict_of_forall_mem measurableSet_Icc hM)
      simp only [Polynomial.eval_add, add_mul]
      rw [integral_add hp_int hq_int, hp, hq, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      have heq : (fun u : ℝ ↦ a * u ^ n * H u) = fun u ↦ a * (u ^ n * H u) := by
        ext u; ring
      rw [heq, integral_const_mul, hmom n, mul_zero]
  have hcont_orth : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) →
      ∫ u in Icc (0 : ℝ) 1, φ u * H u = 0 := by
    intro φ hφ
    apply eq_of_abs_sub_le_all
    intro ε hε
    set C := ∫ u in Icc (0 : ℝ) 1, |H u|
    have hC_nonneg : 0 ≤ C := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
    set δ := ε / (C + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ δ hδ
    have hp0 := hpoly p
    have hφ_int : IntegrableOn (fun u ↦ φ u * H u) (Icc 0 1) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hφ
      exact Integrable.bdd_mul hH_int (hφ.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc hM)
    have hp_int : IntegrableOn (fun u ↦ p.eval u * H u) (Icc 0 1) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) 1) p.continuous.continuousOn
      exact Integrable.bdd_mul hH_int (p.continuous.continuousOn.aestronglyMeasurable
        measurableSet_Icc) (ae_restrict_of_forall_mem measurableSet_Icc hM)
    have hint_diff : (∫ u in Icc (0 : ℝ) 1, φ u * H u) - 0 =
        ∫ u in Icc (0 : ℝ) 1, (φ u - p.eval u) * H u := by
      calc
        (∫ u in Icc (0 : ℝ) 1, φ u * H u) - 0
            = (∫ u in Icc (0 : ℝ) 1, φ u * H u) - ∫ u in Icc (0 : ℝ) 1, p.eval u * H u := by
          rw [hp0]
        _ = ∫ u in Icc (0 : ℝ) 1, (φ u * H u - p.eval u * H u) :=
          (integral_sub hφ_int hp_int).symm
        _ = ∫ u in Icc (0 : ℝ) 1, (φ u - p.eval u) * H u := by
          congr 1 with u; ring
    rw [hint_diff]
    have hnorm_le := norm_integral_le_integral_norm (μ := volume.restrict (Icc 0 1))
      (fun u ↦ (φ u - p.eval u) * H u)
    simp only [Real.norm_eq_abs, abs_mul] at hnorm_le
    refine hnorm_le.trans ?_
    have hle_int : ∫ u in Icc (0 : ℝ) 1, |φ u - p.eval u| * |H u| ≤
        ∫ u in Icc (0 : ℝ) 1, δ * |H u| := by
      refine setIntegral_mono_on ?_ (hH_int.abs.const_mul δ) measurableSet_Icc fun u hu ↦ ?_
      · exact IntegrableOn.congr_fun (hφ_int.sub hp_int).abs
          (fun v _ ↦ by dsimp only [Pi.sub_apply]; rw [← sub_mul, abs_mul]) measurableSet_Icc
      · rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hp u hu).le (abs_nonneg _)
    calc
      ∫ u in Icc (0 : ℝ) 1, |φ u - p.eval u| * |H u|
          ≤ ∫ u in Icc (0 : ℝ) 1, δ * |H u| := hle_int
      _ = δ * C := integral_const_mul δ _
      _ ≤ δ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hH_zero := eq_zero_of_continuousOn_Ioo_forall_integral_mul_eq_zero hH_int hcont_H hcont_orth
  have hf_pos : ∀ x > 0, f x = 0 := by
    intro x hx
    have hu_mem : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
    have hHz := hH_zero (Real.exp (-x)) hu_mem
    simp only [H, indicator_of_mem hu_mem, Real.log_exp, neg_neg, g] at hHz
    have hdiv := (div_eq_zero_iff.mp hHz).resolve_right (Real.exp_pos _).ne'
    exact (mul_eq_zero.mp hdiv).resolve_left (Real.exp_pos _).ne'
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hpos
  · have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hcont 0 (le_refl 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hf_pos y hy).symm
    exact tendsto_nhds_unique hlim hlim0
  · exact hf_pos x hpos

/-- Lerch uniqueness: two continuous functions on `[0, ∞)` with exponentially integrable tails and
equal Laplace transforms on `(w₀, ∞)` coincide everywhere on `[0, ∞)`. -/
theorem laplaceTransform_injective_of_continuousOn {f g : ℝ → ℝ} {w₀ : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_int : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) * f x) (Ioi 0))
    (hg_int : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) * g x) (Ioi 0))
    (heq : ∀ w > w₀, laplaceTransform f w = laplaceTransform g w) :
    EqOn f g (Ici 0) := by
  have hdiff_int : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) * (f x - g x)) (Ioi 0) := by
    have heq_sub : (fun x ↦ Real.exp (-(w₀ * x)) * (f x - g x)) =
        fun x ↦ Real.exp (-(w₀ * x)) * f x - Real.exp (-(w₀ * x)) * g x := by
      ext x; ring
    rw [heq_sub]
    exact hf_int.sub hg_int
  have hf_int' : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) • f x) (Ioi 0) := hf_int
  have hg_int' : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) • g x) (Ioi 0) := hg_int
  have hzero : ∀ n : ℕ, laplaceTransform (f - g) (w₀ + 1 + n) = 0 := by
    intro n
    have hle : w₀ ≤ w₀ + 1 + n := by linarith
    have hlt : w₀ < w₀ + 1 + n := by linarith
    have hf_n := integrableOn_exp_neg_mul_of_le hle hf_int'
    have hg_n := integrableOn_exp_neg_mul_of_le hle hg_int'
    rw [laplaceTransform_sub hf_n hg_n, heq _ hlt, sub_self]
  have hsub := eqOn_zero_of_laplaceTransform_eq_zero (hf_cont.sub hg_cont) hdiff_int hzero
  intro x hx
  exact sub_eq_zero.mp (hsub hx)

end LerchUniqueness

section MeasureAndComplex

/-- One-sided real Laplace transform of a measure `μ` on `[0, ∞)`:
`∫ x in Ici 0, Real.exp (-(w * x)) ∂μ`. -/
def measureLaplaceTransform (μ : Measure ℝ) (w : ℝ) : ℝ :=
  ∫ x in Ici (0 : ℝ), Real.exp (-(w * x)) ∂μ

theorem measureLaplaceTransform_def (μ : Measure ℝ) (w : ℝ) :
    measureLaplaceTransform μ w = ∫ x in Ici (0 : ℝ), Real.exp (-(w * x)) ∂μ := by
  rw [measureLaplaceTransform]

/-- Laplace transform of the Dirac delta measure `Measure.dirac y` at `y ≥ 0` is
`exp (-(w * y))`. -/
theorem measureLaplaceTransform_dirac {y : ℝ} (hy : 0 ≤ y) (w : ℝ) :
    measureLaplaceTransform (Measure.dirac y) w = Real.exp (-(w * y)) := by
  have hy_mem : y ∈ Ici (0 : ℝ) := hy
  rw [measureLaplaceTransform_def, restrict_dirac' measurableSet_Ici,
    ite_eq_left_iff.mpr fun h ↦ absurd hy_mem h, integral_dirac]

/-- Laplace transform of a Dirac delta supported strictly on `(-∞, 0)` vanishes on `[0, ∞)`. -/
theorem measureLaplaceTransform_dirac_of_neg {y : ℝ} (hy : y < 0) (w : ℝ) :
    measureLaplaceTransform (Measure.dirac y) w = 0 := by
  have hy_not : y ∉ Ici (0 : ℝ) := not_le.mpr hy
  rw [measureLaplaceTransform_def, restrict_dirac' measurableSet_Ici,
    ite_eq_right_iff.mpr fun h ↦ absurd h hy_not, integral_zero_measure]

/-- Laplace transform of a nonnegative density measure `volume.withDensity (ENNReal.ofReal ∘ f)`
agrees with `laplaceTransform f`. -/
theorem measureLaplaceTransform_withDensity {f : ℝ → ℝ} (hf_meas : AEMeasurable f)
    (hf_nonneg : ∀ᵐ x ∂volume, 0 ≤ f x) (w : ℝ) :
    measureLaplaceTransform (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) w =
      laplaceTransform f w := by
  rw [measureLaplaceTransform_def, laplaceTransform_def]
  simp only [smul_eq_mul]
  have hf_ofReal : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_meas
  have hg_meas : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(w * x)))) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Continuous.measurable (by fun_prop)).aemeasurable
  have hlhs : ∫ x in Ici (0 : ℝ), Real.exp (-(w * x)) ∂volume.withDensity
      (fun x ↦ ENNReal.ofReal (f x)) =
      ENNReal.toReal (∫⁻ x in Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(w * x))) ∂volume.withDensity
          (fun x ↦ ENNReal.ofReal (f x))) := by
    refine integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  rw [hlhs, setLIntegral_withDensity_eq_lintegral_mul₀ hf_ofReal hg_meas measurableSet_Ici,
    ← integral_Ici_eq_integral_Ioi]
  have hrhs : ∫ x in Ici (0 : ℝ), Real.exp (-(w * x)) * f x =
      ENNReal.toReal (∫⁻ x in Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(w * x)) * f x)) := by
    refine integral_eq_lintegral_of_nonneg_ae ?_ ?_
    · filter_upwards [ae_restrict_of_ae hf_nonneg] with x hx
      exact mul_nonneg (Real.exp_pos _).le hx
    · exact ((Continuous.aemeasurable (by fun_prop)).mul hf_meas).aestronglyMeasurable.restrict
  rw [hrhs]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hf_nonneg] with x hx
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul hx, mul_comm]

/-- Complex one-sided Laplace transform `∫ x in Ioi 0, Complex.exp (-(z * x)) * f x`. -/
def laplaceTransformℂ (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), Complex.exp (-(z * x)) * f x

theorem laplaceTransformℂ_def (f : ℝ → ℂ) (z : ℂ) :
    laplaceTransformℂ f z = ∫ x in Ioi (0 : ℝ), Complex.exp (-(z * x)) * f x := by
  rw [laplaceTransformℂ]

/-- At a real parameter `w : ℝ`, `laplaceTransformℂ` of a real-valued function agrees with
`laplaceTransform`. -/
theorem laplaceTransformℂ_ofReal (f : ℝ → ℝ) (w : ℝ) :
    laplaceTransformℂ (fun x ↦ (f x : ℂ)) (w : ℂ) = ((laplaceTransform f w : ℝ) : ℂ) := by
  have hl : ((laplaceTransform f w : ℝ) : ℂ) =
      ∫ x in Ioi (0 : ℝ), ((Real.exp (-(w * x)) * f x : ℝ) : ℂ) := by
    rw [laplaceTransform_def]
    simp only [smul_eq_mul]
    exact (integral_ofReal (f := fun x : ℝ ↦ Real.exp (-(w * x)) * f x)).symm
  rw [laplaceTransformℂ_def, hl]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]

/-- Complex differentiation of `laplaceTransformℂ` on the half-plane `{z : ℂ | w₀ < z.re}`
when `x ↦ Real.exp (-(w₀ * x)) • f x` is integrable on `(0, ∞)`. -/
theorem hasDerivAt_laplaceTransformℂ {f : ℝ → ℂ} {w₀ : ℝ} {z : ℂ} (hz : w₀ < z.re)
    (hf : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) • f x) (Ioi 0)) :
    HasDerivAt (laplaceTransformℂ f) (-laplaceTransformℂ (fun x ↦ (x : ℂ) * f x) z) z := by
  set w₁ := (w₀ + z.re) / 2
  have hw₀₁ : w₀ < w₁ := by dsimp [w₁]; linarith
  have hw₁z : w₁ < z.re := by dsimp [w₁]; linarith
  set δ := (z.re - w₁) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set s := Metric.ball z δ
  have hs : s ∈ 𝓝 z := Metric.ball_mem_nhds z hδ
  let F : ℂ → ℝ → ℂ := fun u x ↦ Complex.exp (-(u * (x : ℂ))) * f x
  let F' : ℂ → ℝ → ℂ := fun u x ↦ (-(x : ℂ) * Complex.exp (-(u * (x : ℂ)))) * f x
  let bound : ℝ → ℝ := fun x ↦ x * Real.exp (-(w₁ * x)) * ‖f x‖
  have hF_meas : ∀ᶠ u in 𝓝 z, AEStronglyMeasurable (F u) (volume.restrict (Ioi 0)) := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have heq : F u = fun x : ℝ ↦
        Complex.exp (-((u - (w₀ : ℂ)) * (x : ℂ))) • (Real.exp (-(w₀ * x)) • f x) := by
      ext x
      dsimp [F]
      rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [heq]
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (-((u - (w₀ : ℂ)) * (x : ℂ))) := by fun_prop
    exact hcont.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hF_int : Integrable (F z) (volume.restrict (Ioi 0)) := by
    refine hf.norm.mono' hF_meas.self_of_nhds ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (hx : 0 < x).le
    have hexp_re : (-(z * (x : ℂ))).re = -(z.re * x) := by simp
    rw [norm_mul, Complex.norm_exp, hexp_re, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ioi 0)) := by
    have heq : F' z = fun x : ℝ ↦ (-(x : ℂ)) * F z x := by
      ext x; dsimp [F, F']; ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hF_meas.self_of_nhds
  have h_bound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ u ∈ s, ‖F' u x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
    have hx0 : 0 ≤ x := (hx : 0 < x).le
    have hu_ge : w₁ ≤ u.re := by
      have hdist : ‖u - z‖ < δ := by simpa [s, Metric.mem_ball, dist_eq_norm] using hu
      have habs : |u.re - z.re| ≤ ‖u - z‖ := Complex.abs_re_le_norm (u - z)
      dsimp [δ] at hdist
      linarith [(abs_le.mp (habs.trans hdist.le)).1]
    have hexp_re : (-(u * (x : ℂ))).re = -(u.re * x) := by simp
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx0, Complex.norm_exp, hexp_re]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx0
  have h_bound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have h1 := (integrableOn_mul_pow_exp_neg_mul_of_lt hw₀₁ 1 hf).norm
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (hx : 0 < x).le
    simp only [bound, pow_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx0,
      abs_of_nonneg (Real.exp_pos _).le, mul_assoc]
  have h_diff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ u ∈ s, HasDerivAt (F · x) (F' u x) u := by
    filter_upwards with x u _
    have hd : HasDerivAt (fun w : ℂ ↦ -w * (x : ℂ)) (-(x : ℂ)) u := by
      simpa using ((hasDerivAt_id u).neg.mul_const (x : ℂ))
    have hF_eq : (fun w : ℂ ↦ F w x) = fun w : ℂ ↦ Complex.exp (-w * (x : ℂ)) * f x := by
      ext w; dsimp [F]; ring_nf
    rw [hF_eq]
    convert (hd.cexp).mul_const (f x) using 1
    dsimp [F']
    ring_nf
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound h_bound_int h_diff).2
  have heq_int : ∫ x in Ioi (0 : ℝ), F' z x =
      -laplaceTransformℂ (fun x ↦ (x : ℂ) * f x) z := by
    have hfun : (fun x : ℝ ↦ F' z x) =
        fun x : ℝ ↦ -(Complex.exp (-(z * (x : ℂ))) * ((x : ℂ) * f x)) := by
      ext x; dsimp [F']; ring
    simp only [hfun, integral_neg, laplaceTransformℂ_def]
  have hlhs : (fun u ↦ ∫ x in Ioi (0 : ℝ), F u x) = laplaceTransformℂ f := by
    ext u
    rw [laplaceTransformℂ_def]
  rw [heq_int, hlhs] at hres
  exact hres

/-- Analytic continuation of the complex one-sided Laplace transform of
`ProbabilityTheory.gammaPDFReal`: for `0 < a`, `0 < k`, and `-k < z.re`,
`laplaceTransformℂ (fun x ↦ (ProbabilityTheory.gammaPDFReal a k x : ℂ)) z =`
`((k : ℂ) / (z + (k : ℂ))) ^ (a : ℂ)`. -/
theorem laplaceTransformℂ_gammaPDFReal {a k : ℝ} (ha : 0 < a) (hk : 0 < k)
    (z : ℂ) (hz : -k < z.re) :
    laplaceTransformℂ (fun x ↦ (ProbabilityTheory.gammaPDFReal a k x : ℂ)) z =
      ((k : ℂ) / (z + (k : ℂ))) ^ (a : ℂ) := by
  let U : Set ℂ := {w : ℂ | -k < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (-k)).isPreconnected
  let F₁ : ℂ → ℂ := laplaceTransformℂ (fun x ↦ (ProbabilityTheory.gammaPDFReal a k x : ℂ))
  have hF₁_diff : DifferentiableOn ℂ F₁ U := by
    intro w hw
    have hw_re : -k < w.re := hw
    set w₀ : ℝ := (-k + w.re) / 2
    have hw₀_gt : -k < w₀ := by dsimp [w₀]; linarith
    have hw₀_lt : w₀ < w.re := by dsimp [w₀]; linarith
    have hint_real : IntegrableOn
        (fun x ↦ Real.exp (-(w₀ * x)) * ProbabilityTheory.gammaPDFReal a k x) (Ioi 0) := by
      have hkernel : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-((k + w₀) * x)))
          (Ioi 0) := by
        simpa only [Real.rpow_one, neg_mul] using
          (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := a - 1) (b := k + w₀)
            (by linarith) one_pos (by linarith))
      refine IntegrableOn.congr_fun (hkernel.const_mul (k ^ a / Real.Gamma a)) (fun x hx ↦ ?_)
        measurableSet_Ioi
      have hx0 : 0 < x := hx
      dsimp only [ProbabilityTheory.gammaPDFReal]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0.le h]
      have hexp : Real.exp (-((k + w₀) * x)) =
          Real.exp (-(w₀ * x)) * Real.exp (-(k * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    have hint_c : IntegrableOn
        (fun x ↦ Real.exp (-(w₀ * x)) • (ProbabilityTheory.gammaPDFReal a k x : ℂ)) (Ioi 0) := by
      have heq : (fun x : ℝ ↦ Real.exp (-(w₀ * x)) • (ProbabilityTheory.gammaPDFReal a k x : ℂ)) =
          fun x ↦ ((Real.exp (-(w₀ * x)) * ProbabilityTheory.gammaPDFReal a k x : ℝ) : ℂ) := by
        ext x
        rw [Complex.real_smul, Complex.ofReal_mul]
      rw [heq]
      exact hint_real.ofReal
    exact (hasDerivAt_laplaceTransformℂ hw₀_lt hint_c).differentiableAt.differentiableWithinAt
  have hF₁_ana : AnalyticOnNhd ℂ F₁ U := hF₁_diff.analyticOnNhd hU_open
  let F₂ : ℂ → ℂ := fun w ↦ ((k : ℂ) / (w + (k : ℂ))) ^ (a : ℂ)
  have hF₂_diff : DifferentiableOn ℂ F₂ U := by
    intro w hw
    have hre_den : 0 < (w + (k : ℂ)).re := by
      simp only [U, Set.mem_ofPred_eq] at hw
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    have hden_ne : w + (k : ℂ) ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hre_den
      exact lt_irrefl 0 hre_den
    have hq_re : 0 < ((k : ℂ) / (w + (k : ℂ))).re := by
      rw [Complex.div_re, ← add_div]
      have hnorm : 0 < Complex.normSq (w + (k : ℂ)) := Complex.normSq_pos.mpr hden_ne
      have hnum : 0 < (k : ℂ).re * (w + (k : ℂ)).re + (k : ℂ).im * (w + (k : ℂ)).im := by
        simp only [Complex.ofReal_re, Complex.add_re, Complex.ofReal_im, Complex.add_im,
          zero_mul, add_zero]
        exact mul_pos hk hre_den
      exact div_pos hnum hnorm
    have hq_diff : DifferentiableAt ℂ (fun w' : ℂ ↦ (k : ℂ) / (w' + (k : ℂ))) w :=
      (differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_const _)) hden_ne
    exact (hq_diff.cpow_const (Or.inl hq_re)).differentiableWithinAt
  have hF₂_ana : AnalyticOnNhd ℂ F₂ U := hF₂_diff.analyticOnNhd hU_open
  have h0_mem : (0 : ℂ) ∈ U := by simp [U, hk]
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F₁ w = F₂ w := by
    have htend : Tendsto (fun n : ℕ ↦ (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hne : ∀ᶠ n : ℕ in atTop, (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) ≠ 0 := by
      filter_upwards with n
      simp only [ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
      positivity
    rw [frequently_iff_seq_forall]
    refine ⟨fun n ↦ (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ), ?_, ?_⟩
    · rw [tendsto_nhdsWithin_iff]
      exact ⟨htend, hne⟩
    · intro n
      set x : ℝ := 1 / ((n : ℝ) + 1)
      have hx_pos : 0 < x := by dsimp [x]; positivity
      have hpos : -k < x := by linarith
      have hreal := laplaceTransform_gammaPDFReal ha hk hpos
      have hratio_pos : 0 ≤ k / (x + k) := (div_pos hk (by linarith)).le
      dsimp only [F₁, F₂]
      rw [laplaceTransformℂ_ofReal, hreal, Complex.ofReal_cpow hratio_pos, Complex.ofReal_div,
        Complex.ofReal_add]
  exact hF₁_ana.eqOn_of_preconnected_of_frequently_eq hF₂_ana hU_conn h0_mem hfreq hz

/-- Erlang specialization (`a = n + 1`, `n : ℕ`) of the complex one-sided Laplace transform of
`ProbabilityTheory.gammaPDFReal`. -/
theorem laplaceTransformℂ_gammaPDFReal_nat (n : ℕ) {k : ℝ} (hk : 0 < k)
    (z : ℂ) (hz : -k < z.re) :
    laplaceTransformℂ
        (fun x ↦ (ProbabilityTheory.gammaPDFReal ((n + 1 : ℕ) : ℝ) k x : ℂ)) z =
      ((k : ℂ) / (z + (k : ℂ))) ^ (n + 1) := by
  have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [laplaceTransformℂ_gammaPDFReal ha hk z hz, Complex.ofReal_natCast, Complex.cpow_natCast]

/-- Imaginary-axis specialization relating `laplaceTransformℂ` at `z = c + 2π i ξ` to the
unit-frequency Fourier transform `𝓕` of the exponentially damped causal profile. -/
theorem laplaceTransformℂ_eq_fourier_indicator (f : ℝ → ℂ) (c ξ : ℝ) :
    laplaceTransformℂ f ((c : ℂ) + 2 * Real.pi * Complex.I * ξ) =
      𝓕 (Set.indicator (Ioi (0 : ℝ)) (fun x ↦ (Real.exp (-(c * x)) : ℂ) * f x)) ξ := by
  rw [Real.fourier_real_eq, laplaceTransformℂ_def, ← integral_indicator measurableSet_Ioi]
  congr 1 with x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, indicator_of_mem hx, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

end MeasureAndComplex

section Examples

/-- Non-vacuity witness: `ℒ{exp (-x)}(1) = 1 / 2`. -/
theorem laplaceTransform_exp_neg_one_at_one :
    laplaceTransform (fun x : ℝ ↦ Real.exp (-x)) 1 = 1 / 2 := by
  have h := laplaceTransform_exp_neg (k := 1) (w := 1) (by norm_num)
  simpa [one_mul] using h.trans (by norm_num)

/-- Non-vacuity witness: two distinct continuous profiles on `[0, ∞)` cannot share all positive
integer Laplace transform values. -/
theorem exists_ne_laplaceTransform_of_continuousOn :
    ∃ n : ℕ, laplaceTransform (fun x : ℝ ↦ Real.exp (-x)) (1 + n) ≠
      laplaceTransform (fun x : ℝ ↦ Real.exp (-(2 * x))) (1 + n) := by
  by_contra h
  push Not at h
  have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(0 * x)) * Real.exp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 zero_lt_one
  have hint2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(0 * x)) * Real.exp (-(2 * x))) (Ioi 0) := by
    have h2 := exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 2)
    simpa [neg_mul] using h2
  let f₁ : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let f₂ : ℝ → ℝ := fun x ↦ Real.exp (-(2 * x))
  have hint1' : IntegrableOn (fun x ↦ Real.exp (-(0 * x)) • f₁ x) (Ioi 0) := hint1
  have hint2' : IntegrableOn (fun x ↦ Real.exp (-(0 * x)) • f₂ x) (Ioi 0) := hint2
  have heq := eqOn_zero_of_laplaceTransform_eq_zero
    (f := f₁ - f₂) (w₀ := 0)
    ((Continuous.continuousOn (by fun_prop)).sub (Continuous.continuousOn (by fun_prop)))
    (by
      have hsub : (fun x : ℝ ↦ Real.exp (-(0 * x)) * (f₁ - f₂) x) =
          fun x ↦ Real.exp (-(0 * x)) * f₁ x - Real.exp (-(0 * x)) * f₂ x := by
        ext x; dsimp [f₁, f₂]; ring
      rw [hsub]
      exact hint1.sub hint2)
    (fun n ↦ by
      have hle : (0 : ℝ) ≤ 0 + 1 + n := by positivity
      have hf_n := integrableOn_exp_neg_mul_of_le hle hint1'
      have hg_n := integrableOn_exp_neg_mul_of_le hle hint2'
      rw [laplaceTransform_sub hf_n hg_n, zero_add, h n, sub_self])
  have h1 := heq (by norm_num : (1 : ℝ) ∈ Ici 0)
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, f₁, f₂] at h1
  have hlt : Real.exp (-(2 * (1 : ℝ))) < Real.exp (-(1 : ℝ)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

end Examples

end MeasureTheory
