module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Cauchy's Asymmetric Beta Integral and the Rank-One Cauchy–Beta Kernel

This module establishes Cauchy's asymmetric Beta integral on the real line, its trigonometric
counterpart on `(-π / 2, π / 2)`, and the analytic and algebraic theory of the rank-one
Cauchy–Beta (Gindikin–Karpelevich) kernel:

1. **Asymmetric Cauchy–Beta integrability and evaluation on `ℝ`**: for `s₁, s₂ : ℂ` with
   `(s₁ + s₂).re < -1`, the function `t ↦ (1 + I * t) ^ s₁ * (1 - I * t) ^ s₂` (and its commuted
   variant `t ↦ (1 + t * I) ^ s₁ * (1 - t * I) ^ s₂`) is Lebesgue integrable on `ℝ` and satisfies
   $$\int_{-\infty}^{\infty} (1 + it)^{s_1}(1 - it)^{s_2}\,dt
     = \frac{\pi\,2^{s_1 + s_2 + 2}\,\Gamma(-s_1 - s_2 - 1)}{\Gamma(-s_1)\,\Gamma(-s_2)}.$$
   The proof combines Laplace–Gamma Fourier representation and polarized Plancherel duality on
   `L²(ℝ)` for real parameters `s₁ = -α₁ < -1 / 2`, `s₂ = -α₂ < -1 / 2` with two-stage holomorphic
   continuation across open half-planes.
2. **Trigonometric Cauchy–Beta integral**: via `t = Real.tan θ`, for `a, b : ℂ` with `-1 < a.re`,
   $$\int_{-\pi/2}^{\pi/2} (\cos\theta)^a e^{ib\theta}\,d\theta
     = \frac{\pi\,2^{-a}\,\Gamma(a + 1)}
            {\Gamma\!\bigl(\frac{a + b}{2} + 1\bigr)\,\Gamma\!\bigl(\frac{a - b}{2} + 1\bigr)}.$$
3. **Rank-one Cauchy–Beta kernel (`Complex.cauchyBetaKernel`)**: parity `cauchyBetaKernel_neg`,
   full-line integral representation for `1 / 2 < z.re`, Legendre duplication at `ν = 0`,
   integer-shift reflection product `cauchyBetaKernel z n * cauchyBetaKernel (1 - z) n`, and the
   Mellin–Chebyshev integral representation on `Set.Ioo (0 : ℝ) 1`.
4. **Non-vacuity and sharpness witnesses**: concrete evaluations at `(s₁, s₂) = (-1, -1)`,
   `(s₁, s₂) = (0, -2)`, and `(z, m) = (2, 1)`, together with failure of integrability at the
   critical boundary `(s₁, s₂) = (-1 / 2, -1 / 2)`.

## Main declarations

* `Complex.integrable_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow`,
  `Complex.integrable_one_add_mul_I_cpow_mul_one_sub_mul_I_cpow`: Lebesgue integrability of the
  asymmetric Cauchy–Beta integrand on `ℝ` when `(s₁ + s₂).re < -1`.
* `Complex.integral_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow`,
  `Complex.integral_one_add_mul_I_cpow_mul_one_sub_mul_I_cpow`: Cauchy's asymmetric Beta integral
  on `ℝ`.
* `Complex.integrableOn_Ioo_cos_cpow_mul_exp`, `Complex.integral_Ioo_cos_cpow_mul_exp`:
  trigonometric Cauchy–Beta integrability and evaluation on `(-π / 2, π / 2)` for `-1 < a.re`.
* `Complex.cauchyBetaKernel`, `Complex.cauchyBetaKernel_def`, `Complex.cauchyBetaKernel_neg`,
  `Complex.integrable_cauchyBetaKernel`, `Complex.integral_cauchyBetaKernel`,
  `Complex.cauchyBetaKernel_zero`, `Complex.cauchyBetaKernel_intCast_mul_one_sub`: definition and
  identities of the rank-one Cauchy–Beta kernel.
* `Complex.integrableOn_Ioo_cpow_mul_inv_sqrt_mul_cos_arcsin`,
  `Complex.integral_Ioo_cpow_mul_inv_sqrt_mul_cos_arcsin`,
  `Complex.integral_Ioo_cpow_mul_inv_sqrt_mul_cos_arcsin_int`: Mellin–Chebyshev integral on
  `(0, 1)` for `1 / 2 < z.re`.
* `Complex.integral_one_add_I_mul_cpow_neg_one`,
  `Complex.integral_one_sub_I_mul_cpow_neg_two_eq_zero`,
  `Complex.not_integrable_one_add_I_mul_cpow_neg_half`,
  `Complex.integral_Ioo_cpow_two_mul_inv_sqrt_mul_cos_arcsin_one`: concrete non-vacuity and
  sharpness witnesses.

## References

* Zhuohui Zhang, *Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials*,
  arXiv:1909.01510 (2019) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped FourierTransform InnerProductSpace Real

namespace Complex

section SlitPlaneHelpers

private lemma one_sub_I_mul_eq (t : ℝ) : 1 - I * (t : ℂ) = 1 + I * ((-t : ℝ) : ℂ) := by
  push_cast; ring

private lemma one_add_I_mul_mem_slitPlane (t : ℝ) : 1 + I * (t : ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by simp))

private lemma one_add_I_mul_ne_zero (t : ℝ) : 1 + I * (t : ℂ) ≠ 0 :=
  slitPlane_ne_zero (one_add_I_mul_mem_slitPlane t)

private lemma one_sub_I_mul_ne_zero (t : ℝ) : 1 - I * (t : ℂ) ≠ 0 := by
  rw [one_sub_I_mul_eq]; exact one_add_I_mul_ne_zero (-t)

private lemma norm_one_add_I_mul (t : ℝ) : ‖1 + I * (t : ℂ)‖ = Real.sqrt (1 + t ^ 2) := by
  rw [Complex.norm_def, normSq_apply]; congr 1; simp; ring

private lemma norm_one_sub_I_mul (t : ℝ) : ‖1 - I * (t : ℂ)‖ = Real.sqrt (1 + t ^ 2) := by
  rw [one_sub_I_mul_eq, norm_one_add_I_mul, neg_sq]

private lemma abs_arg_one_add_I_mul_le (t : ℝ) : |(1 + I * (t : ℂ)).arg| ≤ Real.pi / 2 :=
  abs_arg_le_pi_div_two_iff.mpr (by simp)

private lemma continuous_log_one_add_I_mul : Continuous fun t : ℝ ↦ log (1 + I * (t : ℂ)) :=
  Continuous.clog (by fun_prop) one_add_I_mul_mem_slitPlane

private lemma continuous_one_add_I_mul_cpow (s : ℂ) :
    Continuous fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ s := by
  have heq : (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ s) =
      fun t : ℝ ↦ exp (log (1 + I * (t : ℂ)) * s) :=
    funext fun t ↦ cpow_def_of_ne_zero (one_add_I_mul_ne_zero t) s
  rw [heq]; exact Continuous.cexp (continuous_log_one_add_I_mul.mul continuous_const)

private lemma continuous_one_sub_I_mul_cpow (s : ℂ) :
    Continuous fun t : ℝ ↦ (1 - I * (t : ℂ)) ^ s :=
  ((continuous_one_add_I_mul_cpow s).comp continuous_neg).congr fun t ↦ by
    dsimp only [Function.comp_apply]; rw [← one_sub_I_mul_eq]

private lemma norm_one_add_I_mul_cpow_le (s : ℂ) (t : ℝ) :
    ‖(1 + I * (t : ℂ)) ^ s‖ ≤
      Real.exp (|s.im| * (Real.pi / 2)) * (1 + t ^ 2) ^ (s.re / 2) := by
  rw [norm_cpow_of_ne_zero (one_add_I_mul_ne_zero t), norm_one_add_I_mul, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * s.re = s.re / 2 by ring,
    div_eq_mul_inv, ← Real.exp_neg, mul_comm ((1 + t ^ 2) ^ (s.re / 2))]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
  calc -((1 + I * (t : ℂ)).arg * s.im) ≤ |(1 + I * (t : ℂ)).arg * s.im| := neg_le_abs _
    _ = |s.im| * |(1 + I * (t : ℂ)).arg| := by rw [abs_mul, mul_comm]
    _ ≤ |s.im| * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (abs_arg_one_add_I_mul_le t) (abs_nonneg _)

private lemma norm_one_sub_I_mul_cpow_le (s : ℂ) (t : ℝ) :
    ‖(1 - I * (t : ℂ)) ^ s‖ ≤
      Real.exp (|s.im| * (Real.pi / 2)) * (1 + t ^ 2) ^ (s.re / 2) := by
  simpa only [← one_sub_I_mul_eq, neg_sq] using norm_one_add_I_mul_cpow_le s (-t)

private lemma norm_log_one_add_I_mul_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ‖log (1 + I * (t : ℂ))‖ ≤ (δ⁻¹ + Real.pi) * (1 + t ^ 2) ^ (δ / 2) := by
  have hsplit : log (1 + I * (t : ℂ)) =
      (Real.log ‖1 + I * (t : ℂ)‖ : ℂ) + ((1 + I * (t : ℂ)).arg : ℂ) * I := by
    apply Complex.ext <;> simp [log_re, log_im]
  have hnorm_le : ‖log (1 + I * (t : ℂ))‖ ≤
      |Real.log ‖1 + I * (t : ℂ)‖| + |(1 + I * (t : ℂ)).arg| :=
    hsplit ▸ (norm_add_le _ _).trans (by simp)
  have hx_ge1 : 1 ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
  have hx_pos : 0 < Real.sqrt (1 + t ^ 2) := by positivity
  have hlog_nn : 0 ≤ Real.log ‖1 + I * (t : ℂ)‖ :=
    norm_one_add_I_mul t ▸ Real.log_nonneg hx_ge1
  have hlog_le : Real.log ‖1 + I * (t : ℂ)‖ ≤ δ⁻¹ * (1 + t ^ 2) ^ (δ / 2) := by
    rw [norm_one_add_I_mul]
    have h1 : δ * Real.log (Real.sqrt (1 + t ^ 2)) ≤ (Real.sqrt (1 + t ^ 2)) ^ δ := by
      rw [← Real.log_rpow hx_pos]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)]
    have h2 : (Real.sqrt (1 + t ^ 2)) ^ δ = (1 + t ^ 2) ^ (δ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * δ = δ / 2 by ring]
    exact (le_inv_mul_iff₀ hδ).mpr (h2 ▸ h1)
  have harg_le : |(1 + I * (t : ℂ)).arg| ≤ Real.pi * (1 + t ^ 2) ^ (δ / 2) := by
    have h1 : (1 : ℝ) ≤ (1 + t ^ 2) ^ (δ / 2) := Real.one_le_rpow (by nlinarith) (by positivity)
    have h2 : |(1 + I * (t : ℂ)).arg| ≤ Real.pi :=
      (abs_arg_one_add_I_mul_le t).trans (by linarith [Real.pi_pos])
    calc |(1 + I * (t : ℂ)).arg| ≤ Real.pi * 1 := by linarith
      _ ≤ Real.pi * (1 + t ^ 2) ^ (δ / 2) := by gcongr
  calc ‖log (1 + I * (t : ℂ))‖
      ≤ Real.log ‖1 + I * (t : ℂ)‖ + |(1 + I * (t : ℂ)).arg| := by
        rwa [abs_of_nonneg hlog_nn] at hnorm_le
    _ ≤ δ⁻¹ * (1 + t ^ 2) ^ (δ / 2) + Real.pi * (1 + t ^ 2) ^ (δ / 2) := add_le_add hlog_le harg_le
    _ = (δ⁻¹ + Real.pi) * (1 + t ^ 2) ^ (δ / 2) := by ring

end SlitPlaneHelpers

section IntegrabilityAndHolomorphicity

/-- Lebesgue integrability of the asymmetric Cauchy–Beta integrand
`t ↦ (1 + I * t) ^ s₁ * (1 - I * t) ^ s₂` on `ℝ` whenever `(s₁ + s₂).re < -1`. -/
theorem integrable_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow {s₁ s₂ : ℂ}
    (hs : (s₁ + s₂).re < -1) :
    Integrable (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ s₁ * (1 - I * (t : ℂ)) ^ s₂) := by
  set C : ℝ := Real.exp ((|s₁.im| + |s₂.im|) * (Real.pi / 2))
  have hdom : Integrable (fun t : ℝ ↦ C * (1 + t ^ 2) ^ (-(-((s₁ + s₂).re) / 2))) :=
    (TauCeti.integrable_one_add_sq_rpow (by linarith)).const_mul C
  refine hdom.mono'
    ((continuous_one_add_I_mul_cpow s₁).mul (continuous_one_sub_I_mul_cpow s₂)).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, show -(-((s₁ + s₂).re) / 2) = (s₁ + s₂).re / 2 by ring]
  calc ‖(1 + I * (t : ℂ)) ^ s₁‖ * ‖(1 - I * (t : ℂ)) ^ s₂‖
      ≤ (Real.exp (|s₁.im| * (Real.pi / 2)) * (1 + t ^ 2) ^ (s₁.re / 2)) *
          (Real.exp (|s₂.im| * (Real.pi / 2)) * (1 + t ^ 2) ^ (s₂.re / 2)) :=
        mul_le_mul (norm_one_add_I_mul_cpow_le s₁ t) (norm_one_sub_I_mul_cpow_le s₂ t)
          (norm_nonneg _) (by positivity)
    _ = (Real.exp (|s₁.im| * (Real.pi / 2)) * Real.exp (|s₂.im| * (Real.pi / 2))) *
          ((1 + t ^ 2) ^ (s₁.re / 2) * (1 + t ^ 2) ^ (s₂.re / 2)) := by ring
    _ = C * (1 + t ^ 2) ^ ((s₁ + s₂).re / 2) := by
        rw [← Real.exp_add, ← Real.rpow_add (by positivity)]
        congr 1; · dsimp only [C]; congr 1; ring
        · congr 1; simp only [add_re]; ring

/-- Commuted-argument variant of `Complex.integrable_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow`:
for `(s₁ + s₂).re < -1`, `t ↦ (1 + t * I) ^ s₁ * (1 - t * I) ^ s₂` is Lebesgue integrable on `ℝ`. -/
theorem integrable_one_add_mul_I_cpow_mul_one_sub_mul_I_cpow {s₁ s₂ : ℂ}
    (hs : (s₁ + s₂).re < -1) :
    Integrable (fun t : ℝ ↦ (1 + (t : ℂ) * I) ^ s₁ * (1 - (t : ℂ) * I) ^ s₂) :=
  (integrable_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow hs).congr
    (.of_forall fun t ↦ by dsimp only; rw [mul_comm (t : ℂ) I])

private lemma differentiableOn_integral_one_add_I_mul_cpow (s₂ : ℂ) :
    DifferentiableOn ℂ
      (fun s₁ : ℂ ↦ ∫ t : ℝ, (1 + I * (t : ℂ)) ^ s₁ * (1 - I * (t : ℂ)) ^ s₂)
      {s₁ : ℂ | s₁.re < -1 - s₂.re} := by
  intro s₀ (hs₀ : s₀.re < -1 - s₂.re)
  set m : ℝ := -1 - (s₀.re + s₂.re) with hm_def
  set δ : ℝ := m / 3 with hδ_def
  have hδ : 0 < δ := by linarith
  let F : ℂ → ℝ → ℂ := fun s₁ t ↦ (1 + I * (t : ℂ)) ^ s₁ * (1 - I * (t : ℂ)) ^ s₂
  let F' : ℂ → ℝ → ℂ := fun s₁ t ↦
    ((1 + I * (t : ℂ)) ^ s₁ * log (1 + I * (t : ℂ))) * (1 - I * (t : ℂ)) ^ s₂
  have hF_meas : ∀ᶠ s₁ in 𝓝 s₀, AEStronglyMeasurable (F s₁) volume :=
    .of_forall fun s₁ ↦ ((continuous_one_add_I_mul_cpow s₁).mul
      (continuous_one_sub_I_mul_cpow s₂)).aestronglyMeasurable
  have hF_int : Integrable (F s₀) volume :=
    integrable_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow (by simp; linarith)
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume :=
    (((continuous_one_add_I_mul_cpow s₀).mul continuous_log_one_add_I_mul).mul
      (continuous_one_sub_I_mul_cpow s₂)).aestronglyMeasurable
  set C : ℝ := (δ⁻¹ + Real.pi) * Real.exp ((|s₀.im| + δ + |s₂.im|) * (Real.pi / 2))
  have hderiv_bound : ∀ (t : ℝ), ∀ s₁ ∈ ball s₀ δ,
      ‖F' s₁ t‖ ≤ C * (1 + t ^ 2) ^ (-((1 + m / 3) / 2)) := by
    intro t s₁ hs₁
    have hdist : ‖s₁ - s₀‖ < δ := mem_ball_iff_norm.mp hs₁
    have hre : s₁.re ≤ s₀.re + δ := by
      have h1 := (abs_re_le_norm (s₁ - s₀)).trans hdist.le
      rw [sub_re] at h1; linarith [(abs_le.mp h1).2]
    have him : |s₁.im| ≤ |s₀.im| + δ := by
      have h1 := (abs_im_le_norm (s₁ - s₀)).trans hdist.le
      rw [sub_im] at h1; rw [abs_le]
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, neg_abs_le s₀.im,
        le_abs_self s₀.im]
    have hb1 : ‖(1 + I * (t : ℂ)) ^ s₁‖ ≤
        Real.exp ((|s₀.im| + δ) * (Real.pi / 2)) * (1 + t ^ 2) ^ ((s₀.re + δ) / 2) :=
      (norm_one_add_I_mul_cpow_le s₁ t).trans
        (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
          (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith))
          (Real.rpow_nonneg (by positivity) _) (by positivity))
    rw [norm_mul, norm_mul]
    calc ‖(1 + I * (t : ℂ)) ^ s₁‖ * ‖log (1 + I * (t : ℂ))‖ * ‖(1 - I * (t : ℂ)) ^ s₂‖
        ≤ (Real.exp ((|s₀.im| + δ) * (Real.pi / 2)) * (1 + t ^ 2) ^ ((s₀.re + δ) / 2)) *
            ((δ⁻¹ + Real.pi) * (1 + t ^ 2) ^ (δ / 2)) *
            (Real.exp (|s₂.im| * (Real.pi / 2)) * (1 + t ^ 2) ^ (s₂.re / 2)) :=
          mul_le_mul (mul_le_mul hb1 (norm_log_one_add_I_mul_le hδ t)
            (norm_nonneg _) (by positivity))
            (norm_one_sub_I_mul_cpow_le s₂ t) (norm_nonneg _) (by positivity)
      _ = ((δ⁻¹ + Real.pi) *
            (Real.exp ((|s₀.im| + δ) * (Real.pi / 2)) * Real.exp (|s₂.im| * (Real.pi / 2)))) *
            (((1 + t ^ 2) ^ ((s₀.re + δ) / 2) * (1 + t ^ 2) ^ (δ / 2)) *
              (1 + t ^ 2) ^ (s₂.re / 2)) := by ring
      _ = C * (1 + t ^ 2) ^ (-((1 + m / 3) / 2)) := by
          rw [← Real.exp_add, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          congr 2; · congr 2; ring
          · linarith [hm_def, hδ_def]
  have hbound_int : Integrable (fun t : ℝ ↦ C * (1 + t ^ 2) ^ (-((1 + m / 3) / 2))) volume :=
    (TauCeti.integrable_one_add_sq_rpow (by linarith)).const_mul C
  have hdiff : ∀ (t : ℝ), ∀ s₁ ∈ ball s₀ δ, HasDerivAt (F · t) (F' s₁ t) s₁ := fun t s₁ _ ↦
    (hasStrictDerivAt_const_cpow (Or.inl (one_add_I_mul_ne_zero t))).hasDerivAt.mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ hδ) hF_meas hF_int
    hF'_meas (.of_forall hderiv_bound) hbound_int
    (.of_forall hdiff)).2.differentiableAt.differentiableWithinAt

end IntegrabilityAndHolomorphicity

section RealLineEvaluation

private def laplaceGammaProfile (α : ℝ) : ℝ → ℂ :=
  Set.indicator (Ioi (0 : ℝ)) fun u : ℝ ↦ ((Real.exp (-u) * u ^ (α - 1) : ℝ) : ℂ)

private lemma integrable_laplaceGammaProfile {α : ℝ} (hα : 0 < α) :
    Integrable (laplaceGammaProfile α) volume :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent hα).ofReal

private lemma memLp_two_laplaceGammaProfile {α : ℝ} (hα : 1 / 2 < α) :
    MemLp (laplaceGammaProfile α) 2 volume := by
  have hmeas := (integrable_laplaceGammaProfile (by linarith)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hc := (integrableOn_exp_neg_mul_rpow (α := 2 * α - 1) (z := 2)
    (by linarith) (by norm_num)).norm
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr hc).congr (.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · have hu0 : 0 < u := hu
    rw [Set.indicator_of_mem hu, laplaceGammaProfile, Set.indicator_of_mem hu, norm_mul, norm_exp,
      norm_real, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hu0.le _)),
      mul_pow, ← Real.exp_natCast_mul, ← Real.rpow_natCast (u ^ (α - 1)) 2, ← Real.rpow_mul hu0.le]
    congr 2
    · simp
    · push_cast; ring
  · simp [laplaceGammaProfile, hu]

private lemma fourier_laplaceGammaProfile {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    𝓕 (laplaceGammaProfile α) ξ =
      (1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) ^ (-(α : ℂ)) * (Real.Gamma α : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hind : (fun u : ℝ ↦ exp ((↑(-2 * Real.pi * u * ξ) : ℂ) * I) • laplaceGammaProfile α u) =
      Set.indicator (Ioi (0 : ℝ)) (fun u : ℝ ↦
        exp (-((1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)) := by
    ext u
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · rw [laplaceGammaProfile, Set.indicator_of_mem hu, Set.indicator_of_mem hu, smul_eq_mul,
        ofReal_mul (Real.exp (-u)), ofReal_exp, ← mul_assoc, ← exp_add]
      congr 2; push_cast; ring
    · simp [laplaceGammaProfile, hu]
  rw [hind, integral_indicator measurableSet_Ioi, integral_exp_neg_mul_rpow_eq hα (by simp),
    cpow_def_of_ne_zero (one_add_I_mul_ne_zero (2 * Real.pi * ξ)),
    mul_comm (log (1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)))]

private lemma integral_one_add_I_mul_cpow_of_neg_ofReal {α₁ α₂ : ℝ}
    (hα₁ : 1 / 2 < α₁) (hα₂ : 1 / 2 < α₂) :
    ∫ t : ℝ, (1 + I * (t : ℂ)) ^ (-(α₁ : ℂ)) * (1 - I * (t : ℂ)) ^ (-(α₂ : ℂ)) =
      (Real.pi : ℂ) * (2 : ℂ) ^ (-(α₁ : ℂ) + -(α₂ : ℂ) + 2) *
        Gamma (- -(α₁ : ℂ) - -(α₂ : ℂ) - 1) / (Gamma (- -(α₁ : ℂ)) * Gamma (- -(α₂ : ℂ))) := by
  let f₁ := laplaceGammaProfile α₁
  let f₂ := laplaceGammaProfile α₂
  have hf₁_int := integrable_laplaceGammaProfile (by linarith : 0 < α₁)
  have hf₁_l2 := memLp_two_laplaceGammaProfile hα₁
  have hf₂_int := integrable_laplaceGammaProfile (by linarith : 0 < α₂)
  have hf₂_l2 := memLp_two_laplaceGammaProfile hα₂
  have hplanch : (∫ ξ : ℝ, ⟪𝓕 f₂ ξ, 𝓕 f₁ ξ⟫_ℂ) = ∫ u : ℝ, ⟪f₂ u, f₁ u⟫_ℂ := by
    have h1 : ⟪𝓕 (hf₂_l2.toLp f₂), 𝓕 (hf₁_l2.toLp f₁)⟫_ℂ = ∫ ξ : ℝ, ⟪𝓕 f₂ ξ, 𝓕 f₁ ξ⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hf₂_int.coeFn_fourier_toLp hf₂_l2, hf₁_int.coeFn_fourier_toLp hf₁_l2]
        with ξ h₂ h₁; rw [h₂, h₁]
    have h2 : ⟪hf₂_l2.toLp f₂, hf₁_l2.toLp f₁⟫_ℂ = ∫ u : ℝ, ⟪f₂ u, f₁ u⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hf₂_l2.coeFn_toLp, hf₁_l2.coeFn_toLp] with u h₂ h₁; rw [h₂, h₁]
    rw [← h1, ← h2, Lp.inner_fourier_eq]
  have hlhs : (∫ ξ : ℝ, ⟪𝓕 f₂ ξ, 𝓕 f₁ ξ⟫_ℂ) =
      ((Real.Gamma α₁ * Real.Gamma α₂ : ℝ) : ℂ) * (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, (1 + I * (t : ℂ)) ^ (-(α₁ : ℂ)) * (1 - I * (t : ℂ)) ^ (-(α₂ : ℂ)) := by
    have hcongr : (fun ξ : ℝ ↦ ⟪𝓕 f₂ ξ, 𝓕 f₁ ξ⟫_ℂ) = fun ξ : ℝ ↦
        ((Real.Gamma α₁ * Real.Gamma α₂ : ℝ) : ℂ) *
          ((1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) ^ (-(α₁ : ℂ)) *
            (1 - I * ((2 * Real.pi * ξ : ℝ) : ℂ)) ^ (-(α₂ : ℂ))) := by
      ext ξ; dsimp only [f₁, f₂]
      rw [fourier_laplaceGammaProfile (by linarith), fourier_laplaceGammaProfile (by linarith),
        RCLike.inner_apply, map_mul, conj_ofReal]
      have harg := slitPlane_arg_ne_pi (one_add_I_mul_mem_slitPlane (2 * Real.pi * ξ))
      have hconj : (starRingEnd ℂ) ((1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) ^ (-(α₂ : ℂ))) =
          (1 - I * ((2 * Real.pi * ξ : ℝ) : ℂ)) ^ (-(α₂ : ℂ)) := by
        simpa only [map_add, map_one, map_mul, conj_I, conj_ofReal, neg_mul, ← sub_eq_add_neg,
          map_neg] using (conj_cpow (1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) (-(α₂ : ℂ)) harg).symm
      rw [hconj, ofReal_mul (Real.Gamma α₁) (Real.Gamma α₂)]; ring
    rw [hcongr, integral_const_mul]
    have hscale := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ (-(α₁ : ℂ)) * (1 - I * (t : ℂ)) ^ (-(α₂ : ℂ)))
      (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos), Complex.real_smul, ofReal_inv, ofReal_mul,
      ofReal_ofNat] at hscale
    rw [hscale]; ring
  have hrhs : (∫ u : ℝ, ⟪f₂ u, f₁ u⟫_ℂ) =
      (((2 : ℝ) ^ (-(α₁ + α₂ - 1)) * Real.Gamma (α₁ + α₂ - 1) : ℝ) : ℂ) := by
    have hind : (fun u : ℝ ↦ ⟪f₂ u, f₁ u⟫_ℂ) = Set.indicator (Ioi (0 : ℝ))
        (fun u : ℝ ↦ ((u ^ (α₁ + α₂ - 2) * Real.exp (-2 * u) : ℝ) : ℂ)) := by
      ext u
      by_cases hu : u ∈ Ioi (0 : ℝ)
      · have hu0 : 0 < u := hu
        dsimp only [f₁, f₂]
        rw [laplaceGammaProfile, laplaceGammaProfile, Set.indicator_of_mem hu,
          Set.indicator_of_mem hu, Set.indicator_of_mem hu, RCLike.inner_apply, conj_ofReal,
          ← ofReal_mul]
        congr 1
        have hexp : Real.exp (-u) * Real.exp (-u) = Real.exp (-2 * u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpow : u ^ (α₁ - 1) * u ^ (α₂ - 1) = u ^ (α₁ + α₂ - 2) := by
          rw [← Real.rpow_add hu0]; congr 1; ring
        calc _ = (u ^ (α₁ - 1) * u ^ (α₂ - 1)) * (Real.exp (-u) * Real.exp (-u)) := by ring
          _ = u ^ (α₁ + α₂ - 2) * Real.exp (-2 * u) := by rw [hexp, hpow]
      · simp [f₁, f₂, laplaceGammaProfile, hu]
    rw [hind, integral_indicator measurableSet_Ioi, integral_complex_ofReal]
    have hgamma := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := α₁ + α₂ - 2) (b := 2)
      zero_lt_one (by linarith) two_pos
    have hcongr : (∫ x in Ioi (0 : ℝ), x ^ (α₁ + α₂ - 2) * Real.exp (-2 * x)) =
        ∫ x in Ioi (0 : ℝ), x ^ (α₁ + α₂ - 2) * Real.exp (-2 * x ^ (1 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_one]
    rw [hcongr, hgamma, show α₁ + α₂ - 2 + 1 = α₁ + α₂ - 1 by ring]; simp
  rw [hlhs, hrhs] at hplanch
  have hΓ₁_ne : Gamma (α₁ : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓ₂_ne : Gamma (α₂ : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [neg_neg]
  rw [ofReal_mul (Real.Gamma α₁) (Real.Gamma α₂),
    ofReal_mul ((2 : ℝ) ^ (-(α₁ + α₂ - 1))) (Real.Gamma (α₁ + α₂ - 1)),
    ← Gamma_ofReal α₁, ← Gamma_ofReal α₂, ← Gamma_ofReal (α₁ + α₂ - 1),
    ofReal_cpow two_pos.le] at hplanch
  rw [show (α₁ : ℂ) - -(α₂ : ℂ) - 1 = ((α₁ + α₂ - 1 : ℝ) : ℂ) by push_cast; ring]
  push_cast at hplanch ⊢
  have hpow2 : (2 : ℂ) * (2 : ℂ) ^ (-(α₁ : ℂ) - (α₂ : ℂ) + 1) =
      (2 : ℂ) ^ (-(α₁ : ℂ) + -(α₂ : ℂ) + 2) := by
    rw [show -(α₁ : ℂ) + -(α₂ : ℂ) + 2 = (1 : ℂ) + (-(α₁ : ℂ) - (α₂ : ℂ) + 1) by ring,
      cpow_add (1 : ℂ) (-(α₁ : ℂ) - (α₂ : ℂ) + 1) two_ne_zero, cpow_one]
  rw [eq_div_iff (mul_ne_zero hΓ₁_ne hΓ₂_ne)]
  have hmul := congrArg ((2 * Real.pi : ℂ) * ·) hplanch
  have hcancel : (2 * Real.pi : ℂ) *
      ((Gamma (α₁ : ℂ) * Gamma (α₂ : ℂ)) * (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, (1 + I * (t : ℂ)) ^ (-(α₁ : ℂ)) * (1 - I * (t : ℂ)) ^ (-(α₂ : ℂ))) =
      (∫ t : ℝ, (1 + I * (t : ℂ)) ^ (-(α₁ : ℂ)) * (1 - I * (t : ℂ)) ^ (-(α₂ : ℂ))) *
        (Gamma (α₁ : ℂ) * Gamma (α₂ : ℂ)) := by field_simp [h2pi_ne]
  rw [hcancel, show -((α₁ : ℂ) + (α₂ : ℂ) - 1) = -(α₁ : ℂ) - (α₂ : ℂ) + 1 by ring] at hmul
  rw [hmul, ← hpow2]; ring

private lemma differentiableOn_cauchyBetaRHS_left (s₂ : ℂ) :
    DifferentiableOn ℂ
      (fun s₁ : ℂ ↦ (Real.pi : ℂ) * (2 : ℂ) ^ (s₁ + s₂ + 2) * Gamma (-s₁ - s₂ - 1) /
        (Gamma (-s₁) * Gamma (-s₂)))
      {s₁ : ℂ | s₁.re < -1 - s₂.re} := by
  have heq : (fun s₁ : ℂ ↦ (Real.pi : ℂ) * (2 : ℂ) ^ (s₁ + s₂ + 2) * Gamma (-s₁ - s₂ - 1) /
        (Gamma (-s₁) * Gamma (-s₂))) =
      fun s₁ : ℂ ↦ ((Real.pi : ℂ) * (Gamma (-s₂))⁻¹) *
        ((2 : ℂ) ^ (s₁ + s₂ + 2) * Gamma (-s₁ - s₂ - 1) * (Gamma (-s₁))⁻¹) := by
    ext s₁; rw [div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  intro s₁ (hs₁ : s₁.re < -1 - s₂.re)
  have h_nonpole : ∀ m : ℕ, -s₁ - s₂ - 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [sub_re, neg_re, one_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (z + s₂ + 2)) s₁ :=
    (((differentiableAt_id.add_const s₂).add_const 2).const_cpow (Or.inl two_ne_zero))
  have hd_gamma : DifferentiableAt ℂ (fun z : ℂ ↦ Gamma (-z - s₂ - 1)) s₁ :=
    (differentiableAt_Gamma _ h_nonpole).comp s₁
      (((differentiableAt_id.neg).sub_const s₂).sub_const 1)
  have hd_inv : DifferentiableAt ℂ (fun z : ℂ ↦ (Gamma (-z))⁻¹) s₁ :=
    (differentiable_one_div_Gamma.comp differentiable_neg).differentiableAt
  exact ((differentiableAt_const _).mul ((hd_pow.mul hd_gamma).mul hd_inv)).differentiableWithinAt

private lemma integral_one_add_I_mul_cpow_swap (s₁ s₂ : ℂ) :
    (∫ t : ℝ, (1 + I * (t : ℂ)) ^ s₁ * (1 - I * (t : ℂ)) ^ s₂) =
      ∫ t : ℝ, (1 + I * (t : ℂ)) ^ s₂ * (1 - I * (t : ℂ)) ^ s₁ := by
  rw [← MeasureTheory.integral_neg_eq_self
    (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ s₂ * (1 - I * (t : ℂ)) ^ s₁)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; push_cast; rw [mul_comm]; congr 2 <;> ring

private lemma eq_of_differentiableOn_halfSpace_re_lt {r : ℝ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {w : ℂ | w.re < r})
    (hg : DifferentiableOn ℂ g {w : ℂ | w.re < r})
    {α₀ : ℝ} (hα₀ : -α₀ < r) (hreal : ∀ α : ℝ, α₀ < α → f (-(α : ℂ)) = g (-(α : ℂ)))
    {z : ℂ} (hz : z.re < r) : f z = g z := by
  let U : Set ℂ := {w : ℂ | w.re < r}
  have hU_open : IsOpen U := isOpen_lt continuous_re continuous_const
  have hmem0 : -(α₀ : ℂ) ∈ U := by change (-(α₀ : ℂ)).re < r; simpa using hα₀
  have hclos : -(α₀ : ℂ) ∈ closure ({w : ℂ | f w = g w} \ {-(α₀ : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ -(((α₀ + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ)) : ℂ), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · exact hreal _ (lt_add_of_pos_right α₀ (by positivity))
    · simp only [mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp only [neg_re, ofReal_re] at hre
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    · have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hcont : Continuous (fun x : ℝ ↦ -(((α₀ + x : ℝ)) : ℂ)) := by fun_prop
      have hcomp := (hcont.tendsto 0).comp hinv
      rw [add_zero] at hcomp; exact hcomp.congr fun _ ↦ rfl
  exact (hf.analyticOnNhd hU_open).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd hU_open) (convex_halfSpace_re_lt r).isPreconnected hmem0 hclos hz

private lemma integral_one_add_I_mul_cpow_of_neg_ofReal_right {s₁ : ℂ} {α₂ : ℝ}
    (hα₂ : 1 / 2 < α₂) (hs₁ : s₁.re < α₂ - 1) :
    ∫ t : ℝ, (1 + I * (t : ℂ)) ^ s₁ * (1 - I * (t : ℂ)) ^ (-(α₂ : ℂ)) =
      (Real.pi : ℂ) * (2 : ℂ) ^ (s₁ + -(α₂ : ℂ) + 2) *
        Gamma (-s₁ - -(α₂ : ℂ) - 1) / (Gamma (-s₁) * Gamma (- -(α₂ : ℂ))) :=
  eq_of_differentiableOn_halfSpace_re_lt
    (differentiableOn_integral_one_add_I_mul_cpow (-(α₂ : ℂ)))
    (differentiableOn_cauchyBetaRHS_left (-(α₂ : ℂ)))
    (α₀ := 1) (by simp; linarith)
    (fun α hα ↦ integral_one_add_I_mul_cpow_of_neg_ofReal (by linarith) hα₂)
    (by simp; linarith)

/-- **Cauchy's asymmetric Beta integral on `ℝ`**: for all complex parameters `s₁, s₂` satisfying
`(s₁ + s₂).re < -1`,
$$\int_{-\infty}^{\infty} (1 + it)^{s_1}(1 - it)^{s_2}\,dt
  = \frac{\pi\,2^{s_1 + s_2 + 2}\,\Gamma(-s_1 - s_2 - 1)}{\Gamma(-s_1)\,\Gamma(-s_2)}.$$ -/
theorem integral_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow {s₁ s₂ : ℂ}
    (hs : (s₁ + s₂).re < -1) :
    ∫ t : ℝ, (1 + I * (t : ℂ)) ^ s₁ * (1 - I * (t : ℂ)) ^ s₂ =
      (Real.pi : ℂ) * (2 : ℂ) ^ (s₁ + s₂ + 2) * Gamma (-s₁ - s₂ - 1) /
        (Gamma (-s₁) * Gamma (-s₂)) := by
  have heq := eq_of_differentiableOn_halfSpace_re_lt
    (differentiableOn_integral_one_add_I_mul_cpow s₁)
    (differentiableOn_cauchyBetaRHS_left s₁)
    (α₀ := max 1 (2 + s₁.re))
    (by linarith [le_max_right 1 (2 + s₁.re)])
    (fun α hα ↦ by
      have h1 : 1 < α := lt_of_le_of_lt (le_max_left _ _) hα
      have h2 : 2 + s₁.re < α := lt_of_le_of_lt (le_max_right _ _) hα
      rw [← integral_one_add_I_mul_cpow_swap s₁ (-(α : ℂ)),
        integral_one_add_I_mul_cpow_of_neg_ofReal_right (by linarith) (by linarith),
        show s₁ + -(α : ℂ) + 2 = -(α : ℂ) + s₁ + 2 by ring,
        show -s₁ - -(α : ℂ) - 1 = - -(α : ℂ) - s₁ - 1 by ring,
        mul_comm (Gamma (-s₁))])
    (z := s₂) (by simp only [add_re] at hs; linarith)
  rw [integral_one_add_I_mul_cpow_swap, heq,
    show s₂ + s₁ + 2 = s₁ + s₂ + 2 by ring,
    show -s₂ - s₁ - 1 = -s₁ - s₂ - 1 by ring,
    mul_comm (Gamma (-s₂)) (Gamma (-s₁))]

/-- Commuted-argument variant of `Complex.integral_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow`:
for `(s₁ + s₂).re < -1`,
`∫ t : ℝ, (1 + t * I) ^ s₁ * (1 - t * I) ^ s₂ =
  π * 2 ^ (s₁ + s₂ + 2) * Gamma (-s₁ - s₂ - 1) / (Gamma (-s₁) * Gamma (-s₂))`. -/
theorem integral_one_add_mul_I_cpow_mul_one_sub_mul_I_cpow {s₁ s₂ : ℂ}
    (hs : (s₁ + s₂).re < -1) :
    ∫ t : ℝ, (1 + (t : ℂ) * I) ^ s₁ * (1 - (t : ℂ) * I) ^ s₂ =
      (Real.pi : ℂ) * (2 : ℂ) ^ (s₁ + s₂ + 2) * Gamma (-s₁ - s₂ - 1) /
        (Gamma (-s₁) * Gamma (-s₂)) := by
  rw [← integral_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow hs]
  exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [mul_comm (t : ℂ) I])

end RealLineEvaluation

section TrigonometricCauchyBeta

private lemma log_one_add_I_mul_tan {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    log (1 + I * (Real.tan θ : ℂ)) = -(Real.log (Real.cos θ) : ℂ) + I * (θ : ℂ) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcos.ne'
  have hexp : exp (-(Real.log (Real.cos θ) : ℂ) + I * (θ : ℂ)) = 1 + I * (Real.tan θ : ℂ) := by
    rw [exp_add, ← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log hcos,
      show I * (θ : ℂ) = (θ : ℂ) * I by ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      ofReal_inv, Real.tan_eq_sin_div_cos, ofReal_div]
    field_simp [hcos_ne]
  rw [← hexp]
  exact log_exp (by simp; linarith [hθ.1, Real.pi_pos]) (by simp; linarith [hθ.2, Real.pi_pos])

private lemma log_one_sub_I_mul_tan {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    log (1 - I * (Real.tan θ : ℂ)) = -(Real.log (Real.cos θ) : ℂ) - I * (θ : ℂ) := by
  have h := log_one_add_I_mul_tan (θ := -θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [Real.tan_neg, Real.cos_neg, ofReal_neg] at h
  simpa [sub_eq_add_neg, mul_neg] using h

private lemma tan_jacobian_cpow_eq (a b : ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    |(1 / Real.cos θ ^ 2 : ℝ)| •
        ((1 + I * (Real.tan θ : ℂ)) ^ (-((a - b) / 2 + 1)) *
          (1 - I * (Real.tan θ : ℂ)) ^ (-((a + b) / 2 + 1))) =
      (Real.cos θ : ℂ) ^ a * exp (I * b * (θ : ℂ)) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcos.ne'
  have hlog_cos : log (Real.cos θ : ℂ) = (Real.log (Real.cos θ) : ℂ) := (ofReal_log hcos.le).symm
  rw [abs_of_pos (by positivity), Complex.real_smul,
    cpow_def_of_ne_zero (one_add_I_mul_ne_zero (Real.tan θ)),
    cpow_def_of_ne_zero (one_sub_I_mul_ne_zero (Real.tan θ)),
    log_one_add_I_mul_tan hθ, log_one_sub_I_mul_tan hθ,
    cpow_def_of_ne_zero hcos_ne, hlog_cos]
  have hjac : ((1 / Real.cos θ ^ 2 : ℝ) : ℂ) = exp (-2 * (Real.log (Real.cos θ) : ℂ)) := by
    rw [show (1 / Real.cos θ ^ 2 : ℝ) = Real.exp (-2 * Real.log (Real.cos θ)) by
      rw [show -2 * Real.log (Real.cos θ) = -(2 * Real.log (Real.cos θ)) by ring, Real.exp_neg,
        show (2 : ℝ) * Real.log (Real.cos θ) = Real.log (Real.cos θ ^ 2) by
          rw [Real.log_pow]; push_cast; rfl,
        Real.exp_log (pow_pos hcos 2), one_div], ofReal_exp]
    push_cast; rfl
  rw [hjac, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring

private lemma image_tan_Ioo_neg_pi_div_two :
    Real.tan '' Ioo (-Real.pi / 2) (Real.pi / 2) = univ := by
  rw [neg_div]; exact Real.image_tan_Ioo

private lemma injOn_tan_Ioo_neg_pi_div_two :
    InjOn Real.tan (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  rw [neg_div]; exact Real.injOn_tan

private lemma hasDerivWithinAt_tan_Ioo_neg_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivWithinAt Real.tan (1 / Real.cos θ ^ 2) (Ioo (-Real.pi / 2) (Real.pi / 2)) θ :=
  (Real.hasDerivAt_tan_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).hasDerivWithinAt

/-- Lebesgue integrability on `(-π / 2, π / 2)` of the trigonometric Cauchy–Beta integrand
`θ ↦ (Real.cos θ : ℂ) ^ a * exp (I * b * θ)` whenever `-1 < a.re`. -/
theorem integrableOn_Ioo_cos_cpow_mul_exp {a b : ℂ} (ha : -1 < a.re) :
    IntegrableOn (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ a * exp (I * b * (θ : ℂ)))
      (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  set s₁ : ℂ := -((a - b) / 2 + 1)
  set s₂ : ℂ := -((a + b) / 2 + 1)
  have hs : (s₁ + s₂).re < -1 := by
    have hsum : s₁ + s₂ = -a - 2 := by dsimp only [s₁, s₂]; ring
    rw [hsum]; simp; linarith
  have hint_univ : IntegrableOn
      (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ s₁ * (1 - I * (t : ℂ)) ^ s₂)
      (Real.tan '' Ioo (-Real.pi / 2) (Real.pi / 2)) := by
    rw [image_tan_Ioo_neg_pi_div_two, integrableOn_univ]
    exact integrable_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow hs
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun _ hθ ↦ hasDerivWithinAt_tan_Ioo_neg_pi_div_two hθ) injOn_tan_Ioo_neg_pi_div_two _).mp
    hint_univ
  exact hpull.congr_fun (fun θ hθ ↦ tan_jacobian_cpow_eq a b hθ) measurableSet_Ioo

/-- **Trigonometric Cauchy–Beta integral**: for all `a, b : ℂ` with `-1 < a.re`,
$$\int_{-\pi/2}^{\pi/2} (\cos\theta)^a e^{ib\theta}\,d\theta
  = \frac{\pi\,2^{-a}\,\Gamma(a + 1)}
         {\Gamma\!\bigl(\frac{a + b}{2} + 1\bigr)\,\Gamma\!\bigl(\frac{a - b}{2} + 1\bigr)}.$$ -/
theorem integral_Ioo_cos_cpow_mul_exp {a b : ℂ} (ha : -1 < a.re) :
    ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), (Real.cos θ : ℂ) ^ a * exp (I * b * (θ : ℂ)) =
      (Real.pi : ℂ) * (2 : ℂ) ^ (-a) * Gamma (a + 1) /
        (Gamma ((a + b) / 2 + 1) * Gamma ((a - b) / 2 + 1)) := by
  set s₁ : ℂ := -((a - b) / 2 + 1)
  set s₂ : ℂ := -((a + b) / 2 + 1)
  have hs : (s₁ + s₂).re < -1 := by
    have hsum : s₁ + s₂ = -a - 2 := by dsimp only [s₁, s₂]; ring
    rw [hsum]; simp; linarith
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hθ ↦ hasDerivWithinAt_tan_Ioo_neg_pi_div_two hθ) injOn_tan_Ioo_neg_pi_div_two
    (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ s₁ * (1 - I * (t : ℂ)) ^ s₂)
  rw [image_tan_Ioo_neg_pi_div_two, Measure.restrict_univ,
    setIntegral_congr_fun measurableSet_Ioo (fun θ hθ ↦ tan_jacobian_cpow_eq a b hθ),
    integral_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow hs] at hcov
  rw [← hcov, show s₁ + s₂ + 2 = -a by dsimp only [s₁, s₂]; ring,
    show -s₁ - s₂ - 1 = a + 1 by dsimp only [s₁, s₂]; ring,
    show -s₁ = (a - b) / 2 + 1 by dsimp only [s₁]; ring,
    show -s₂ = (a + b) / 2 + 1 by dsimp only [s₂]; ring,
    mul_comm (Gamma ((a - b) / 2 + 1))]

end TrigonometricCauchyBeta

section CauchyBetaKernel

/-- Rank-one Cauchy–Beta (Gindikin–Karpelevich) kernel
`c(z, ν) = π * 2 ^ (2 - 2 * z) * Gamma (2 * z - 1) / (Gamma (z + ν) * Gamma (z - ν))`. -/
@[expose] def cauchyBetaKernel (z ν : ℂ) : ℂ :=
  (Real.pi : ℂ) * (2 : ℂ) ^ (2 - 2 * z) * Gamma (2 * z - 1) / (Gamma (z + ν) * Gamma (z - ν))

/-- Definitional unfolding of `Complex.cauchyBetaKernel`. -/
theorem cauchyBetaKernel_def (z ν : ℂ) :
    cauchyBetaKernel z ν =
      (Real.pi : ℂ) * (2 : ℂ) ^ (2 - 2 * z) * Gamma (2 * z - 1) /
        (Gamma (z + ν) * Gamma (z - ν)) :=
  rfl

/-- Parity of `Complex.cauchyBetaKernel` in its spectral shift parameter `ν`. -/
@[simp, grind =]
theorem cauchyBetaKernel_neg (z ν : ℂ) : cauchyBetaKernel z (-ν) = cauchyBetaKernel z ν := by
  rw [cauchyBetaKernel_def, cauchyBetaKernel_def, show z + -ν = z - ν by ring,
    show z - -ν = z + ν by ring, mul_comm (Gamma (z - ν)) (Gamma (z + ν))]

/-- Lebesgue integrability of the symmetric Cauchy–Beta integrand
`t ↦ (1 - I * t) ^ (-z - ν) * (1 + I * t) ^ (-z + ν)` on `ℝ` whenever `1 / 2 < z.re`. -/
theorem integrable_cauchyBetaKernel {z ν : ℂ} (hz : 1 / 2 < z.re) :
    Integrable (fun t : ℝ ↦ (1 - I * (t : ℂ)) ^ (-z - ν) * (1 + I * (t : ℂ)) ^ (-z + ν)) :=
  (integrable_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow
    (s₁ := -z + ν) (s₂ := -z - ν) (by simp; linarith)).congr (.of_forall fun _ ↦ mul_comm _ _)

/-- Full-line integral representation of `Complex.cauchyBetaKernel`: for `1 / 2 < z.re` and any
`ν : ℂ`, `∫ t : ℝ, (1 - I * t) ^ (-z - ν) * (1 + I * t) ^ (-z + ν) = cauchyBetaKernel z ν`. -/
theorem integral_cauchyBetaKernel {z ν : ℂ} (hz : 1 / 2 < z.re) :
    ∫ t : ℝ, (1 - I * (t : ℂ)) ^ (-z - ν) * (1 + I * (t : ℂ)) ^ (-z + ν) =
      cauchyBetaKernel z ν := by
  have hcomm : (∫ t : ℝ, (1 - I * (t : ℂ)) ^ (-z - ν) * (1 + I * (t : ℂ)) ^ (-z + ν)) =
      ∫ t : ℝ, (1 + I * (t : ℂ)) ^ (-z + ν) * (1 - I * (t : ℂ)) ^ (-z - ν) :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [hcomm, integral_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow (by simp; linarith),
    cauchyBetaKernel_def, show -z + ν + (-z - ν) + 2 = 2 - 2 * z by ring,
    show -(-z + ν) - (-z - ν) - 1 = 2 * z - 1 by ring,
    show -(-z + ν) = z - ν by ring, show -(-z - ν) = z + ν by ring,
    mul_comm (Gamma (z - ν))]

/-- Legendre duplication evaluation of `Complex.cauchyBetaKernel` at `ν = 0`: away from poles of
`Gamma (2 * z - 1)` (`∀ k : ℕ, 2 * z - 1 ≠ -k`),
`cauchyBetaKernel z 0 = √π * Gamma (z - 1 / 2) / Gamma z`. -/
theorem cauchyBetaKernel_zero {z : ℂ} (hz : ∀ k : ℕ, 2 * z - 1 ≠ -(k : ℂ)) :
    cauchyBetaKernel z 0 = (Real.sqrt Real.pi : ℂ) * Gamma (z - 1 / 2) / Gamma z := by
  have hz_ne : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m hm ↦
    hz (2 * m + 1) (by rw [hm]; push_cast; ring)
  have hΓz : Gamma z ≠ 0 := Gamma_ne_zero hz_ne
  have hdup := Gamma_mul_Gamma_add_half (z - 1 / 2)
  rw [show z - 1 / 2 + 1 / 2 = z by ring, show 2 * (z - 1 / 2) = 2 * z - 1 by ring,
    show 1 - (2 * z - 1) = 2 - 2 * z by ring] at hdup
  have hpi : ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) = (Real.pi : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hnum : (Real.pi : ℂ) * (2 : ℂ) ^ (2 - 2 * z) * Gamma (2 * z - 1) =
      (Real.sqrt Real.pi : ℂ) * Gamma (z - 1 / 2) * Gamma z := by
    calc (Real.pi : ℂ) * (2 : ℂ) ^ (2 - 2 * z) * Gamma (2 * z - 1)
        = (Real.sqrt Real.pi : ℂ) *
            (Gamma (2 * z - 1) * (2 : ℂ) ^ (2 - 2 * z) * (Real.sqrt Real.pi : ℂ)) := by
          linear_combination (2 : ℂ) ^ (2 - 2 * z) * Gamma (2 * z - 1) * hpi.symm
      _ = (Real.sqrt Real.pi : ℂ) * (Gamma (z - 1 / 2) * Gamma z) := by rw [hdup]
      _ = (Real.sqrt Real.pi : ℂ) * Gamma (z - 1 / 2) * Gamma z := by ring
  rw [cauchyBetaKernel_def, add_zero, sub_zero, hnum, mul_div_mul_right _ _ hΓz]

private lemma sin_pi_mul_add_intCast_mul_sub_intCast (z : ℂ) (n : ℤ) :
    sin (Real.pi * (z + (n : ℂ))) * sin (Real.pi * (z - (n : ℂ))) = sin (Real.pi * z) ^ 2 := by
  have hshift : ∀ k : ℤ, sin (Real.pi * z + (k : ℂ) * Real.pi) =
      (-1 : ℂ) ^ k * sin (Real.pi * z) := fun k ↦ by
    rw [sin_add, show (k : ℂ) * Real.pi = (((k : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cos, ← ofReal_sin, Real.cos_int_mul_pi, Real.sin_int_mul_pi, ofReal_zero,
      mul_zero, add_zero, ofReal_zpow, ofReal_neg, ofReal_one, mul_comm]
  rw [show (Real.pi : ℂ) * (z + (n : ℂ)) = Real.pi * z + (n : ℂ) * Real.pi by ring,
    show (Real.pi : ℂ) * (z - (n : ℂ)) = Real.pi * z + ((-n : ℤ) : ℂ) * Real.pi by
      push_cast; ring,
    hshift n, hshift (-n), zpow_neg]
  have h1 : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n)⁻¹ = 1 :=
    mul_inv_cancel₀ (zpow_ne_zero n (by norm_num))
  linear_combination sin (Real.pi * z) ^ 2 * h1

/-- Integer-shift reflection product for `Complex.cauchyBetaKernel`: away from integers and
half-integers (`∀ k : ℤ, z ≠ k` and `∀ k : ℤ, z - 1 / 2 ≠ k`), for every `n : ℤ`,
`cauchyBetaKernel z n * cauchyBetaKernel (1 - z) n =
  π * (Gamma (z - 1 / 2) / Gamma z) * (Gamma (1 / 2 - z) / Gamma (1 - z))`. -/
theorem cauchyBetaKernel_intCast_mul_one_sub {z : ℂ} {n : ℤ} (hz : ∀ k : ℤ, z ≠ (k : ℂ))
    (hz' : ∀ k : ℤ, z - 1 / 2 ≠ (k : ℂ)) :
    cauchyBetaKernel z n * cauchyBetaKernel (1 - z) n =
      (Real.pi : ℂ) * (Gamma (z - 1 / 2) / Gamma z) *
        (Gamma (1 / 2 - z) / Gamma (1 - z)) := by
  have hz_np : ∀ k : ℕ, 2 * z - 1 ≠ -(k : ℂ) := by
    intro k hk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact hz' (-(m : ℤ)) (by push_cast at hk ⊢; linear_combination hk / 2)
    · exact hz (-(m : ℤ)) (by push_cast at hk ⊢; linear_combination hk / 2)
  have h1z_np : ∀ k : ℕ, 2 * (1 - z) - 1 ≠ -(k : ℂ) := by
    intro k hk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact hz' (m : ℤ) (by push_cast at hk ⊢; linear_combination -hk / 2)
    · exact hz ((m : ℤ) + 1) (by push_cast at hk ⊢; linear_combination -hk / 2)
  have h0_eq : cauchyBetaKernel z 0 * cauchyBetaKernel (1 - z) 0 =
      (Real.pi : ℂ) * (Gamma (z - 1 / 2) / Gamma z) *
        (Gamma (1 / 2 - z) / Gamma (1 - z)) := by
    rw [cauchyBetaKernel_zero hz_np, cauchyBetaKernel_zero h1z_np,
      show (1 - z) - 1 / 2 = 1 / 2 - z by ring]
    have hpi : ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) = (Real.pi : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    calc ((Real.sqrt Real.pi : ℂ) * Gamma (z - 1 / 2) / Gamma z) *
          ((Real.sqrt Real.pi : ℂ) * Gamma (1 / 2 - z) / Gamma (1 - z))
        = ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) *
            (Gamma (z - 1 / 2) / Gamma z) * (Gamma (1 / 2 - z) / Gamma (1 - z)) := by ring
      _ = _ := by rw [hpi]
  rw [← h0_eq]
  have hden_eq : (Gamma (z + (n : ℂ)) * Gamma (z - (n : ℂ))) *
        (Gamma (1 - z + (n : ℂ)) * Gamma (1 - z - (n : ℂ))) =
      (Gamma z * Gamma z) * (Gamma (1 - z) * Gamma (1 - z)) := by
    calc (Gamma (z + (n : ℂ)) * Gamma (z - (n : ℂ))) *
          (Gamma (1 - z + (n : ℂ)) * Gamma (1 - z - (n : ℂ)))
        = (Gamma (z + (n : ℂ)) * Gamma (1 - (z + (n : ℂ)))) *
            (Gamma (z - (n : ℂ)) * Gamma (1 - (z - (n : ℂ)))) := by
          rw [show 1 - (z + (n : ℂ)) = 1 - z - (n : ℂ) by ring,
            show 1 - (z - (n : ℂ)) = 1 - z + (n : ℂ) by ring]; ring
      _ = ((Real.pi : ℂ) / sin (Real.pi * (z + (n : ℂ)))) *
            ((Real.pi : ℂ) / sin (Real.pi * (z - (n : ℂ)))) := by
          rw [Gamma_mul_Gamma_one_sub, Gamma_mul_Gamma_one_sub]
      _ = (Real.pi : ℂ) ^ 2 /
            (sin (Real.pi * (z + (n : ℂ))) * sin (Real.pi * (z - (n : ℂ)))) := by ring
      _ = ((Real.pi : ℂ) / sin (Real.pi * z)) ^ 2 := by
          rw [sin_pi_mul_add_intCast_mul_sub_intCast, div_pow]
      _ = (Gamma z * Gamma (1 - z)) ^ 2 := by rw [Gamma_mul_Gamma_one_sub]
      _ = (Gamma z * Gamma z) * (Gamma (1 - z) * Gamma (1 - z)) := by ring
  simp only [cauchyBetaKernel_def, add_zero, sub_zero]
  rw [div_mul_div_comm, div_mul_div_comm, hden_eq]

end CauchyBetaKernel

section MellinChebyshevIoo

private lemma image_cos_sq_Ioo :
    (fun θ : ℝ ↦ Real.cos θ ^ 2) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
  ext x; constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hcos_lt : Real.cos θ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
    exact ⟨pow_pos hcos_pos 2, by nlinarith⟩
  · intro hx
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hsq_lt : Real.sqrt x < 1 := (Real.sqrt_lt_sqrt hx.1.le hx.2).trans_eq Real.sqrt_one
    refine ⟨Real.arccos (Real.sqrt x), ⟨(Real.arccos_pos).mpr hsq_lt, ?_⟩, ?_⟩
    · rw [← Real.arccos_zero]
      exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, hsq_lt.le⟩ hsq_pos
    · dsimp only; rw [Real.cos_arccos (by linarith) hsq_lt.le, Real.sq_sqrt hx.1.le]

private lemma injOn_cos_sq_Ioo :
    InjOn (fun θ : ℝ ↦ Real.cos θ ^ 2) (Ioo (0 : ℝ) (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hc₁ : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩
  have hc₂ : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩
  have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
    nlinarith [sq_nonneg (Real.cos θ₁ - Real.cos θ₂), hc₁, hc₂]
  exact Real.strictAntiOn_cos.injOn ⟨hθ₁.1.le, by linarith [hθ₁.2, Real.pi_pos]⟩
    ⟨hθ₂.1.le, by linarith [hθ₂.2, Real.pi_pos]⟩ hcos_eq

private lemma hasDerivWithinAt_cos_sq_Ioo (θ : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.cos t ^ 2) (-2 * Real.cos θ * Real.sin θ)
      (Ioo (0 : ℝ) (Real.pi / 2)) θ :=
  (((hasDerivAt_pow 2 (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).congr_deriv
    (by ring)).hasDerivWithinAt

private lemma cos_sq_jacobian_integrand_eq (z : ℂ) (ν : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    |-2 * Real.cos θ * Real.sin θ| •
        (((Real.cos θ ^ 2 : ℝ) : ℂ) ^ (z - 1) *
          ((Real.sqrt (Real.cos θ ^ 2 * (1 - Real.cos θ ^ 2)) : ℝ) : ℂ)⁻¹ *
          (Real.cos (2 * ν * Real.arcsin (Real.sqrt (1 - Real.cos θ ^ 2))) : ℂ)) =
      2 * ((Real.cos θ : ℂ) ^ (2 * z - 2) * (Real.cos (2 * ν * θ) : ℂ)) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := Real.sin_sq θ ▸ by ring
  have hsqrt1 : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by rw [h1, Real.sqrt_sq hsin.le]
  have harcsin : Real.arcsin (Real.sqrt (1 - Real.cos θ ^ 2)) = θ := by
    rw [hsqrt1]; exact Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) hθ.2.le
  have hsqrt_prod :
      Real.sqrt (Real.cos θ ^ 2 * (1 - Real.cos θ ^ 2)) = Real.cos θ * Real.sin θ := by
    rw [h1, ← mul_pow, Real.sqrt_sq (mul_pos hcos hsin).le]
  have habs : |-2 * Real.cos θ * Real.sin θ| = 2 * (Real.cos θ * Real.sin θ) := by
    rw [show -2 * Real.cos θ * Real.sin θ = -(2 * (Real.cos θ * Real.sin θ)) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have hcpow : ((Real.cos θ ^ 2 : ℝ) : ℂ) ^ (z - 1) = (Real.cos θ : ℂ) ^ (2 * z - 2) := by
    have hc_ne : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcos.ne'
    have hc2_ne : ((Real.cos θ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_pos hcos 2).ne'
    rw [cpow_def_of_ne_zero hc2_ne, cpow_def_of_ne_zero hc_ne, ← ofReal_log (pow_pos hcos 2).le,
      ← ofReal_log hcos.le, Real.log_pow]
    congr 1; push_cast; ring
  have hprod_ne : ((Real.cos θ * Real.sin θ : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos hcos hsin).ne'
  rw [habs, harcsin, hsqrt_prod, hcpow, Complex.real_smul, ofReal_mul, ofReal_ofNat]
  field_simp [hprod_ne]

private lemma integrableOn_Ioo_cos_cpow_mul_cos {z : ℂ} (hz : 1 / 2 < z.re) (ν : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ (2 * z - 2) * (Real.cos (2 * ν * θ) : ℂ))
      (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  have h_pos : IntegrableOn
      (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (2 * (ν : ℂ)) * (θ : ℂ)))
      (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    integrableOn_Ioo_cos_cpow_mul_exp (by simp; linarith)
  have h_neg : IntegrableOn
      (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (-2 * (ν : ℂ)) * (θ : ℂ)))
      (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    integrableOn_Ioo_cos_cpow_mul_exp (by simp; linarith)
  have havg : IntegrableOn
      (fun θ : ℝ ↦ (2⁻¹ : ℂ) *
        ((Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (2 * (ν : ℂ)) * (θ : ℂ)) +
          (Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (-2 * (ν : ℂ)) * (θ : ℂ))))
      (Ioo (-Real.pi / 2) (Real.pi / 2)) := (h_pos.add h_neg).const_mul (2⁻¹ : ℂ)
  refine havg.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [show I * (2 * (ν : ℂ)) * (θ : ℂ) = ((2 * ν * θ : ℝ) : ℂ) * I by push_cast; ring,
    show I * (-2 * (ν : ℂ)) * (θ : ℂ) = ((-2 * ν * θ : ℝ) : ℂ) * I by push_cast; ring,
    exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
    show -2 * ν * θ = -(2 * ν * θ) by ring, Real.cos_neg, Real.sin_neg, ofReal_neg]; ring

/-- Lebesgue integrability on `(0, 1)` of the Mellin–Chebyshev integrand
`x ↦ x ^ (z - 1) * (√(x * (1 - x)))⁻¹ * cos (2 * ν * arcsin √(1 - x))` whenever `1 / 2 < z.re`. -/
theorem integrableOn_Ioo_cpow_mul_inv_sqrt_mul_cos_arcsin {z : ℂ} {ν : ℝ} (hz : 1 / 2 < z.re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * ((Real.sqrt (x * (1 - x)) : ℝ) : ℂ)⁻¹ *
        (Real.cos (2 * ν * Real.arcsin (Real.sqrt (1 - x))) : ℂ))
      (Ioo (0 : ℝ) 1) := by
  have hθ_int : IntegrableOn
      (fun θ : ℝ ↦ 2 * ((Real.cos θ : ℂ) ^ (2 * z - 2) * (Real.cos (2 * ν * θ) : ℂ)))
      (Ioo (0 : ℝ) (Real.pi / 2)) :=
    ((integrableOn_Ioo_cos_cpow_mul_cos hz ν).mono_set
      (fun θ (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) ↦
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)).const_mul 2
  rw [← image_cos_sq_Ioo, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ hasDerivWithinAt_cos_sq_Ioo θ) injOn_cos_sq_Ioo]
  exact hθ_int.congr_fun (fun θ hθ ↦ (cos_sq_jacobian_integrand_eq z ν hθ).symm) measurableSet_Ioo

/-- **Mellin–Chebyshev integral representation of `Complex.cauchyBetaKernel` on `(0, 1)`**:
for `1 / 2 < z.re` and any real frequency `ν : ℝ`,
$$\int_0^1 x^{z - 1}\,\bigl(\sqrt{x(1 - x)}\bigr)^{-1}\cos\!\bigl(2\nu\arcsin\sqrt{1 - x}\bigr)\,dx
  = c(z, \nu).$$ -/
theorem integral_Ioo_cpow_mul_inv_sqrt_mul_cos_arcsin {z : ℂ} {ν : ℝ} (hz : 1 / 2 < z.re) :
    ∫ x in Ioo (0 : ℝ) 1,
        (x : ℂ) ^ (z - 1) * ((Real.sqrt (x * (1 - x)) : ℝ) : ℂ)⁻¹ *
          (Real.cos (2 * ν * Real.arcsin (Real.sqrt (1 - x))) : ℂ) =
      cauchyBetaKernel z ν := by
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ hasDerivWithinAt_cos_sq_Ioo θ) injOn_cos_sq_Ioo
    (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * ((Real.sqrt (x * (1 - x)) : ℝ) : ℂ)⁻¹ *
      (Real.cos (2 * ν * Real.arcsin (Real.sqrt (1 - x))) : ℂ))
  rw [image_cos_sq_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun θ hθ ↦ cos_sq_jacobian_integrand_eq z ν hθ),
    integral_const_mul] at hcov
  rw [hcov]
  let g_cos : ℝ → ℂ := fun θ ↦ (Real.cos θ : ℂ) ^ (2 * z - 2) * (Real.cos (2 * ν * θ) : ℂ)
  let g_sin : ℝ → ℂ := fun θ ↦ (Real.cos θ : ℂ) ^ (2 * z - 2) * (Real.sin (2 * ν * θ) : ℂ)
  have hexp_eq : ∀ θ : ℝ,
      (Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (2 * (ν : ℂ)) * (θ : ℂ)) =
        g_cos θ + I * g_sin θ := fun θ ↦ by
    dsimp only [g_cos, g_sin]
    rw [show I * (2 * (ν : ℂ)) * (θ : ℂ) = ((2 * ν * θ : ℝ) : ℂ) * I by push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin]; ring
  have h_int_exp : IntegrableOn
      (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (2 * (ν : ℂ)) * (θ : ℂ)))
      (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    integrableOn_Ioo_cos_cpow_mul_exp (by simp; linarith)
  have h_int_cos : IntegrableOn g_cos (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    integrableOn_Ioo_cos_cpow_mul_cos hz ν
  have h_int_sin : IntegrableOn (fun θ ↦ I * g_sin θ) (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
    have hdiff : IntegrableOn
        (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (2 * (ν : ℂ)) * (θ : ℂ)) -
          g_cos θ)
        (Ioo (-Real.pi / 2) (Real.pi / 2)) := h_int_exp.sub h_int_cos
    exact hdiff.congr_fun (fun θ _ ↦ by dsimp only; rw [hexp_eq θ]; ring) measurableSet_Ioo
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_zero : ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), I * g_sin θ = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi / 2) (b := Real.pi / 2)
      (fun θ : ℝ ↦ I * g_sin θ)
    rw [show -(-Real.pi / 2) = Real.pi / 2 by ring,
      show -(Real.pi / 2) = -Real.pi / 2 by ring] at hcomp
    have hodd : (fun θ : ℝ ↦ I * g_sin (-θ)) = fun θ : ℝ ↦ -(I * g_sin θ) := by
      ext θ; dsimp only [g_sin]; rw [Real.cos_neg, mul_neg, Real.sin_neg, ofReal_neg]; ring
    rw [hodd, intervalIntegral.integral_neg] at hcomp
    linear_combination -hcomp / 2
  have hcos_fold : 2 * (∫ θ in Ioo (0 : ℝ) (Real.pi / 2), g_cos θ) =
      ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), g_cos θ := by
    have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hI_all : IntervalIntegrable g_cos volume (-Real.pi / 2) (Real.pi / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr h_int_cos
    have hI_left : IntervalIntegrable g_cos volume (-Real.pi / 2) 0 :=
      hI_all.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hle]; exact ⟨le_rfl, hle⟩)
        (by rw [uIcc_of_le hle]; exact ⟨by linarith, hpi⟩))
    have hI_right : IntervalIntegrable g_cos volume 0 (Real.pi / 2) :=
      hI_all.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hle]; exact ⟨by linarith, hpi⟩)
        (by rw [uIcc_of_le hle]; exact ⟨hle, le_rfl⟩))
    have hsym : (∫ θ in (-Real.pi / 2)..(0 : ℝ), g_cos θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), g_cos θ := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 2) g_cos
      have heven : (fun θ : ℝ ↦ g_cos (-θ)) = g_cos := by
        ext θ; dsimp only [g_cos]; rw [Real.cos_neg, mul_neg, Real.cos_neg]
      rw [heven, neg_zero, show -(Real.pi / 2) = -Real.pi / 2 by ring] at hc
      exact hc.symm
    have htot := (intervalIntegral.integral_add_adjacent_intervals hI_left hI_right).symm
    rw [hsym, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo] at htot
    linear_combination -htot
  have htrig := integral_Ioo_cos_cpow_mul_exp (a := 2 * z - 2) (b := 2 * (ν : ℂ))
    (by simp; linarith)
  have hsplit : (∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2),
        (Real.cos θ : ℂ) ^ (2 * z - 2) * exp (I * (2 * (ν : ℂ)) * (θ : ℂ))) =
      ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), g_cos θ := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun θ _ ↦ hexp_eq θ),
      integral_add h_int_cos h_int_sin, hsin_zero, add_zero]
  rw [hcos_fold, ← hsplit, htrig, cauchyBetaKernel_def,
    show -(2 * z - 2) = 2 - 2 * z by ring,
    show 2 * z - 2 + 1 = 2 * z - 1 by ring,
    show (2 * z - 2 + 2 * (ν : ℂ)) / 2 + 1 = z + (ν : ℂ) by ring,
    show (2 * z - 2 - 2 * (ν : ℂ)) / 2 + 1 = z - (ν : ℂ) by ring]

/-- Integer-mode specialization of `Complex.integral_Ioo_cpow_mul_inv_sqrt_mul_cos_arcsin`:
for `1 / 2 < z.re` and every `m : ℤ`,
`∫ x in Set.Ioo (0 : ℝ) 1, x ^ (z - 1) * (√(x * (1 - x)))⁻¹ * cos (2 * m * arcsin √(1 - x)) =
  cauchyBetaKernel z m`. -/
theorem integral_Ioo_cpow_mul_inv_sqrt_mul_cos_arcsin_int {z : ℂ} {m : ℤ} (hz : 1 / 2 < z.re) :
    ∫ x in Ioo (0 : ℝ) 1,
        (x : ℂ) ^ (z - 1) * ((Real.sqrt (x * (1 - x)) : ℝ) : ℂ)⁻¹ *
          (Real.cos (2 * (m : ℝ) * Real.arcsin (Real.sqrt (1 - x))) : ℂ) =
      cauchyBetaKernel z m := by
  simpa using integral_Ioo_cpow_mul_inv_sqrt_mul_cos_arcsin (ν := (m : ℝ)) hz

end MellinChebyshevIoo

section Witnesses

/-- Concrete non-vacuity witness for Cauchy's asymmetric Beta integral at `s₁ = -1, s₂ = -1`,
evaluating `∫ t : ℝ, (1 + I * t) ^ (-1) * (1 - I * t) ^ (-1)` to `π`. -/
theorem integral_one_add_I_mul_cpow_neg_one :
    ∫ t : ℝ, (1 + I * (t : ℂ)) ^ (-1 : ℂ) * (1 - I * (t : ℂ)) ^ (-1 : ℂ) = (Real.pi : ℂ) := by
  rw [integral_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow (by norm_num),
    show (-1 : ℂ) + -1 + 2 = 0 by ring, show -(-1 : ℂ) - -1 - 1 = 1 by ring, neg_neg,
    cpow_zero, Gamma_one]
  ring

/-- Concrete pole-cancellation witness for Cauchy's asymmetric Beta integral at
`s₁ = 0, s₂ = -2`: because `1 / Gamma 0 = 0`, the integral over `ℝ` vanishes. -/
theorem integral_one_sub_I_mul_cpow_neg_two_eq_zero :
    ∫ t : ℝ, (1 + I * (t : ℂ)) ^ (0 : ℂ) * (1 - I * (t : ℂ)) ^ (-2 : ℂ) = 0 := by
  rw [integral_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow (by norm_num), neg_zero, Gamma_zero,
    zero_mul, div_zero]

/-- Sharpness witness for the convergence threshold `(s₁ + s₂).re < -1`: at
`s₁ = -1 / 2, s₂ = -1 / 2` (so `(s₁ + s₂).re = -1`), the Cauchy–Beta integrand fails to be
Lebesgue integrable on `ℝ`. -/
theorem not_integrable_one_add_I_mul_cpow_neg_half :
    ¬ Integrable (fun t : ℝ ↦
      (1 + I * (t : ℂ)) ^ (-1 / 2 : ℂ) * (1 - I * (t : ℂ)) ^ (-1 / 2 : ℂ)) := by
  intro hint
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi (1 : ℝ)) volume := by
    refine ((hint.norm.integrableOn (s := Ioi 1)).const_mul 2).mono'
      ((measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht_pos : 0 < t := by linarith
    have hc : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have hnorm : ‖(1 + I * (t : ℂ)) ^ (-1 / 2 : ℂ) * (1 - I * (t : ℂ)) ^ (-1 / 2 : ℂ)‖ =
        (Real.sqrt (1 + t ^ 2))⁻¹ := by
      rw [norm_mul, hc, norm_cpow_real, norm_cpow_real, norm_one_add_I_mul, norm_one_sub_I_mul,
        ← Real.rpow_add (by positivity), show (-1 / 2 : ℝ) + (-1 / 2) = -1 by ring,
        Real.rpow_neg_one]
    have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ 2 * t := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * t)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hinv_ge : (2 * t)⁻¹ ≤ (Real.sqrt (1 + t ^ 2))⁻¹ := inv_anti₀ (by positivity) hsqrt_le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), Real.rpow_neg_one, hnorm]
    calc t⁻¹ = 2 * (2 * t)⁻¹ := by field_simp
      _ ≤ 2 * (Real.sqrt (1 + t ^ 2))⁻¹ := by gcongr
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -1) le_rfl hint_Ioi

/-- Concrete evaluation and sign witness for `Complex.cauchyBetaKernel` in the Mellin–Chebyshev
representation at `z = 2` and `m = 1`, where the integral equals `+π / 4`. -/
theorem integral_Ioo_cpow_two_mul_inv_sqrt_mul_cos_arcsin_one :
    ∫ x in Ioo (0 : ℝ) 1,
        (x : ℂ) ^ ((2 : ℂ) - 1) * ((Real.sqrt (x * (1 - x)) : ℝ) : ℂ)⁻¹ *
          (Real.cos (2 * ((1 : ℤ) : ℝ) * Real.arcsin (Real.sqrt (1 - x))) : ℂ) =
      (Real.pi : ℂ) / 4 := by
  rw [integral_Ioo_cpow_mul_inv_sqrt_mul_cos_arcsin_int (by norm_num : (1 / 2 : ℝ) < (2 : ℂ).re),
    cauchyBetaKernel_def, Int.cast_one, show (2 : ℂ) - 2 * 2 = -2 by ring,
    show 2 * (2 : ℂ) - 1 = 3 by ring, show (2 : ℂ) + 1 = 3 by ring,
    show (2 : ℂ) - 1 = 1 by ring, Gamma_one, mul_one]
  have hΓ3 : Gamma (3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have h2pow : (2 : ℂ) ^ (-2 : ℂ) = 1 / 4 := by
    rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]; norm_num
  rw [mul_div_cancel_right₀ _ hΓ3, h2pow]; ring

end Witnesses

end Complex
