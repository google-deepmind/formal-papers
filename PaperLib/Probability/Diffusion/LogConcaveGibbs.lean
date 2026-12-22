/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Moments.Pi

/-!
# Log-Concave Gibbs Measures, Gradient Moments, Ball Averaging, and Neighbor Counts

Analytic and probabilistic estimates for strongly log-concave Gibbs measures
$\gamma_f(\mathrm{d}x) \propto \exp(-f(x))\,\mathrm{d}x$ on finite-dimensional real inner product
spaces, isotropic ball averaging for finite-difference gradients, and i.i.d. neighbor counts:

1. **Integrability, moments, and Gaussian identity**: for $\mu$-strongly convex $f : E \to
   \mathbb{R}$ ($\mu > 0$), $\|x\|^k \exp(-f(x))$ is integrable for all $k \in \mathbb{N}$,
   `MeasureTheory.gibbsMeasure volume 1 f` is a probability measure with finite first and second
   moments (`TauCeti.HasFiniteMoment`), and $x \mapsto \frac{1}{2}\|x\|^2$ gives `stdGaussian E`.
2. **Gradient second moment bound and harmonic sharpness**: for differentiable $\mu$-strongly
   convex $f : \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d) \to \mathbb{R}$ ($\mu > 0$)
   with $L$-Lipschitz gradient ($L \ge 0$), $\|\nabla f\|^2$ is $\gamma_f$-integrable with
   $\int \|\nabla f(x)\|^2\,\mathrm{d}\gamma_f(x) \le L d$, sharp at $x \mapsto \frac{1}{2}\|x\|^2$.
3. **Euclidean ball directional averaging**: for $d > 0$ and $\eta > 0$,
   $\frac{d}{\mathrm{vol}(B_\eta(0))} \int_{B_\eta(0)} \frac{\langle v, z\rangle}{\|z\|^2} z\,
   \mathrm{d}z = v$, giving the $\frac{1}{2} L \eta d$ finite-difference gradient bound.
4. **Asymptotic i.i.d. neighbor count**: for i.i.d. $(W_k)_{k \ge 0}$ with common Borel probability
   law $\nu$ on a second-countable normed space, $R > 0$, and $M \in \mathbb{N}$, the probability
   that more than $M$ indices $j \in \{1, \dots, N-1\}$ satisfy $\|W_j - W_0\| < R$ tends to $1$.

## Main declarations

* `ProbabilityTheory.integrable_exp_neg_of_strongConvexOn`,
  `ProbabilityTheory.isProbabilityMeasure_gibbsMeasure_of_strongConvexOn`,
  `ProbabilityTheory.integrable_norm_pow_exp_neg_of_strongConvexOn`,
  `ProbabilityTheory.hasFiniteMoment_one_gibbsMeasure_of_strongConvexOn`,
  `ProbabilityTheory.hasFiniteMoment_two_gibbsMeasure_of_strongConvexOn`,
 * `ProbabilityTheory.gibbsMeasure_half_norm_sq_eq_stdGaussian_of_inner`
* `ProbabilityTheory.integrable_norm_gradient_sq_gibbsMeasure`,
  `ProbabilityTheory.integral_norm_gradient_sq_gibbsMeasure_le_of_nonneg`,
  `ProbabilityTheory.integral_norm_gradient_sq_stdGaussian`
* `ProbabilityTheory.integral_closedBall_inner_smul_div_sq`,
  `ProbabilityTheory.norm_sub_integral_closedBall_finiteDiff_le`
* `ProbabilityTheory.tendsto_measure_card_ball_gt_one`

## References

* Zhiyan Ding, Qin Li, *Constrained Ensemble Langevin Monte Carlo*, arXiv:2102.04279 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Log-concave Gibbs integrability, moments, and standard Gaussian identity -/

section LogConcaveIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_of_strongConvexOn {f : E → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) : Continuous f := by
  have hφ : Continuous (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) :=
    continuousOn_univ.mp ((strongConvexOn_iff_convex.mp hf).continuousOn isOpen_univ)
  rw [show f = fun x ↦ (f x - μ / 2 * ‖x‖ ^ 2) + μ / 2 * ‖x‖ ^ 2 from by ext x; ring]
  exact hφ.add (continuous_const.mul (continuous_norm.pow 2))

private lemma integrable_norm_pow_exp_neg_half_norm_sq (k : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) volume := by
  have hgauss : Integrable (fun x : E ↦ ‖x‖ ^ k) (stdGaussian E) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simpa using (IsGaussian.memLp_id (stdGaussian E) (k : ℝ≥0∞) (by simp)).integrable_norm_pow hk
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hgauss
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hsmul : Integrable (fun x : E ↦
      c * (‖x‖ ^ k * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))) volume := by
    refine hgauss.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity)]
    have h1 : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) = c := rfl
    have h2 : -‖x‖ ^ 2 / 2 = -(1 / 2 : ℝ) * ‖x‖ ^ 2 := by ring
    rw [h1, h2]; ring
  simpa [c, hc_pos.ne'] using hsmul.const_mul c⁻¹

private lemma integrable_norm_pow_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k * Real.exp (-a * ‖x‖ ^ 2)) volume := by
  let c : ℝ := Real.sqrt (2 * a)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hscaled := (integrable_norm_pow_exp_neg_half_norm_sq (E := E) k).comp_smul hc_pos.ne'
  have hfun : (fun x : E ↦ ‖c • x‖ ^ k * Real.exp (-(1 / 2 : ℝ) * ‖c • x‖ ^ 2)) =
      fun x : E ↦ c ^ k * (‖x‖ ^ k * Real.exp (-a * ‖x‖ ^ 2)) := by
    ext x
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow, mul_pow,
      show -(1 / 2 : ℝ) * (c ^ 2 * ‖x‖ ^ 2) = -a * ‖x‖ ^ 2 by rw [hc_sq]; ring, mul_assoc]
  rw [hfun] at hscaled
  simpa [pow_ne_zero k hc_pos.ne'] using hscaled.const_mul (c ^ k)⁻¹

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_quadratic_lower_bound_of_strongConvexOn {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) :
    ∃ a : ℝ, ∃ xStar : E, ∀ x : E, a + μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x := by
  obtain ⟨xStar, hxStar, -⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hf
  exact ⟨f xStar, xStar, fun x ↦ by linarith [hf.half_mul_norm_sub_sq_le_of_isMin hxStar x]⟩

private lemma integrable_norm_pow_exp_neg_of_quad_lower {f : E → ℝ} (hf_cont : Continuous f)
    {a μ : ℝ} (hμ : 0 < μ) (x₀ : E) (hlb : ∀ x : E, a + μ / 2 * ‖x - x₀‖ ^ 2 ≤ f x) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k * Real.exp (-f x)) volume := by
  let C : ℝ := Real.exp (-a + μ / 2 * ‖x₀‖ ^ 2)
  have hdom : Integrable (fun x : E ↦ C * (‖x‖ ^ k * Real.exp (-(μ / 4) * ‖x‖ ^ 2))) volume :=
    (integrable_norm_pow_exp_neg_mul_norm_sq (E := E) (by positivity) k).const_mul C
  refine hdom.mono' ((continuous_norm.pow k).mul
      (Real.continuous_exp.comp hf_cont.neg)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have htri : ‖x‖ ^ 2 ≤ 2 * ‖x - x₀‖ ^ 2 + 2 * ‖x₀‖ ^ 2 := by
    have h1 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
    nlinarith [sq_nonneg (‖x - x₀‖ - ‖x₀‖), norm_nonneg x, norm_nonneg (x - x₀), norm_nonneg x₀]
  have hexp_le : Real.exp (-f x) ≤ C * Real.exp (-(μ / 4) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul : μ / 4 * ‖x‖ ^ 2 ≤ μ / 2 * ‖x - x₀‖ ^ 2 + μ / 2 * ‖x₀‖ ^ 2 := by nlinarith
    linarith [hlb x]
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring)

/-- For a $\mu$-strongly convex potential $f : E \to \mathbb{R}$ ($\mu > 0$) on a
finite-dimensional real inner product space and any $k \in \mathbb{N}$, the function
$x \mapsto \|x\|^k \exp(-f(x))$ is Lebesgue-integrable. -/
theorem integrable_norm_pow_exp_neg_of_strongConvexOn {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k * Real.exp (-f x)) volume := by
  obtain ⟨a, x₀, hlb⟩ := exists_quadratic_lower_bound_of_strongConvexOn hμ hf
  exact integrable_norm_pow_exp_neg_of_quad_lower (continuous_of_strongConvexOn hf) hμ x₀ hlb k

/-- For a $\mu$-strongly convex potential $f : E \to \mathbb{R}$ ($\mu > 0$) on a
finite-dimensional real inner product space, $\exp(-f)$ is Lebesgue-integrable. -/
theorem integrable_exp_neg_of_strongConvexOn {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) :
    Integrable (fun x ↦ Real.exp (-f x)) volume := by
  simpa using integrable_norm_pow_exp_neg_of_strongConvexOn hμ hf 0

/-- For a $\mu$-strongly convex potential $f : E \to \mathbb{R}$ ($\mu > 0$) on a
finite-dimensional real inner product space, `MeasureTheory.gibbsMeasure volume 1 f` is a
probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure_of_strongConvexOn {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) :
    IsProbabilityMeasure (MeasureTheory.gibbsMeasure (volume : Measure E) 1 f) :=
  MeasureTheory.isProbabilityMeasure_gibbsMeasure
    (by simpa using integrable_exp_neg_of_strongConvexOn hμ hf)

private lemma hasFiniteMoment_nat_gibbsMeasure_of_strongConvexOn {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) {k : ℕ} (hk : k ≠ 0) :
    TauCeti.HasFiniteMoment (k : ℝ≥0∞) (MeasureTheory.gibbsMeasure (volume : Measure E) 1 f) := by
  have := isProbabilityMeasure_gibbsMeasure_of_strongConvexOn hμ hf
  have hZ : Integrable (fun x : E ↦ Real.exp (-(1 * f x))) volume := by
    simpa using integrable_exp_neg_of_strongConvexOn hμ hf
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by simp [hk]) (by simp) (0 : E)]
  have hint_gibbs :
      Integrable (fun x : E ↦ ‖x‖ ^ k) (MeasureTheory.gibbsMeasure (volume : Measure E) 1 f) := by
    rw [MeasureTheory.integrable_gibbsMeasure_iff hZ]
    simpa [mul_comm] using integrable_norm_pow_exp_neg_of_strongConvexOn hμ hf k
  have hfun : (fun y : E ↦ edist (0 : E) y ^ ((k : ℝ≥0∞).toReal)) = fun y : E ↦ ‖‖y‖ ^ k‖ₑ := by
    ext y
    rw [edist_zero_left, ENNReal.toReal_natCast, ENNReal.rpow_natCast, eNorm_pow, eNorm_norm,
      eNorm_eq_nnNorm]
  exact ne_of_lt (hfun ▸ hint_gibbs.2)

/-- The Gibbs measure `MeasureTheory.gibbsMeasure volume 1 f` of a $\mu$-strongly convex potential
($\mu > 0$) has finite first moment. -/
theorem hasFiniteMoment_one_gibbsMeasure_of_strongConvexOn {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) :
    TauCeti.HasFiniteMoment 1 (MeasureTheory.gibbsMeasure (volume : Measure E) 1 f) := by
  simpa using hasFiniteMoment_nat_gibbsMeasure_of_strongConvexOn hμ hf one_ne_zero

/-- The Gibbs measure `MeasureTheory.gibbsMeasure volume 1 f` of a $\mu$-strongly convex potential
($\mu > 0$) has finite second moment. -/
theorem hasFiniteMoment_two_gibbsMeasure_of_strongConvexOn {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) :
    TauCeti.HasFiniteMoment 2 (MeasureTheory.gibbsMeasure (volume : Measure E) 1 f) := by
  simpa using hasFiniteMoment_nat_gibbsMeasure_of_strongConvexOn hμ hf two_ne_zero

/-- The Gibbs measure for the harmonic potential $x \mapsto \frac{1}{2}\|x\|^2$ relative to
Lebesgue volume on a finite-dimensional real inner product space equals `stdGaussian E`. -/
theorem gibbsMeasure_half_norm_sq_eq_stdGaussian_of_inner :
    MeasureTheory.gibbsMeasure (volume : Measure E) 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      stdGaussian E := by
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  let H : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hZ_int : Integrable (fun x : E ↦ Real.exp (-H x)) volume := by
    simpa [H] using integrable_norm_pow_exp_neg_mul_norm_sq (E := E) (a := 1 / 2) (by norm_num) 0
  have hstd := TauCeti.Probability.stdGaussian_eq_withDensity_norm E
  have huniv : ∫⁻ x : E, ENNReal.ofReal (c * Real.exp (-H x)) ∂volume = 1 := by
    have h1 : (stdGaussian E) Set.univ = 1 := measure_univ
    rw [hstd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    simpa [c, H, neg_div, div_eq_inv_mul] using h1
  have hZ_eq : c * MeasureTheory.gibbsPartition (volume : Measure E) 1 H = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal (hZ_int.const_mul c)
      (ae_of_all _ fun _ ↦ by positivity)
    rw [huniv, ← ENNReal.ofReal_one] at hof
    have hreal : ∫ x : E, c * Real.exp (-H x) ∂volume = 1 :=
      (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity) zero_le_one).mp hof
    rw [MeasureTheory.gibbsPartition_def]; simpa [H, integral_const_mul] using hreal
  have hZc : MeasureTheory.gibbsPartition (volume : Measure E) 1 H = c⁻¹ := by
    field_simp [hc_pos.ne']; linarith
  rw [MeasureTheory.gibbsMeasure_def, Measure.tilted, hstd]
  congr 1 with x
  rw [← MeasureTheory.gibbsPartition_def (volume : Measure E) 1 H, hZc, div_inv_eq_mul, one_mul]
  dsimp only [c, H]; congr 1
  rw [show -(1 / 2 * ‖x‖ ^ 2) = -‖x‖ ^ 2 / 2 by ring, mul_comm]

end LogConcaveIntegrability

/-! ### 2. Dalalyan–Karagulyan gradient second-moment bound and Gaussian sharpness -/

section GradientSecondMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a $\mu$-strongly convex potential $f : E \to \mathbb{R}$ ($\mu > 0$) with $L$-Lipschitz
gradient ($L \ge 0$), $x \mapsto \|\nabla f(x)\|^2$ is integrable against the Gibbs measure
`MeasureTheory.gibbsMeasure volume 1 f`. -/
theorem integrable_norm_gradient_sq_gibbsMeasure {f : E → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (hf : StrongConvexOn Set.univ μ f) (hlip : LipschitzWith ⟨L, hL⟩ (gradient f)) :
    Integrable (fun x ↦ ‖gradient f x‖ ^ 2)
      (MeasureTheory.gibbsMeasure (volume : Measure E) 1 f) := by
  have hZ : Integrable (fun x : E ↦ Real.exp (-(1 * f x))) volume := by
    simpa using integrable_exp_neg_of_strongConvexOn hμ hf
  rw [MeasureTheory.integrable_gibbsMeasure_iff hZ]
  have hbound : Integrable (fun x : E ↦
      (2 * ‖gradient f 0‖ ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2) * Real.exp (-f x)) volume := by
    have h0 := (integrable_norm_pow_exp_neg_of_strongConvexOn hμ hf 0).const_mul
      (2 * ‖gradient f 0‖ ^ 2)
    have h2 := (integrable_norm_pow_exp_neg_of_strongConvexOn hμ hf 2).const_mul (2 * L ^ 2)
    convert h0.add h2 using 1; ext x; simp only [Pi.add_apply]; ring
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ Real.exp (-(1 * f x)) • ‖gradient f x‖ ^ 2) volume :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_of_strongConvexOn hf)).neg).smul
      (hlip.continuous.norm.pow 2)).aestronglyMeasurable
  refine hbound.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hdist : ‖gradient f x - gradient f 0‖ ≤ L * ‖x‖ := by
    simpa [dist_eq_norm, sub_zero] using
      (show dist (gradient f x) (gradient f 0) ≤ L * dist x 0 from hlip.dist_le_mul x 0)
  have hglip : ‖gradient f x‖ ≤ ‖gradient f 0‖ + L * ‖x‖ := by
    have := norm_add_le (gradient f x - gradient f 0) (gradient f 0)
    rw [sub_add_cancel] at this; linarith
  have hsq : ‖gradient f x‖ ^ 2 ≤ 2 * ‖gradient f 0‖ ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖gradient f 0‖ - L * ‖x‖), norm_nonneg (gradient f x), norm_nonneg x]
  rw [Real.norm_of_nonneg (by positivity), smul_eq_mul, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le

private lemma abs_deriv_le_of_lipschitz {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : LipschitzWith ⟨L, hL⟩ (deriv g)) (y : ℝ) : |deriv g y| ≤ |deriv g 0| + L * |y| := by
  have hd : |deriv g y - deriv g 0| ≤ L * |y| := by
    simpa [Real.dist_eq, sub_zero] using
      (show dist (deriv g y) (deriv g 0) ≤ L * dist y 0 from hlip.dist_le_mul y 0)
  linarith [abs_sub_abs_le_abs_sub (deriv g y) (deriv g 0)]

private lemma exp_neg_sub_abs_le {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g) {a μ L s₀ : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hlb : ∀ s : ℝ, a + μ / 2 * (s - s₀) ^ 2 ≤ g s)
    (hlip : LipschitzWith ⟨L, hL⟩ (deriv g)) (s : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |Real.exp (-g (s - t)) - Real.exp (-g s)| ≤
      (|deriv g 0| + L + L * |s|) *
        (Real.exp (-a + μ / 2 * (|s₀| + 1) ^ 2) * Real.exp (-(μ / 4) * s ^ 2)) * t := by
  let C₁ : ℝ := Real.exp (-a + μ / 2 * (|s₀| + 1) ^ 2)
  let B : ℝ := (|deriv g 0| + L + L * |s|) * (C₁ * Real.exp (-(μ / 4) * s ^ 2))
  have hderiv_bound : ∀ u ∈ Icc (s - t) s, ‖deriv (fun y ↦ Real.exp (-g y)) u‖ ≤ B :=
    fun u hu ↦ by
      have hd_eq : HasDerivAt (fun y ↦ Real.exp (-g y)) (-deriv g u * Real.exp (-g u)) u := by
        simpa [mul_comm] using (hg_diff u).hasDerivAt.neg.exp
      rw [hd_eq.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hus : |s - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      have hgu : |deriv g u| ≤ |deriv g 0| + L + L * |s| := by
        have h1 : |deriv g u - deriv g s| ≤ L * |u - s| := by
          simpa [Real.dist_eq] using
            (show dist (deriv g u) (deriv g s) ≤ L * dist u s from hlip.dist_le_mul u s)
        have h2 : |u - s| ≤ 1 := by simpa [abs_sub_comm] using hus
        calc |deriv g u| ≤ |deriv g s| + L * |u - s| := by
              linarith [abs_sub_abs_le_abs_sub (deriv g u) (deriv g s)]
          _ ≤ (|deriv g 0| + L * |s|) + L * 1 := by
              gcongr; exact abs_deriv_le_of_lipschitz hL hlip s
          _ = |deriv g 0| + L + L * |s| := by ring
      have hexp_u : Real.exp (-g u) ≤ C₁ * Real.exp (-(μ / 4) * s ^ 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hs_le : |s| ≤ |u - s₀| + (|s₀| + 1) := by
          have := abs_add_le ((u - s₀) + (s - u)) s₀
          have := abs_add_le (u - s₀) (s - u)
          rw [show s = (u - s₀) + (s - u) + s₀ by ring]; linarith
        have hsq : s ^ 2 ≤ 2 * (u - s₀) ^ 2 + 2 * (|s₀| + 1) ^ 2 := by
          have h1 : s ^ 2 ≤ (|u - s₀| + (|s₀| + 1)) ^ 2 := by
            rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs_le 2
          nlinarith [sq_nonneg (|u - s₀| - (|s₀| + 1)), sq_abs (u - s₀)]
        have hmul : μ / 4 * s ^ 2 ≤ μ / 2 * (u - s₀) ^ 2 + μ / 2 * (|s₀| + 1) ^ 2 := by nlinarith
        linarith [hlb u]
      exact mul_le_mul hgu hexp_u (Real.exp_pos _).le (by positivity)
  have hres := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hg_diff u).neg.exp) hderiv_bound (convex_Icc (s - t) s)
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  simpa [B, C₁, Real.norm_eq_abs, abs_sub_comm, abs_of_pos ht0] using hres

private lemma integral_deriv_sq_mul_exp_neg_le {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    {a μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) (s₀ : ℝ)
    (hlb : ∀ s : ℝ, a + μ / 2 * (s - s₀) ^ 2 ≤ g s)
    (hlip : LipschitzWith ⟨L, hL⟩ (deriv g)) :
    ∫ s : ℝ, deriv g s ^ 2 * Real.exp (-g s) ≤ L * ∫ s : ℝ, Real.exp (-g s) := by
  have hg_cont : Continuous g := hg_diff.continuous
  have hlb_norm : ∀ s : ℝ, a + μ / 2 * ‖s - s₀‖ ^ 2 ≤ g s := fun s ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using hlb s
  have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (-g s)) volume := by
    simpa using integrable_norm_pow_exp_neg_of_quad_lower (E := ℝ) hg_cont hμ s₀ hlb_norm 0
  have hpow_int : ∀ m : ℕ, Integrable (fun s : ℝ ↦ ‖s‖ ^ m * Real.exp (-g s)) volume :=
    fun m ↦ integrable_norm_pow_exp_neg_of_quad_lower (E := ℝ) hg_cont hμ s₀ hlb_norm m
  have hgd_cont : Continuous (deriv g) := hlip.continuous
  have hgd_shift_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ deriv g (s + t) * Real.exp (-g s)) volume :=
    fun t ↦ ((hpow_int 0 |>.const_mul (|deriv g 0| + L * |t|)).add
        (hpow_int 1 |>.const_mul L)).mono'
      (((hgd_cont.comp (continuous_id.add continuous_const)).mul
        (Real.continuous_exp.comp hg_cont.neg)).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ by
        have hst : |deriv g (s + t)| ≤ |deriv g 0| + L * |t| + L * |s| := by
          calc |deriv g (s + t)| ≤ |deriv g 0| + L * |s + t| :=
                abs_deriv_le_of_lipschitz hL hlip (s + t)
            _ ≤ |deriv g 0| + L * (|s| + |t|) := by gcongr; exact abs_add_le s t
            _ = |deriv g 0| + L * |t| + L * |s| := by ring
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        simpa [Pi.add_apply, add_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hst (Real.exp_pos (-g s)).le)
  have hgd_exp_int : Integrable (fun s : ℝ ↦ deriv g s * Real.exp (-g s)) volume := by
    simpa using hgd_shift_int 0
  let tseq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < tseq n := fun n ↦ by positivity
  have ht_lt_one : ∀ n : ℕ, tseq n < 1 := fun n ↦ by
    dsimp [tseq]; rw [div_lt_one (by positivity)]; linarith
  let F : ℕ → ℝ → ℝ := fun n s ↦
    deriv g s * ((Real.exp (-g (s - tseq n)) - Real.exp (-g s)) / tseq n)
  have hF_le : ∀ n : ℕ, ∫ s : ℝ, F n s ≤ L * ∫ s : ℝ, Real.exp (-g s) := fun n ↦ by
    have ht := ht_pos n
    have heqL : (fun s : ℝ ↦ ((deriv g (s + tseq n) - deriv g s) / tseq n) * Real.exp (-g s)) =
        fun s ↦ (tseq n)⁻¹ *
          (deriv g (s + tseq n) * Real.exp (-g s) - deriv g s * Real.exp (-g s)) := by
      ext s; ring
    have hlhs_int : Integrable (fun s : ℝ ↦
        ((deriv g (s + tseq n) - deriv g s) / tseq n) * Real.exp (-g s)) volume :=
      heqL ▸ ((hgd_shift_int (tseq n)).sub hgd_exp_int).const_mul _
    have hid : ∫ s : ℝ, ((deriv g (s + tseq n) - deriv g s) / tseq n) * Real.exp (-g s) =
        ∫ s : ℝ, F n s := by
      have hsub_shift : ∫ s : ℝ, deriv g s * Real.exp (-g (s - tseq n)) =
          ∫ s : ℝ, deriv g (s + tseq n) * Real.exp (-g s) := by
        simpa [add_sub_cancel_right] using (integral_add_right_eq_self
          (fun s : ℝ ↦ deriv g s * Real.exp (-g (s - tseq n))) (tseq n)).symm
      have heqR : F n = fun s : ℝ ↦ (tseq n)⁻¹ *
          (deriv g s * Real.exp (-g (s - tseq n)) - deriv g s * Real.exp (-g s)) := by
        ext s; dsimp [F]; ring
      have hshift_back : Integrable (fun s : ℝ ↦ deriv g s * Real.exp (-g (s - tseq n))) volume :=
        by simpa [sub_add_cancel] using (hgd_shift_int (tseq n)).comp_sub_right (tseq n)
      rw [heqL, heqR, integral_const_mul, integral_const_mul,
        integral_sub (hgd_shift_int (tseq n)) hgd_exp_int,
        integral_sub hshift_back hgd_exp_int, hsub_shift]
    rw [← hid]
    have hpt : ∀ s : ℝ, ((deriv g (s + tseq n) - deriv g s) / tseq n) * Real.exp (-g s) ≤
        L * Real.exp (-g s) := fun s ↦ by
      have h1 : |deriv g (s + tseq n) - deriv g s| ≤ L * tseq n := by
        simpa [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht] using
          (show dist (deriv g (s + tseq n)) (deriv g s) ≤ L * dist (s + tseq n) s from
            hlip.dist_le_mul (s + tseq n) s)
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mpr ((le_abs_self _).trans h1))
        (Real.exp_pos _).le
    exact (integral_mono hlhs_int (hexp_int.const_mul L) hpt).trans_eq (integral_const_mul _ _)
  let C₁ : ℝ := Real.exp (-a + μ / 2 * (|s₀| + 1) ^ 2)
  let bound : ℝ → ℝ := fun s ↦
    (|deriv g 0| + L * |s|) * (|deriv g 0| + L + L * |s|) * (C₁ * Real.exp (-(μ / 4) * s ^ 2))
  have hbound_int : Integrable bound volume := by
    have h0 := integrable_exp_neg_mul_sq (b := μ / 4) (by positivity)
    have h1 : Integrable (fun s : ℝ ↦ |s| * Real.exp (-(μ / 4) * s ^ 2)) volume := by
      simpa [Real.norm_eq_abs] using
        integrable_norm_pow_exp_neg_mul_norm_sq (E := ℝ) (a := μ / 4) (by positivity) 1
    have h2 : Integrable (fun s : ℝ ↦ s ^ 2 * Real.exp (-(μ / 4) * s ^ 2)) volume := by
      simpa [Real.norm_eq_abs, sq_abs] using
        integrable_norm_pow_exp_neg_mul_norm_sq (E := ℝ) (a := μ / 4) (by positivity) 2
    rw [show bound = fun s : ℝ ↦
        (|deriv g 0| * (|deriv g 0| + L) * C₁) * Real.exp (-(μ / 4) * s ^ 2) +
        ((2 * |deriv g 0| * L + L ^ 2) * C₁) * (|s| * Real.exp (-(μ / 4) * s ^ 2)) +
        (L ^ 2 * C₁) * (s ^ 2 * Real.exp (-(μ / 4) * s ^ 2)) from by
      ext s; dsimp [bound]; rw [← sq_abs s]; ring]
    exact ((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    (hgd_cont.mul (((Real.continuous_exp.comp
      ((hg_cont.comp (continuous_id.sub continuous_const)).neg)).sub
        (Real.continuous_exp.comp hg_cont.neg)).div_const _)).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ s ∂volume, ‖F n s‖ ≤ bound s := fun n ↦ ae_of_all _ fun s ↦ by
    have ht := ht_pos n
    have hmvt := exp_neg_sub_abs_le hg_diff hμ hL hlb hlip s ht (ht_lt_one n)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht]; dsimp [bound, C₁]; rw [mul_assoc]
    exact mul_le_mul (abs_deriv_le_of_lipschitz hL hlip s) ((div_le_iff₀ ht).mpr hmvt)
      (by positivity) (by positivity)
  have hF_lim : ∀ᵐ s ∂volume, Tendsto (fun n ↦ F n s) atTop
      (𝓝 (deriv g s ^ 2 * Real.exp (-g s))) := ae_of_all _ fun s ↦ by
    have hslope : HasDerivAt (fun u : ℝ ↦ Real.exp (-g (s - u)))
        (deriv g s * Real.exp (-g s)) 0 := by
      have hg0 : HasDerivAt g (deriv g s) (s - 0) := by simpa using (hg_diff s).hasDerivAt
      exact ((hg0.comp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub s)).neg.exp
        ).congr_deriv (by simp; ring)
    have ht_tend : Tendsto tseq atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ (ht_pos n).ne')
    have hquot : Tendsto (fun n : ℕ ↦ (Real.exp (-g (s - tseq n)) - Real.exp (-g s)) / tseq n)
        atTop (𝓝 (deriv g s * Real.exp (-g s))) := by
      simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hslope).comp ht_tend
    simpa [F, sq, mul_assoc] using tendsto_const_nhds.mul hquot
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
    hF_bound hF_lim) (Eventually.of_forall hF_le)

private lemma integral_coord_gradient_sq_mul_exp_neg_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {a μ L : ℝ} {xStar : EuclideanSpace ℝ (Fin (n + 1))}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hf_diff : Differentiable ℝ f)
    (hlb : ∀ x, a + μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x)
    (hlip : LipschitzWith ⟨L, hL⟩ (gradient f))
    (hZ_int : Integrable (fun x ↦ Real.exp (-f x)) volume) (k : Fin (n + 1))
    (hcoord_int : Integrable (fun x ↦ gradient f x k ^ 2 * Real.exp (-f x)) volume) :
    ∫ x : EuclideanSpace ℝ (Fin (n + 1)), gradient f x k ^ 2 * Real.exp (-f x) ≤
      L * ∫ x : EuclideanSpace ℝ (Fin (n + 1)), Real.exp (-f x) := by
  let e_pi : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    e_pi.trans (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
  let φ : (Fin n → ℝ) → ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun y s ↦ e (s, y)
  have hφ_line : ∀ (y : Fin n → ℝ) (s : ℝ),
      φ y s = φ y 0 + s • EuclideanSpace.single k (1 : ℝ) := fun y s ↦ by
    ext j; refine Fin.succAboveCases k ?_ ?_ j
    · simp [φ, e, e_pi, EuclideanSpace.single]
    · intro i; simp [φ, e, e_pi, EuclideanSpace.single, Fin.succAbove_ne k i]
  have hφ_deriv : ∀ (y : Fin n → ℝ) (s : ℝ),
      HasDerivAt (φ y) (EuclideanSpace.single k (1 : ℝ)) s := fun y s ↦ by
    rw [show φ y = fun t ↦ φ y 0 + t • EuclideanSpace.single k (1 : ℝ) from funext (hφ_line y)]
    simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add (φ y 0)
  have hφ_norm : ∀ (y : Fin n → ℝ) (s₁ s₂ : ℝ), ‖φ y s₁ - φ y s₂‖ = |s₁ - s₂| := fun y s₁ s₂ ↦ by
    have hsub : φ y s₁ - φ y s₂ = (s₁ - s₂) • EuclideanSpace.single k (1 : ℝ) := by
      rw [hφ_line y s₁, hφ_line y s₂, sub_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  have h1d : ∀ y : Fin n → ℝ,
      ∫ s : ℝ, gradient f (φ y s) k ^ 2 * Real.exp (-f (φ y s)) ≤
        L * ∫ s : ℝ, Real.exp (-f (φ y s)) := fun y ↦ by
    let g : ℝ → ℝ := fun s ↦ f (φ y s)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (gradient f (φ y s) k) s := fun s ↦ by
      have hf_grad := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff (φ y s)).hasGradientAt
      have hcomp : HasDerivAt (fun s ↦ f (φ y s))
          ((innerSL ℝ (gradient f (φ y s))) (EuclideanSpace.single k (1 : ℝ))) s :=
        hf_grad.comp_hasDerivAt s (hφ_deriv y s)
      rwa [innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul] at hcomp
    have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
    have hderiv_eq : deriv g = fun s ↦ gradient f (φ y s) k := funext fun s ↦ (hg_deriv s).deriv
    have hglip : LipschitzWith ⟨L, hL⟩ (deriv g) := by
      refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
      change |deriv g s₁ - deriv g s₂| ≤ L * |s₁ - s₂|
      rw [hderiv_eq]
      have h2 : ‖gradient f (φ y s₁) - gradient f (φ y s₂)‖ ≤ L * ‖φ y s₁ - φ y s₂‖ := by
        simpa [dist_eq_norm] using (show dist (gradient f (φ y s₁)) (gradient f (φ y s₂)) ≤
          L * dist (φ y s₁) (φ y s₂) from hlip.dist_le_mul (φ y s₁) (φ y s₂))
      rw [hφ_norm y s₁ s₂] at h2
      exact (PiLp.norm_apply_le (gradient f (φ y s₁) - gradient f (φ y s₂)) k).trans h2
    have hglb : ∀ s : ℝ, a + μ / 2 * (s - xStar k) ^ 2 ≤ g s := fun s ↦ by
      have hsq : (s - xStar k) ^ 2 ≤ ‖φ y s - xStar‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [show (φ y s) k = s by simp [φ, e, e_pi]] using Finset.single_le_sum
          (f := fun j : Fin (n + 1) ↦ ((φ y s - xStar) j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
      nlinarith [hlb (φ y s)]
    simpa [g, hderiv_eq] using integral_deriv_sq_mul_exp_neg_le hg_diff hμ hL (xStar k) hglb hglip
  have hint_L_prod := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hcoord_int
  have hint_R_prod := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hZ_int
  have hLHS :
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)), gradient f x k ^ 2 * Real.exp (-f x) =
        ∫ y : Fin n → ℝ, ∫ s : ℝ, gradient f (φ y s) k ^ 2 * Real.exp (-f (φ y s)) :=
    (he_mp.integral_comp' (fun x ↦ gradient f x k ^ 2 * Real.exp (-f x))).symm.trans
      (integral_prod_symm _ hint_L_prod)
  have hRHS :
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)), Real.exp (-f x) =
        ∫ y : Fin n → ℝ, ∫ s : ℝ, Real.exp (-f (φ y s)) :=
    (he_mp.integral_comp' (fun x ↦ Real.exp (-f x))).symm.trans (integral_prod_symm _ hint_R_prod)
  rw [hLHS, hRHS, ← integral_const_mul]
  exact integral_mono hint_L_prod.integral_prod_right
    (hint_R_prod.integral_prod_right.const_mul L) h1d

/-- **Dalalyan–Karagulyan gradient second-moment bound**: for a differentiable $\mu$-strongly convex
potential $f : \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d) \to \mathbb{R}$ ($\mu > 0$)
with $L$-Lipschitz gradient ($L \ge 0$),
$\int \|\nabla f(x)\|^2\,\mathrm{d}\gamma_f(x) \le L d$. -/
theorem integral_norm_gradient_sq_gibbsMeasure_le_of_nonneg {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (hf_diff : Differentiable ℝ f) (hf : StrongConvexOn Set.univ μ f)
    (hlip : LipschitzWith ⟨L, hL⟩ (gradient f)) :
    ∫ x, ‖gradient f x‖ ^ 2 ∂(MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) ≤
      L * (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin 0), ‖gradient f x‖ ^ 2 = 0 := fun x ↦ by
      have : gradient f x = 0 := Subsingleton.elim _ _; simp [this]
    simp [hzero]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    obtain ⟨a, xStar, hlb⟩ := exists_quadratic_lower_bound_of_strongConvexOn hμ hf
    have hZ_int : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (-f x)) volume :=
      integrable_exp_neg_of_strongConvexOn hμ hf
    have hZ_pos : 0 < MeasureTheory.gibbsPartition (volume : Measure _) 1 f :=
      MeasureTheory.gibbsPartition_pos (by simpa using hZ_int)
    have hgrad_int :
        Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ‖gradient f x‖ ^ 2 * Real.exp (-f x)) volume := by
      have hg := integrable_norm_gradient_sq_gibbsMeasure hμ hL hf hlip
      rw [MeasureTheory.integrable_gibbsMeasure_iff (by simpa using hZ_int)] at hg
      simpa [smul_eq_mul, mul_comm] using hg
    have hcoord_int : ∀ k : Fin (n + 1),
        Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          gradient f x k ^ 2 * Real.exp (-f x)) volume := fun k ↦ by
      have hcont_k := (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp hlip.continuous)
      refine hgrad_int.mono' (((hcont_k.pow 2).mul
        (Real.continuous_exp.comp (continuous_of_strongConvexOn hf).neg)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (gradient f x) k) 2
    let Z : ℝ := MeasureTheory.gibbsPartition (volume : Measure _) 1 f
    have hsum_int :
        ∫ x : EuclideanSpace ℝ (Fin (n + 1)), ‖gradient f x‖ ^ 2 * Real.exp (-f x) ≤
          (L * ((n + 1 : ℕ) : ℝ)) * Z := by
      rw [show (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖gradient f x‖ ^ 2 * Real.exp (-f x)) =
          fun x ↦ ∑ k : Fin (n + 1), gradient f x k ^ 2 * Real.exp (-f x) from by
        ext x; rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul],
        integral_finsetSum _ fun k _ ↦ hcoord_int k]
      calc ∑ k : Fin (n + 1),
              ∫ x : EuclideanSpace ℝ (Fin (n + 1)), gradient f x k ^ 2 * Real.exp (-f x)
          ≤ ∑ _k : Fin (n + 1), L * ∫ x : EuclideanSpace ℝ (Fin (n + 1)), Real.exp (-f x) :=
            Finset.sum_le_sum fun k _ ↦ integral_coord_gradient_sq_mul_exp_neg_le
              hμ hL hf_diff hlb hlip hZ_int k (hcoord_int k)
        _ = (L * ((n + 1 : ℕ) : ℝ)) * Z := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              show Z = ∫ x, Real.exp (-(1 * f x)) from MeasureTheory.gibbsPartition_def _ _ _]
            simp [mul_assoc, mul_left_comm, mul_comm]
    rw [MeasureTheory.integral_gibbsMeasure,
      show (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (Real.exp (-(1 * f x)) / Z) • ‖gradient f x‖ ^ 2) =
        fun x ↦ Z⁻¹ * (‖gradient f x‖ ^ 2 * Real.exp (-f x)) from by
          ext x; rw [smul_eq_mul, one_mul, div_eq_inv_mul]; ring,
      integral_const_mul]
    calc Z⁻¹ * ∫ x : EuclideanSpace ℝ (Fin (n + 1)), ‖gradient f x‖ ^ 2 * Real.exp (-f x)
        ≤ Z⁻¹ * ((L * ((n + 1 : ℕ) : ℝ)) * Z) :=
          mul_le_mul_of_nonneg_left hsum_int (inv_nonneg.2 hZ_pos.le)
      _ = L * ((n + 1 : ℕ) : ℝ) := by
          rw [← mul_assoc, mul_comm _ (L * _), mul_assoc, inv_mul_cancel₀ hZ_pos.ne', mul_one]

/-- Exactness of the gradient second-moment bound for the standard Gaussian potential:
$\int \|\nabla(\tfrac{1}{2}\|y\|^2)(x)\|^2\,\mathrm{d}\mathcal{N}(0, I_d)(x) = d$. -/
theorem integral_norm_gradient_sq_stdGaussian {d : ℕ} :
    ∫ x : EuclideanSpace ℝ (Fin d),
      ‖gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = (d : ℝ) := by
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin d),
      gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := fun x ↦ by
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ)
    have hfd' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        (innerSL ℝ x) x := hfd.congr_fderiv (by ext v; simp [smul_eq_mul, nsmul_eq_mul])
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd').gradient
  simp_rw [hgrad]
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have hint_i : ∀ i : Fin d,
      Integrable (fun y : Fin d → ℝ ↦ (y i) ^ 2) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
    fun i ↦ by
      have hm : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
        simpa using (memLp_id_gaussianReal 2).integrable_sq
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
      exact (hmp.integrable_comp (by fun_prop : Continuous (fun t : ℝ ↦ t ^ 2)).aestronglyMeasurable
        ).mpr hm
  have heq : (fun y : Fin d → ℝ ↦ ‖WithLp.toLp 2 y‖ ^ 2) = fun y ↦ ∑ i : Fin d, (y i) ^ 2 := by
    ext y; rw [EuclideanSpace.real_norm_sq_eq]
  rw [heq, integral_finsetSum _ fun i _ ↦ hint_i i]
  have hi_eq : ∀ i : Fin d,
      ∫ y : Fin d → ℝ, (y i) ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = 1 :=
    fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
      have h := integral_map (φ := Function.eval i)
        (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (f := fun t : ℝ ↦ t ^ 2)
        hmp.measurable.aemeasurable (by fun_prop)
      have hvar := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id)
        aemeasurable_id (by simp)
      rw [hmp.map_eq] at h; rw [variance_id_gaussianReal] at hvar
      exact h.symm.trans (by simpa using hvar.symm)
  simp [hi_eq]

end GradientSecondMoment

/-! ### 3. Euclidean ball directional-averaging identity -/

section BallAveraging

private noncomputable def flipCoord {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 (Function.update (WithLp.ofLp z) i (-z i))
  invFun z := WithLp.toLp 2 (Function.update (WithLp.ofLp z) i (-z i))
  map_add' x y := by ext j; by_cases hj : j = i <;> simp [hj]; ring
  map_smul' c x := by ext j; by_cases hj : j = i <;> simp [hj]
  left_inv z := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv z := by ext j; by_cases hj : j = i <;> simp [hj]
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj]

private lemma flipCoord_apply {d : ℕ} (i j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    flipCoord i z j = if j = i then -z i else z j := by
  by_cases hj : j = i <;> simp [flipCoord, hj]

private lemma norm_div_norm_sq_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {a b : ℝ} (hb : 0 ≤ b) (ha : |a| ≤ b * ‖z‖) : ‖(a / ‖z‖ ^ 2) • z‖ ≤ b := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖z‖)]
  by_cases hz : ‖z‖ = 0
  · rw [hz, mul_zero]; exact hb
  · have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    calc |a| / ‖z‖ ^ 2 * ‖z‖ ≤ (b * ‖z‖) / ‖z‖ ^ 2 * ‖z‖ := by gcongr
      _ = b := by field_simp [hpos.ne']

private lemma integrableOn_inner_smul_closedBall {d : ℕ} (η : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (⟪v, z⟫_ℝ / ‖z‖ ^ 2) • z)
      (Metric.closedBall 0 η) volume :=
  Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
    (by fun_prop : Measurable _).aestronglyMeasurable (M := ‖v‖) (ae_of_all _ fun z ↦
      norm_div_norm_sq_smul_le (norm_nonneg v) (abs_real_inner_le_norm v z))

private lemma volume_closedBall_toReal_pos {d : ℕ} {η : ℝ} (hη : 0 < η) :
    0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal :=
  ENNReal.toReal_pos
    ((measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) hη).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne

/-- **Isotropic Euclidean ball directional averaging identity**: for $d > 0$, $\eta > 0$, and
any vector $v \in \mathbb{R}^d$,
$\frac{d}{\mathrm{vol}(B_\eta(0))} \int_{B_\eta(0)} \frac{\langle v, z\rangle}{\|z\|^2} z\,
\mathrm{d}z = v$. -/
theorem integral_closedBall_inner_smul_div_sq {d : ℕ} (hd : 0 < d) {η : ℝ} (hη : 0 < η)
    (v : EuclideanSpace ℝ (Fin d)) :
    ((d : ℝ) / (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal) •
      (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η,
        ((⟪v, z⟫_ℝ / ‖z‖ ^ 2) • z)) = v := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 η
  have hB_lt_top : volume B < ∞ := measure_closedBall_lt_top
  have hV_pos : 0 < (volume B).toReal := volume_closedBall_toReal_pos hη
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
      have := congr_fun (congrArg WithLp.ofLp h) ⟨0, hd⟩; simp [EuclideanSpace.single] at this⟩⟩
  have hpair_int : ∀ i j : Fin d,
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (z j * z i) / ‖z‖ ^ 2) B volume :=
    fun i j ↦ Measure.integrableOn_of_bounded hB_lt_top.ne
      (by fun_prop : Measurable _).aestronglyMeasurable (M := 1) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖z‖)]
        by_cases hz : ‖z‖ = 0
        · simp [hz]
        · rw [div_le_one (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)))]
          calc |z j * z i| = |z j| * |z i| := abs_mul _ _
            _ ≤ ‖z‖ * ‖z‖ := mul_le_mul (PiLp.norm_apply_le z j) (PiLp.norm_apply_le z i)
              (abs_nonneg _) (norm_nonneg z)
            _ = ‖z‖ ^ 2 := by ring)
  have hoff : ∀ i j : Fin d, j ≠ i → ∫ z in B, (z j * z i) / ‖z‖ ^ 2 = 0 := fun i j hji ↦ by
    let e := flipCoord i
    have he_pre : e ⁻¹' B = B := by ext z; simp [B, e, Metric.mem_closedBall, dist_zero_right]
    have hcomp : ∫ z in B, (z j * z i) / ‖z‖ ^ 2 = ∫ z in B, (e z j * e z i) / ‖e z‖ ^ 2 := by
      conv_rhs => rw [← he_pre]
      exact (e.measurePreserving.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
        (fun z ↦ (z j * z i) / ‖z‖ ^ 2) B).symm
    have hneg : ∫ z in B, (e z j * e z i) / ‖e z‖ ^ 2 = -∫ z in B, (z j * z i) / ‖z‖ ^ 2 := by
      have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (e z j * e z i) / ‖e z‖ ^ 2) =
          fun z ↦ -((z j * z i) / ‖z‖ ^ 2) := by
        ext z; simp only [e, flipCoord_apply, hji, ↓reduceIte, LinearIsometryEquiv.norm_map]; ring
      rw [heq, integral_neg]
    linarith
  have hdiag_eq : ∀ i k : Fin d,
      ∫ z in B, (z i) ^ 2 / ‖z‖ ^ 2 = ∫ z in B, (z k) ^ 2 / ‖z‖ ^ 2 := fun i k ↦ by
    let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)
    have he_pre : e ⁻¹' B = B := by ext z; simp [B, e, Metric.mem_closedBall, dist_zero_right]
    calc ∫ z in B, (z i) ^ 2 / ‖z‖ ^ 2
        = ∫ z in e ⁻¹' B, (e z k) ^ 2 / ‖e z‖ ^ 2 := by rw [he_pre]; congr 1 with z; simp [e]
      _ = ∫ z in B, (z k) ^ 2 / ‖z‖ ^ 2 := e.measurePreserving.setIntegral_preimage_emb
          e.toMeasurableEquiv.measurableEmbedding (fun z ↦ (z k) ^ 2 / ‖z‖ ^ 2) B
  have hdiag_val : ∀ i : Fin d,
      ∫ z in B, (z i) ^ 2 / ‖z‖ ^ 2 = (volume B).toReal / (d : ℝ) := fun i ↦ by
    have hsq_int : ∀ k : Fin d,
        Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z k) ^ 2 / ‖z‖ ^ 2) (volume.restrict B) :=
      fun k ↦ (hpair_int k k).congr (ae_of_all _ fun z ↦ by simp [sq])
    have hsum : (d : ℝ) * ∫ z in B, (z i) ^ 2 / ‖z‖ ^ 2 = ∫ z in B, ‖z‖ ^ 2 / ‖z‖ ^ 2 := by
      calc (d : ℝ) * ∫ z in B, (z i) ^ 2 / ‖z‖ ^ 2
          = ∑ k : Fin d, ∫ z in B, (z k) ^ 2 / ‖z‖ ^ 2 := by
            rw [Finset.sum_congr rfl fun k _ ↦ (hdiag_eq i k).symm, Finset.sum_const,
              Finset.card_fin, nsmul_eq_mul]
        _ = ∫ z in B, ∑ k : Fin d, (z k) ^ 2 / ‖z‖ ^ 2 :=
            (integral_finsetSum _ fun k _ ↦ hsq_int k).symm
        _ = ∫ z in B, ‖z‖ ^ 2 / ‖z‖ ^ 2 := by
            congr 1 with z; rw [← Finset.sum_div, EuclideanSpace.real_norm_sq_eq]
    have hae0 : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume, z ≠ 0 := by
      rw [ae_iff]; simp
    have hae_one : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / ‖z‖ ^ 2) =ᵐ[volume.restrict B]
        fun _ ↦ (1 : ℝ) :=
      (ae_restrict_of_ae hae0).mono fun z hz ↦ div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    rw [integral_congr_ae hae_one, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def] at hsum
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    field_simp [hd_pos.ne'] at hsum ⊢; linarith
  ext i
  rw [PiLp.smul_apply, smul_eq_mul]
  let proj_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hproj : (∫ z in B, (⟪v, z⟫_ℝ / ‖z‖ ^ 2) • z) i =
      ∫ z in B, (⟪v, z⟫_ℝ / ‖z‖ ^ 2) * z i := by
    change proj_i (∫ z in B, (⟪v, z⟫_ℝ / ‖z‖ ^ 2) • z) = _
    dsimp only [B]
    exact (proj_i.integral_comp_comm (integrableOn_inner_smul_closedBall η v)).symm
  have hdecomp : (fun z : EuclideanSpace ℝ (Fin d) ↦ (⟪v, z⟫_ℝ / ‖z‖ ^ 2) * z i) =
      fun z ↦ ∑ j : Fin d, v j * ((z j * z i) / ‖z‖ ^ 2) := by
    ext z; rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hproj, hdecomp, integral_finsetSum _ fun j _ ↦ (hpair_int i j).const_mul (v j)]
  have hsum_eval : (∑ j : Fin d, ∫ z in B, v j * ((z j * z i) / ‖z‖ ^ 2)) =
      v i * ((volume B).toReal / (d : ℝ)) := by
    have hterm : ∀ j : Fin d,
        ∫ z in B, v j * ((z j * z i) / ‖z‖ ^ 2) =
          if j = i then v i * ((volume B).toReal / (d : ℝ)) else 0 := fun j ↦ by
      rw [integral_const_mul]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; simp_rw [← sq]; rw [hdiag_val j]
      · simp only [hji, ↓reduceIte, hoff i j hji, mul_zero]
    simp [hterm]
  rw [hsum_eval]
  dsimp only [B] at hV_pos ⊢
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  field_simp [hd_pos.ne', hV_pos.ne']

/-- **Zero-order finite-difference gradient approximation on a Euclidean ball**: for $d > 0$,
$\eta > 0$, differentiable
$f : \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d) \to \mathbb{R}$ with $L$-Lipschitz
gradient ($L \ge 0$), and $x \in \mathbb{R}^d$,
$\bigl\|\nabla f(x) - \frac{d}{\mathrm{vol}(B_\eta(0))} \int_{B_\eta(0)}
\frac{f(x + z) - f(x)}{\|z\|^2} z\,\mathrm{d}z\bigr\| \le \frac{L \eta d}{2}$. -/
theorem norm_sub_integral_closedBall_finiteDiff_le {d : ℕ} (hd : 0 < d) {η : ℝ} (hη : 0 < η)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (hlip : LipschitzWith ⟨L, hL⟩ (gradient f)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x -
      ((d : ℝ) / (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal) •
        (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η,
          (((f (x + z) - f x) / ‖z‖ ^ 2) • z))‖ ≤ (L * η * (d : ℝ)) / 2 := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 η
  have hB_lt_top : volume B < ∞ := measure_closedBall_lt_top
  have hV_pos : 0 < (volume B).toReal := volume_closedBall_toReal_pos hη
  have hsmooth : TauCeti.HasLipschitzGrad L f (gradient f) :=
    ⟨hL, fun y ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff y).hasGradientAt,
      fun u v ↦ by
        simpa [dist_eq_norm] using
          (show dist (gradient f u) (gradient f v) ≤ L * dist u v from hlip.dist_le_mul u v)⟩
  have hquad : ∀ z : EuclideanSpace ℝ (Fin d),
      |f (x + z) - f x - ⟪gradient f x, z⟫_ℝ| ≤ L / 2 * ‖z‖ ^ 2 := fun z ↦ by
    simpa using hsmooth.abs_sub_sub_inner_le x (x + z)
  have hint_fd : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      ((f (x + z) - f x) / ‖z‖ ^ 2) • z) B volume := by
    have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ((f (x + z) - f x) / ‖z‖ ^ 2) • z) :=
      ((((hf_diff.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).measurable.div (continuous_norm.pow 2).measurable).smul measurable_id)
    refine Measure.integrableOn_of_bounded hB_lt_top.ne hmeas.aestronglyMeasurable
      (M := ‖gradient f x‖ + L / 2 * η)
      (ae_restrict_mem measurableSet_closedBall |>.mono fun z hz ↦ ?_)
    have hz_le : ‖z‖ ≤ η := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    have hsq : L / 2 * ‖z‖ ^ 2 ≤ (L / 2 * η) * ‖z‖ := by
      rw [sq, ← mul_assoc]; gcongr
    refine norm_div_norm_sq_smul_le (by positivity) ?_
    calc |f (x + z) - f x|
        = |(f (x + z) - f x - ⟪gradient f x, z⟫_ℝ) + ⟪gradient f x, z⟫_ℝ| := by ring_nf
      _ ≤ |f (x + z) - f x - ⟪gradient f x, z⟫_ℝ| + |⟪gradient f x, z⟫_ℝ| := abs_add_le _ _
      _ ≤ L / 2 * ‖z‖ ^ 2 + ‖gradient f x‖ * ‖z‖ :=
          add_le_add (hquad z) (abs_real_inner_le_norm (gradient f x) z)
      _ ≤ (‖gradient f x‖ + L / 2 * η) * ‖z‖ := by linarith
  have hdiff : gradient f x - ((d : ℝ) / (volume B).toReal) •
        (∫ z in B, (((f (x + z) - f x) / ‖z‖ ^ 2) • z)) =
      ((d : ℝ) / (volume B).toReal) •
        ∫ z in B, (((⟪gradient f x, z⟫_ℝ - (f (x + z) - f x)) / ‖z‖ ^ 2) • z) := by
    conv_lhs => rw [← integral_closedBall_inner_smul_div_sq hd hη (gradient f x)]
    rw [← smul_sub, ← integral_sub (integrableOn_inner_smul_closedBall η (gradient f x)) hint_fd]
    congr 2; ext z; rw [← sub_smul, ← sub_div]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have herr_le : ‖∫ z in B, (((⟪gradient f x, z⟫_ℝ - (f (x + z) - f x)) / ‖z‖ ^ 2) • z)‖ ≤
      (L / 2 * η) * (volume B).toReal := by
    refine norm_setIntegral_le_of_norm_le_const hB_lt_top fun z hz ↦ ?_
    have hz_le : ‖z‖ ≤ η := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    have hsq : L / 2 * ‖z‖ ^ 2 ≤ (L / 2 * η) * ‖z‖ := by
      rw [sq, ← mul_assoc]; gcongr
    refine norm_div_norm_sq_smul_le (by positivity) ?_
    have habs : |⟪gradient f x, z⟫_ℝ - (f (x + z) - f x)| ≤ L / 2 * ‖z‖ ^ 2 := by
      simpa [abs_sub_comm] using hquad z
    exact habs.trans hsq
  calc ((d : ℝ) / (volume B).toReal) *
          ‖∫ z in B, (((⟪gradient f x, z⟫_ℝ - (f (x + z) - f x)) / ‖z‖ ^ 2) • z)‖
      ≤ ((d : ℝ) / (volume B).toReal) * ((L / 2 * η) * (volume B).toReal) := by gcongr
    _ = (L * η * (d : ℝ)) / 2 := by field_simp [hV_pos.ne']

end BallAveraging

/-! ### 4. Asymptotic i.i.d. neighbor count limit -/

section NeighborCount

private lemma measurableSet_card_ball_gt {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (n M : ℕ) (R : ℝ) :
    MeasurableSet {p : E × (Fin n → E) |
      M < (Finset.univ.filter (fun j : Fin n ↦ ‖p.2 j - p.1‖ < R)).card} := by
  let g : E × (Fin n → E) → ℕ := fun p ↦ ∑ j : Fin n, if ‖p.2 j - p.1‖ < R then 1 else 0
  have hg_meas : Measurable g := Finset.measurable_sum _ fun j _ ↦
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
      measurable_const
  rw [show {p : E × (Fin n → E) |
      M < (Finset.univ.filter (fun j : Fin n ↦ ‖p.2 j - p.1‖ < R)).card} = g ⁻¹' Set.Ioi M by
    ext p; simp [g, Finset.sum_boole]]
  exact measurableSet_Ioi.preimage hg_meas

/-- **Asymptotic i.i.d. neighbor count limit**: for any i.i.d. sequence $(W_k)_{k \ge 0}$ with
common Borel probability law $\nu$ on a second-countable normed space, any radius $R > 0$, and any
threshold $M \in \mathbb{N}$, the probability that strictly more than $M$ samples among
$W_1, \dots, W_{N-1}$ lie within distance $R$ of $W_0$ converges to $1$ as $N \to \infty$. -/
theorem tendsto_measure_card_ball_gt_one {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {R : ℝ} (hR : 0 < R) (M : ℕ)
    {W : ℕ → Ω → E} (hind : iIndepFun W P) (hlaw : ∀ k, HasLaw (W k) ν P) :
    Filter.Tendsto
      (fun N : ℕ ↦ P.real {ω | M < ((Finset.Ico 1 N).filter
        (fun j ↦ ‖W j ω - W 0 ω‖ < R)).card})
      Filter.atTop (nhds 1) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  rw [← tendsto_add_atTop_iff_nat 1]
  have hprod_eq : ∀ n : ℕ,
      P.real {ω | M < ((Finset.Ico 1 (n + 1)).filter (fun j ↦ ‖W j ω - W 0 ω‖ < R)).card} =
        ∫ x : E, (Measure.pi fun _ : Fin n ↦ ν).real
          {z : Fin n → E | M < (Finset.univ.filter (fun j : Fin n ↦ ‖z j - x‖ < R)).card} ∂ν :=
    fun n ↦ by
      let Y : Ω → Fin (n + 1) → E := fun ω i ↦ W i.val ω
      have hY_law : P.map Y = Measure.pi (fun _ : Fin (n + 1) ↦ ν) := by
        dsimp only [Y]
        rw [(hind.precomp Fin.val_injective).map_fun_eq_pi_map
          (fun (i : Fin (n + 1)) ↦ (hlaw i.val).aemeasurable)]
        exact congrArg Measure.pi (funext fun i ↦ (hlaw i.val).map_eq)
      let e : (Fin (n + 1) → E) ≃ᵐ E × (Fin n → E) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
      have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ ν)
          (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
      have hY_meas : AEMeasurable Y P := AEMeasurable.of_eval fun i ↦ (hlaw i.val).aemeasurable
      have hΦ_meas : AEMeasurable (e ∘ Y) P := e.measurable.comp_aemeasurable hY_meas
      have hΦ_law : P.map (e ∘ Y) = ν.prod (Measure.pi fun _ : Fin n ↦ ν) := by
        rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hY_meas,
          hY_law, he_mp.map_eq]
      let A : Set (E × (Fin n → E)) :=
        {p | M < (Finset.univ.filter (fun j : Fin n ↦ ‖p.2 j - p.1‖ < R)).card}
      have hA_meas : MeasurableSet A := measurableSet_card_ball_gt n M R
      have hS_eq : {ω | M < ((Finset.Ico 1 (n + 1)).filter (fun j ↦ ‖W j ω - W 0 ω‖ < R)).card} =
          (e ∘ Y) ⁻¹' A := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, Function.comp_apply, e, Y,
          MeasurableEquiv.piFinSuccAbove_apply]
        have hcard :
            ((Finset.Ico 1 (n + 1)).filter (fun j ↦ ‖W j ω - W 0 ω‖ < R)).card =
              (Finset.univ.filter (fun j : Fin n ↦ ‖W j.succ.val ω - W 0 ω‖ < R)).card := by
          refine Finset.card_bij (fun j hj ↦ ⟨j - 1, Nat.sub_lt_left_of_lt_add
              (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
              (by simpa [add_comm] using (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2)⟩)
            (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j hj ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ, true_and,
              Fin.val_succ] at hj ⊢
            rw [Nat.sub_add_cancel hj.1.1]; exact hj.2
          · simp only [Finset.mem_filter, Finset.mem_Ico, Fin.mk.injEq] at hj₁ hj₂ h; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hj
            exact ⟨j.val + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hj⟩,
              Fin.ext (Nat.add_sub_cancel j.val 1)⟩
        rw [hcard]; rfl
      rw [hS_eq, ← map_measureReal_apply_of_aemeasurable hΦ_meas hA_meas, hΦ_law,
        measureReal_def, Measure.prod_apply hA_meas,
        ← integral_toReal (measurable_measure_prodMk_left hA_meas).aemeasurable
          (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
      congr 1 with x
  simp_rw [hprod_eq]
  let G : ℕ → E → ℝ := fun n x ↦ (Measure.pi fun _ : Fin n ↦ ν).real
    {z : Fin n → E | M < (Finset.univ.filter (fun j : Fin n ↦ ‖z j - x‖ < R)).card}
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G n) ν := fun n ↦
    (measurable_measure_prodMk_left (measurableSet_card_ball_gt n M R)
      ).ennreal_toReal.aestronglyMeasurable
  have hG_bound : ∀ n : ℕ, ∀ᵐ x ∂ν, ‖G n x‖ ≤ (1 : ℝ) := fun n ↦ ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hG_lim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ G n x) atTop (𝓝 1) := by
    classical
    filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
    let p : ℝ := ν.real (Metric.ball x R)
    have hp_pos : 0 < p := ENNReal.toReal_pos
      (Measure.mem_support_iff_forall x |>.mp hx (Metric.ball x R)
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).ne' (measure_lt_top _ _).ne
    let f_x : E → ℝ := Set.indicator (Metric.ball x R) (fun _ ↦ 1)
    have hf_meas : AEMeasurable f_x ν :=
      (measurable_const.indicator measurableSet_ball).aemeasurable
    have hf_01 : ∀ᵐ y ∂ν, f_x y ∈ Set.Icc (0 : ℝ) 1 := ae_of_all _ fun y ↦ by
      dsimp [f_x]; rw [Set.indicator_apply]; split_ifs <;> norm_num
    have hf_int : ∫ y, f_x y ∂ν = p := by
      rw [integral_indicator measurableSet_ball, setIntegral_one_eq_measureReal]
    have hbound_n : ∀ n : ℕ, (M : ℝ) < (n : ℝ) * (p / 2) →
        1 - G n x ≤ (1 / 4 : ℝ) / ((n : ℝ) * (p / 2) ^ 2) := fun n hn_large ↦ by
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
        subst h; simp at hn_large; linarith [Nat.cast_nonneg (α := ℝ) M]
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
      let S_x : Set (Fin n → E) :=
        {z : Fin n → E | M < (Finset.univ.filter (fun j : Fin n ↦ ‖z j - x‖ < R)).card}
      have hS_meas : MeasurableSet S_x :=
        (measurableSet_card_ball_gt n M R).preimage (measurable_const.prodMk measurable_id)
      have hsub : S_xᶜ ⊆
          {z : Fin n → E | p / 2 ≤ |(∑ j : Fin n, f_x (z j)) / (Fintype.card (Fin n) : ℝ) -
            ∫ a, f_x a ∂ν|} := fun z hz ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, S_x] at hz
        have hsum_card : ∑ j : Fin n, f_x (z j) =
            ((Finset.univ.filter (fun j : Fin n ↦ ‖z j - x‖ < R)).card : ℝ) := by
          dsimp only [f_x]; simp_rw [Set.indicator_apply, Metric.mem_ball, dist_eq_norm]
          rw [Finset.sum_boole]
        simp only [Set.mem_ofPred_eq, Fintype.card_fin, hsum_card, hf_int]
        have hle_M : ((Finset.univ.filter (fun j : Fin n ↦ ‖z j - x‖ < R)).card : ℝ) / (n : ℝ) ≤
            (M : ℝ) / (n : ℝ) := by gcongr
        have hM_lt : (M : ℝ) / (n : ℝ) < p / 2 :=
          (div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by linarith)
        rw [abs_of_neg (sub_neg.mpr (by linarith)), neg_sub]; linarith
      rw [(probReal_compl_eq_one_sub hS_meas).symm]
      refine (measureReal_mono hsub).trans
        ((TauCeti.measureReal_pi_deviation_le (ι := Fin n) hf_meas hf_01
          (half_pos hp_pos)).trans_eq ?_)
      rw [Fintype.card_fin]; norm_num
    have htend_rhs : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) / ((n : ℝ) * (p / 2) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    have hev_large : ∀ᶠ n : ℕ in atTop, (M : ℝ) < (n : ℝ) * (p / 2) :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).eventually_gt_atTop (M : ℝ)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
        (Eventually.of_forall fun n ↦ sub_nonneg.mpr measureReal_le_one)
        (hev_large.mono fun n hn ↦ hbound_n n hn))
  simpa using tendsto_integral_of_dominated_convergence (fun _ : E ↦ (1 : ℝ))
    hG_meas (integrable_const 1) hG_bound hG_lim

end NeighborCount

end ProbabilityTheory
