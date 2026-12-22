/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Expected Smoothness and Nonconvex Stochastic Gradient Descent

Coordinate-free theory of the expected smoothness (ABC) second-moment condition and nonconvex
stochastic gradient descent (SGD) on real Hilbert spaces `E`, following Khaled and Richtárik
(2022, *Transactions on Machine Learning Research*) and Nesterov (2018):

- Riesz gradient identification `Optimization.hasLipschitzGrad_gradient_eq` (`∇ f x = g x`) and
  the self-bounding smoothness inequality `Optimization.norm_grad_sq_le_two_mul_sub_of_bddBelow`
  (`‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar)`) valid for arbitrary lower bounds `fStar ≤ f y` without
  assuming attainment of a global minimizer.
- Sample-level expected smoothness `Optimization.integral_norm_grad_sq_le_expected_smoothness`
  bounding `∫ ξ, ‖G ξ x‖ ^ 2 ∂ν` by `2 * L * ((∫ ξ, F ξ x ∂ν) - fStar) + 2 * L * (fStar -
  ∫ ξ, fStarXi ξ ∂ν)` for families of `L`-smooth sample functions bounded below by `fStarXi ξ`.
- The ABC expected smoothness predicate `Optimization.HasExpectedSmoothness`, parameter
  monotonicity, specialization to exact gradients and smooth stochastic sample models, Bochner
  integrability of post-step values `f (x - η • g ω)`, and one-step expected descent
  `Optimization.integral_sub_smul_sub_le_of_hasExpectedSmoothness`.
- Weighted telescoping recurrences and nonconvex SGD stationarity guarantees for the BC regime
  (`A = 0`, `Optimization.sgd_min_norm_grad_sq_le_of_bc`), the general ABC regime (`0 ≤ A`,
  `Optimization.sgd_min_norm_grad_sq_le_of_abc`), and the constant-factor exponential bound
  `Optimization.sgd_min_norm_grad_sq_le_exp_of_abc` under `L * A * η ^ 2 * T ≤ 1`.
- Non-vacuity and sharpness witnesses on `ℝ`: a Rademacher quadratic stochastic model with
  strictly positive `(L, A, B, C)` and genuinely random iterates, and the boundary-violating
  stepsize counterexample `η = 2 > 1 / (L * B)` exhibiting non-decaying gradient norms.

## Main declarations

- **Gradient bridge & self-bounding inequality**: `Optimization.hasLipschitzGrad_gradient_eq`,
  `Optimization.hasLipschitzGrad_gradient_funext`,
  `Optimization.norm_grad_sq_le_two_mul_sub_of_bddBelow`,
  `Optimization.norm_gradient_sq_le_two_mul_sub_of_bddBelow`.
- **Sample expected smoothness**: `Optimization.integral_norm_grad_sq_le_two_mul_sub`,
  `Optimization.integral_norm_grad_sq_le_expected_smoothness`.
- **ABC expected smoothness & one-step descent**: `Optimization.HasExpectedSmoothness`,
  `Optimization.hasExpectedSmoothness_def`, `Optimization.hasExpectedSmoothness_iff`,
  `Optimization.HasExpectedSmoothness.mono`, `Optimization.hasExpectedSmoothness_const_gradient`,
  `Optimization.hasExpectedSmoothness_of_sample_lipschitzGrad`,
  `Optimization.HasExpectedSmoothness.integrable_apply_sub_smul`,
  `Optimization.HasExpectedSmoothness.integral_sub_smul_sub_le`,
  `Optimization.integral_sub_smul_sub_le_of_hasExpectedSmoothness`.
- **Weighted telescoping & nonconvex SGD rates**: `Optimization.avg_le_of_bc_recurrence`,
  `Optimization.min_le_of_bc_recurrence`, `Optimization.avg_le_of_abc_recurrence`,
  `Optimization.min_le_of_abc_recurrence`, `Optimization.avg_le_exp_of_abc_recurrence`,
  `Optimization.min_le_exp_of_abc_recurrence`, `Optimization.sgd_one_step_expected_descent`,
  `Optimization.sgd_avg_norm_grad_sq_le_of_bc`, `Optimization.sgd_min_norm_grad_sq_le_of_bc`,
  `Optimization.sgd_avg_norm_grad_sq_le_of_abc`, `Optimization.sgd_min_norm_grad_sq_le_of_abc`,
  `Optimization.sgd_avg_norm_grad_sq_le_exp_of_abc`,
  `Optimization.sgd_min_norm_grad_sq_le_exp_of_abc`.
- **Witnesses & sharpness**: `Optimization.exists_rademacher_expected_smoothness_witness`,
  `Optimization.sgd_oscillation_of_stepsize_two`,
  `Optimization.exists_sgd_bc_stepsize_counterexample`.

## References

* Shaocong Ma, Heng Huang, *On the Optimal Construction of Unbiased Gradient Estimators for
  Zeroth-Order Optimization*, arXiv:2510.19953 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal Gradient InnerProductSpace

namespace Optimization

/-! ### Smoothness gradient bridge and self-bounding suboptimality inequality -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma apply_sub_smul_le_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) (x d : E) (η : ℝ) :
    f (x - η • d) ≤ f x - η * ⟪g x, d⟫_ℝ + L / 2 * η ^ 2 * ‖d‖ ^ 2 := by
  have h := hf.apply_le_add_inner_add_div_norm_sq x (x - η • d)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

/-- Self-bounding gradient-norm inequality for an `L`-smooth function bounded below by `fStar`:
if `TauCeti.HasLipschitzGrad L f g` and `∀ y, fStar ≤ f y`, then
`‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar)` for all `x : E`, without requiring an attained minimizer. -/
theorem norm_grad_sq_le_two_mul_sub_of_bddBelow {L fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) (hlow : ∀ y : E, fStar ≤ f y) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  rcases hf.nonneg.eq_or_lt with hL0 | hLpos
  · have hgx : g x = 0 := by
      by_contra hne
      have hpos : 0 < ‖g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      let t : ℝ := (f x - fStar + 1) / ‖g x‖ ^ 2
      have hdesc := apply_sub_smul_le_of_hasLipschitzGrad hf x (g x) t
      rw [← hL0, zero_div, zero_mul, zero_mul, add_zero, real_inner_self_eq_norm_sq] at hdesc
      have ht : t * ‖g x‖ ^ 2 = f x - fStar + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith [hlow (x - t • g x)]
    simp [hgx, ← hL0]
  · have hdesc := apply_sub_smul_le_of_hasLipschitzGrad hf x (g x) L⁻¹
    rw [real_inner_self_eq_norm_sq] at hdesc
    have halg : -L⁻¹ * ‖g x‖ ^ 2 + L / 2 * (L⁻¹) ^ 2 * ‖g x‖ ^ 2 = -(2 * L)⁻¹ * ‖g x‖ ^ 2 := by
      field_simp [hLpos.ne']; ring
    have hmul : 2 * L * ((2 * L)⁻¹ * ‖g x‖ ^ 2) ≤ 2 * L * (f x - fStar) :=
      mul_le_mul_of_nonneg_left (by linarith [hlow (x - L⁻¹ • g x)]) (by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul

/-- Expected squared sample-gradient bound for `L`-smooth sample functions `F ξ` bounded below
by `fStarXi ξ`: `∫ ξ, ‖G ξ x‖ ^ 2 ∂ν ≤ 2 * L * ((∫ ξ, F ξ x ∂ν) - ∫ ξ, fStarXi ξ ∂ν)`. -/
theorem integral_norm_grad_sq_le_two_mul_sub {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {L : ℝ} {F : Ξ → E → ℝ} {G : Ξ → E → E} {fStarXi : Ξ → ℝ} {x : E}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (G ξ)) (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y)
    (hfStarXi : Integrable fStarXi ν) (hFx : Integrable (fun ξ ↦ F ξ x) ν)
    (hGx : Integrable (fun ξ ↦ ‖G ξ x‖ ^ 2) ν) :
    ∫ ξ, ‖G ξ x‖ ^ 2 ∂ν ≤ 2 * L * ((∫ ξ, F ξ x ∂ν) - ∫ ξ, fStarXi ξ ∂ν) := by
  have hpt : ∀ ξ, ‖G ξ x‖ ^ 2 ≤ 2 * L * (F ξ x - fStarXi ξ) :=
    fun ξ ↦ norm_grad_sq_le_two_mul_sub_of_bddBelow (hF ξ) (hlow ξ) x
  calc
    ∫ ξ, ‖G ξ x‖ ^ 2 ∂ν ≤ ∫ ξ, 2 * L * (F ξ x - fStarXi ξ) ∂ν :=
      integral_mono hGx ((hFx.sub hfStarXi).const_mul (2 * L)) hpt
    _ = 2 * L * ((∫ ξ, F ξ x ∂ν) - ∫ ξ, fStarXi ξ ∂ν) := by
      rw [integral_const_mul, integral_sub hFx hfStarXi]

/-- Expected smoothness decomposition for smooth sample objectives: for any reference scalar
`fStar : ℝ`, `∫ ξ, ‖G ξ x‖ ^ 2 ∂ν` is bounded above by
`2 * L * ((∫ ξ, F ξ x ∂ν) - fStar) + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)`. -/
theorem integral_norm_grad_sq_le_expected_smoothness {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {L : ℝ} (fStar : ℝ) {F : Ξ → E → ℝ} {G : Ξ → E → E} {fStarXi : Ξ → ℝ} {x : E}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (G ξ)) (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y)
    (hfStarXi : Integrable fStarXi ν) (hFx : Integrable (fun ξ ↦ F ξ x) ν)
    (hGx : Integrable (fun ξ ↦ ‖G ξ x‖ ^ 2) ν) :
    ∫ ξ, ‖G ξ x‖ ^ 2 ∂ν ≤
      2 * L * ((∫ ξ, F ξ x ∂ν) - fStar) + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν) := by
  linarith [integral_norm_grad_sq_le_two_mul_sub hF hlow hfStarXi hFx hGx]

end InnerProduct

/-! ### Complete Hilbert spaces: gradient bridge and ABC expected smoothness -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a real Hilbert space, the gradient field in `TauCeti.HasLipschitzGrad L f g` coincides
pointwise with Mathlib's Riesz gradient `∇ f`. -/
theorem hasLipschitzGrad_gradient_eq {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) (x : E) : ∇ f x = g x := by
  have hfd : HasFDerivAt f (toDual ℝ E (g x)) x :=
    (hf.hasFDerivAt x).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Functional identity `∇ f = g` on a real Hilbert space when
`TauCeti.HasLipschitzGrad L f g` holds. -/
theorem hasLipschitzGrad_gradient_funext {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) : ∇ f = g :=
  funext (hasLipschitzGrad_gradient_eq hf)

/-- Riesz-gradient specialization of `Optimization.norm_grad_sq_le_two_mul_sub_of_bddBelow`. -/
theorem norm_gradient_sq_le_two_mul_sub_of_bddBelow {L fStar : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y : E, fStar ≤ f y) (x : E) :
    ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - fStar) :=
  norm_grad_sq_le_two_mul_sub_of_bddBelow hf hlow x

/-- The ABC expected smoothness condition for a random gradient estimator `g : Ω → E` of `f` at
`x : E` under measure `P` with reference value `fStar` and constants `(A, B, C)`: `g` is Bochner
integrable, lies in `L^2(P)`, is unbiased (`∫ ω, g ω ∂P = ∇ f x`), and satisfies
`∫ ω, ‖g ω‖ ^ 2 ∂P ≤ 2 * A * (f x - fStar) + B * ‖∇ f x‖ ^ 2 + C`. -/
def HasExpectedSmoothness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : E → ℝ)
    (fStar A B C : ℝ) (x : E) (g : Ω → E) : Prop :=
  Integrable g P ∧ MemLp g 2 P ∧ (∫ ω, g ω ∂P = ∇ f x) ∧
    ∫ ω, ‖g ω‖ ^ 2 ∂P ≤ 2 * A * (f x - fStar) + B * ‖∇ f x‖ ^ 2 + C

/-- Definitional unfolding of `Optimization.HasExpectedSmoothness`. -/
theorem hasExpectedSmoothness_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : E → ℝ)
    (fStar A B C : ℝ) (x : E) (g : Ω → E) :
    HasExpectedSmoothness P f fStar A B C x g =
      (Integrable g P ∧ MemLp g 2 P ∧ (∫ ω, g ω ∂P = ∇ f x) ∧
        ∫ ω, ‖g ω‖ ^ 2 ∂P ≤ 2 * A * (f x - fStar) + B * ‖∇ f x‖ ^ 2 + C) := by
  unfold HasExpectedSmoothness; rfl

/-- Characterization of `Optimization.HasExpectedSmoothness` as a four-way conjunction. -/
theorem hasExpectedSmoothness_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : E → ℝ}
    {fStar A B C : ℝ} {x : E} {g : Ω → E} :
    HasExpectedSmoothness P f fStar A B C x g ↔
      Integrable g P ∧ MemLp g 2 P ∧ (∫ ω, g ω ∂P = ∇ f x) ∧
        ∫ ω, ‖g ω‖ ^ 2 ∂P ≤ 2 * A * (f x - fStar) + B * ‖∇ f x‖ ^ 2 + C := by
  unfold HasExpectedSmoothness; rfl

namespace HasExpectedSmoothness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : E → ℝ}
  {fStar A A' B B' C C' L : ℝ} {x : E} {g : Ω → E}

/-- Bochner integrability of an estimator satisfying `HasExpectedSmoothness`. -/
theorem integrable (h : HasExpectedSmoothness P f fStar A B C x g) : Integrable g P :=
  (hasExpectedSmoothness_iff.mp h).1

/-- `L^2` membership of an estimator satisfying `HasExpectedSmoothness`. -/
theorem memLp_two (h : HasExpectedSmoothness P f fStar A B C x g) : MemLp g 2 P :=
  (hasExpectedSmoothness_iff.mp h).2.1

/-- Integrability of `ω ↦ ‖g ω‖ ^ 2` under `HasExpectedSmoothness`. -/
theorem integrable_norm_sq (h : HasExpectedSmoothness P f fStar A B C x g) :
    Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
  h.memLp_two.integrable_norm_pow two_ne_zero

/-- Unbiasedness `∫ ω, g ω ∂P = ∇ f x` under `HasExpectedSmoothness`. -/
theorem integral_eq_gradient (h : HasExpectedSmoothness P f fStar A B C x g) :
    ∫ ω, g ω ∂P = ∇ f x :=
  (hasExpectedSmoothness_iff.mp h).2.2.1

/-- ABC second-moment bound under `HasExpectedSmoothness`. -/
theorem integral_norm_sq_le (h : HasExpectedSmoothness P f fStar A B C x g) :
    ∫ ω, ‖g ω‖ ^ 2 ∂P ≤ 2 * A * (f x - fStar) + B * ‖∇ f x‖ ^ 2 + C :=
  (hasExpectedSmoothness_iff.mp h).2.2.2

/-- Monotonicity of `Optimization.HasExpectedSmoothness` in `(A, B, C)` when `fStar ≤ f x`. -/
theorem mono (h : HasExpectedSmoothness P f fStar A B C x g) (hfx : fStar ≤ f x)
    (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') :
    HasExpectedSmoothness P f fStar A' B' C' x g := by
  rw [hasExpectedSmoothness_iff]
  refine ⟨h.integrable, h.memLp_two, h.integral_eq_gradient, h.integral_norm_sq_le.trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (show 2 * A ≤ 2 * A' by linarith) (sub_nonneg.mpr hfx)
  have h2 := mul_le_mul_of_nonneg_right hB (sq_nonneg ‖∇ f x‖)
  linarith

/-- On a probability space, if `TauCeti.HasLipschitzGrad L f (∇ f)` and
`HasExpectedSmoothness P f fStar A B C x g`, then `ω ↦ f (x - η • g ω)` is integrable. -/
theorem integrable_apply_sub_smul [IsProbabilityMeasure P]
    (hf : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg : HasExpectedSmoothness P f fStar A B C x g) (η : ℝ) :
    Integrable (fun ω ↦ f (x - η • g ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (x - η • g ω)) P :=
    hf.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (hg.integrable.aestronglyMeasurable.const_smul η))
  have hdom : Integrable
      (fun ω ↦ |f x| + |η| * ‖∇ f x‖ * ‖g ω‖ + L / 2 * η ^ 2 * ‖g ω‖ ^ 2) P :=
    ((integrable_const |f x|).add (hg.integrable.norm.const_mul (|η| * ‖∇ f x‖))).add
      (hg.integrable_norm_sq.const_mul (L / 2 * η ^ 2))
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_eq_abs]
  have hquad := hf.abs_sub_sub_inner_le x (x - η • g ω)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hquad
  have hinner : |η * ⟪∇ f x, g ω⟫_ℝ| ≤ |η| * ‖∇ f x‖ * ‖g ω‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (∇ f x) (g ω)) (abs_nonneg η)
  have ht1 := abs_add_le (f (x - η • g ω) - f x - -(η * ⟪∇ f x, g ω⟫_ℝ))
    (f x + -(η * ⟪∇ f x, g ω⟫_ℝ))
  have ht2 := abs_add_le (f x) (-(η * ⟪∇ f x, g ω⟫_ℝ))
  rw [show (f (x - η • g ω) - f x - -(η * ⟪∇ f x, g ω⟫_ℝ)) + (f x + -(η * ⟪∇ f x, g ω⟫_ℝ)) =
    f (x - η • g ω) by ring] at ht1
  rw [abs_neg] at ht2
  linarith

/-- One-step expected suboptimality descent from a deterministic point `x` under
`HasExpectedSmoothness` on a probability space. -/
theorem integral_sub_smul_sub_le [IsProbabilityMeasure P]
    (hf : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg : HasExpectedSmoothness P f fStar A B C x g) (η : ℝ) :
    ∫ ω, (f (x - η • g ω) - fStar) ∂P ≤
      (1 + L * A * η ^ 2) * (f x - fStar) -
        η * (1 - L * B * η / 2) * ‖∇ f x‖ ^ 2 + L * C * η ^ 2 / 2 := by
  have hint_lhs : Integrable (fun ω ↦ f (x - η • g ω) - fStar) P :=
    (hg.integrable_apply_sub_smul hf η).sub (integrable_const fStar)
  have hint_in : Integrable (fun ω ↦ η * ⟪∇ f x, g ω⟫_ℝ) P :=
    (hg.integrable.const_inner (∇ f x)).const_mul η
  have hint_sub : Integrable (fun ω ↦ (f x - fStar) - η * ⟪∇ f x, g ω⟫_ℝ) P :=
    (integrable_const (f x - fStar)).sub hint_in
  have hint_q : Integrable (fun ω ↦ L / 2 * η ^ 2 * ‖g ω‖ ^ 2) P :=
    hg.integrable_norm_sq.const_mul (L / 2 * η ^ 2)
  have hmono : ∫ ω, (f (x - η • g ω) - fStar) ∂P ≤
      ∫ ω, ((f x - fStar) - η * ⟪∇ f x, g ω⟫_ℝ + L / 2 * η ^ 2 * ‖g ω‖ ^ 2) ∂P :=
    integral_mono hint_lhs (hint_sub.add hint_q) fun ω ↦ by
      linarith [apply_sub_smul_le_of_hasLipschitzGrad hf x (g ω) η]
  rw [integral_add hint_sub hint_q, integral_sub (integrable_const (f x - fStar)) hint_in,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_inner hg.integrable (∇ f x), hg.integral_eq_gradient,
    real_inner_self_eq_norm_sq] at hmono
  have hLη : 0 ≤ L / 2 * η ^ 2 := by have := hf.nonneg; positivity
  linarith [mul_le_mul_of_nonneg_left hg.integral_norm_sq_le hLη]

end HasExpectedSmoothness

/-- On any probability space, the exact gradient `fun _ ↦ ∇ f x` satisfies
`Optimization.HasExpectedSmoothness P f fStar 0 1 0 x (fun _ ↦ ∇ f x)`. -/
theorem hasExpectedSmoothness_const_gradient {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : E → ℝ) (fStar : ℝ) (x : E) :
    HasExpectedSmoothness P f fStar 0 1 0 x (fun _ ↦ ∇ f x) := by
  rw [hasExpectedSmoothness_iff]
  exact ⟨integrable_const (∇ f x), memLp_const (∇ f x), by simp, by simp⟩

/-- Realization of `Optimization.HasExpectedSmoothness` from smooth sample objectives with
parameters `A = L`, `B = 0`, and `C = 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)`. -/
theorem hasExpectedSmoothness_of_sample_lipschitzGrad {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L : ℝ} {f : E → ℝ} (fStar : ℝ)
    {F : Ξ → E → ℝ} {G : Ξ → E → E} {fStarXi : Ξ → ℝ} {x : E}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (G ξ)) (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y)
    (hfStarXi : Integrable fStarXi ν) (hFx : Integrable (fun ξ ↦ F ξ x) ν)
    (hf_eq : f x = ∫ ξ, F ξ x ∂ν) (hG_mem : MemLp (fun ξ ↦ G ξ x) 2 ν)
    (hG_unb : ∫ ξ, G ξ x ∂ν = ∇ f x) :
    HasExpectedSmoothness ν f fStar L 0 (2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) x
      (fun ξ ↦ G ξ x) := by
  rw [hasExpectedSmoothness_iff]
  refine ⟨hG_mem.integrable one_le_two, hG_mem, hG_unb, ?_⟩
  have h := integral_norm_grad_sq_le_expected_smoothness fStar hF hlow hfStarXi hFx
    (hG_mem.integrable_norm_pow two_ne_zero)
  rw [← hf_eq] at h
  linarith

/-- Standalone form of `Optimization.HasExpectedSmoothness.integral_sub_smul_sub_le`. -/
theorem integral_sub_smul_sub_le_of_hasExpectedSmoothness {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L fStar A B C η : ℝ} {f : E → ℝ} {x : E}
    {g : Ω → E} (hf : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg : HasExpectedSmoothness P f fStar A B C x g) :
    ∫ ω, (f (x - η • g ω) - fStar) ∂P ≤
      (1 + L * A * η ^ 2) * (f x - fStar) -
        η * (1 - L * B * η / 2) * ‖∇ f x‖ ^ 2 + L * C * η ^ 2 / 2 :=
  hg.integral_sub_smul_sub_le hf η

end Hilbert

/-! ### Weighted telescoping recurrences for BC and ABC expected descent -/

section Recurrence

private lemma inf_range_le_avg {T : ℕ} (hT : 0 < T) (gradSq : ℕ → ℝ) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT)) gradSq ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, gradSq t := by
  let m :=
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT)) gradSq
  have hsum : (T : ℝ) * m ≤ ∑ t ∈ Finset.range T, gradSq t := by
    calc
      (T : ℝ) * m = ∑ _t ∈ Finset.range T, m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, gradSq t :=
        Finset.sum_le_sum fun t ht ↦ Finset.inf'_le gradSq ht
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul] at hmul

private lemma half_eta_mul_le {L B η gsq : ℝ} (hη : 0 < η) (hLBη : L * B * η ≤ 1)
    (hgsq : 0 ≤ gsq) : η / 2 * gsq ≤ η * (1 - L * B * η / 2) * gsq := by
  have hcoef : η / 2 ≤ η * (1 - L * B * η / 2) := by
    have hhalf : (1 : ℝ) / 2 ≤ 1 - L * B * η / 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hhalf hη.le
    linarith
  exact mul_le_mul_of_nonneg_right hcoef hgsq

/-- Average-iterate bound for the BC (`A = 0`) descent recurrence. -/
theorem avg_le_of_bc_recurrence {L B C η : ℝ} {T : ℕ} {δ gradSq : ℕ → ℝ}
    (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T) (hδT : 0 ≤ δ T)
    (hgrad_nn : ∀ t < T, 0 ≤ gradSq t)
    (hstep : ∀ t < T,
      δ (t + 1) ≤ δ t - η * (1 - L * B * η / 2) * gradSq t + L * C * η ^ 2 / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, gradSq t ≤ L * C * η + 2 / (η * (T : ℝ)) * δ 0 := by
  have hterm : ∀ t ∈ Finset.range T,
      η / 2 * gradSq t ≤ (δ t - δ (t + 1)) + L * C * η ^ 2 / 2 := by
    intro t ht
    have ht' : t < T := Finset.mem_range.mp ht
    linarith [hstep t ht', half_eta_mul_le hη hLBη (hgrad_nn t ht')]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub', Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum' : η / 2 * ∑ t ∈ Finset.range T, gradSq t ≤ δ 0 + (T : ℝ) * (L * C * η ^ 2 / 2) := by
    linarith
  have hscale := mul_le_mul_of_nonneg_left hsum' (show 0 ≤ 2 / (η * (T : ℝ)) by positivity)
  have h_lhs : 2 / (η * (T : ℝ)) * (η / 2 * ∑ t ∈ Finset.range T, gradSq t) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, gradSq t := by field_simp [hη.ne', hTpos.ne']
  have h_rhs : 2 / (η * (T : ℝ)) * (δ 0 + (T : ℝ) * (L * C * η ^ 2 / 2)) =
      L * C * η + 2 / (η * (T : ℝ)) * δ 0 := by field_simp [hη.ne', hTpos.ne']; ring
  linarith

/-- Best-iterate bound for the BC (`A = 0`) descent recurrence. -/
theorem min_le_of_bc_recurrence {L B C η : ℝ} {T : ℕ} {δ gradSq : ℕ → ℝ}
    (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T) (hδT : 0 ≤ δ T)
    (hgrad_nn : ∀ t < T, 0 ≤ gradSq t)
    (hstep : ∀ t < T,
      δ (t + 1) ≤ δ t - η * (1 - L * B * η / 2) * gradSq t + L * C * η ^ 2 / 2) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT)) gradSq ≤
      L * C * η + 2 / (η * (T : ℝ)) * δ 0 :=
  (inf_range_le_avg hT gradSq).trans (avg_le_of_bc_recurrence hη hLBη hT hδT hgrad_nn hstep)

/-- Average-iterate bound for the general ABC descent recurrence via division-free geometric
weighting. -/
theorem avg_le_of_abc_recurrence {L A B C η : ℝ} {T : ℕ} {δ gradSq : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T)
    (hδT : 0 ≤ δ T) (hgrad_nn : ∀ t < T, 0 ≤ gradSq t)
    (hstep : ∀ t < T, δ (t + 1) ≤
      (1 + L * A * η ^ 2) * δ t - η * (1 - L * B * η / 2) * gradSq t + L * C * η ^ 2 / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, gradSq t ≤
      (1 + L * A * η ^ 2) ^ T * (L * C * η + 2 / (η * (T : ℝ)) * δ 0) := by
  let q : ℝ := 1 + L * A * η ^ 2
  have hq1 : 1 ≤ q := by
    dsimp [q]
    linarith [mul_nonneg (mul_nonneg hL hA) (sq_nonneg η)]
  let Φ : ℕ → ℝ := fun t ↦ q ^ (T - t) * δ t
  have hterm : ∀ t ∈ Finset.range T,
      η / 2 * gradSq t ≤ (Φ t - Φ (t + 1)) + q ^ T * (L * C * η ^ 2 / 2) := by
    intro t ht
    have ht' : t < T := Finset.mem_range.mp ht
    have hbase : η / 2 * gradSq t ≤ q * δ t - δ (t + 1) + L * C * η ^ 2 / 2 := by
      dsimp [q]; linarith [hstep t ht', half_eta_mul_le hη hLBη (hgrad_nn t ht')]
    have hqpow_ge : 1 ≤ q ^ (T - (t + 1)) := one_le_pow₀ hq1
    have hmul := mul_le_mul_of_nonneg_left hbase (show 0 ≤ q ^ (T - (t + 1)) by linarith)
    have h_grad_le : η / 2 * gradSq t ≤ q ^ (T - (t + 1)) * (η / 2 * gradSq t) :=
      le_mul_of_one_le_left (mul_nonneg (by positivity) (hgrad_nn t ht')) hqpow_ge
    have h_phi : q ^ (T - (t + 1)) * (q * δ t - δ (t + 1)) = Φ t - Φ (t + 1) := by
      dsimp [Φ]; rw [mul_sub, ← mul_assoc, ← pow_succ, show T - (t + 1) + 1 = T - t by omega]
    have h_noise : q ^ (T - (t + 1)) * (L * C * η ^ 2 / 2) ≤ q ^ T * (L * C * η ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 (by omega)) (by positivity)
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub', Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hΦ0 : Φ 0 = q ^ T * δ 0 := by simp [Φ]
  have hΦT : 0 ≤ Φ T := by simpa [Φ] using hδT
  have hsum' : η / 2 * ∑ t ∈ Finset.range T, gradSq t ≤
      q ^ T * (δ 0 + (T : ℝ) * (L * C * η ^ 2 / 2)) := by linarith
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hscale := mul_le_mul_of_nonneg_left hsum' (show 0 ≤ 2 / (η * (T : ℝ)) by positivity)
  have h_lhs : 2 / (η * (T : ℝ)) * (η / 2 * ∑ t ∈ Finset.range T, gradSq t) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, gradSq t := by field_simp [hη.ne', hTpos.ne']
  have h_rhs : 2 / (η * (T : ℝ)) * (q ^ T * (δ 0 + (T : ℝ) * (L * C * η ^ 2 / 2))) =
      q ^ T * (L * C * η + 2 / (η * (T : ℝ)) * δ 0) := by field_simp [hη.ne', hTpos.ne']; ring
  dsimp [q] at h_rhs hscale
  linarith

/-- Best-iterate bound for the general ABC descent recurrence. -/
theorem min_le_of_abc_recurrence {L A B C η : ℝ} {T : ℕ} {δ gradSq : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T)
    (hδT : 0 ≤ δ T) (hgrad_nn : ∀ t < T, 0 ≤ gradSq t)
    (hstep : ∀ t < T, δ (t + 1) ≤
      (1 + L * A * η ^ 2) * δ t - η * (1 - L * B * η / 2) * gradSq t + L * C * η ^ 2 / 2) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT)) gradSq ≤
      (1 + L * A * η ^ 2) ^ T * (L * C * η + 2 / (η * (T : ℝ)) * δ 0) :=
  (inf_range_le_avg hT gradSq).trans
    (avg_le_of_abc_recurrence hL hA hC hη hLBη hT hδT hgrad_nn hstep)

/-- Exponential constant-factor average-iterate bound for the ABC recurrence when
`L * A * η ^ 2 * (T : ℝ) ≤ 1`. -/
theorem avg_le_exp_of_abc_recurrence {L A B C η : ℝ} {T : ℕ} {δ gradSq : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1)
    (hLAT : L * A * η ^ 2 * (T : ℝ) ≤ 1) (hT : 0 < T) (hδ0 : 0 ≤ δ 0) (hδT : 0 ≤ δ T)
    (hgrad_nn : ∀ t < T, 0 ≤ gradSq t)
    (hstep : ∀ t < T, δ (t + 1) ≤
      (1 + L * A * η ^ 2) * δ t - η * (1 - L * B * η / 2) * gradSq t + L * C * η ^ 2 / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, gradSq t ≤
      Real.exp 1 * L * C * η + 2 * Real.exp 1 / (η * (T : ℝ)) * δ 0 := by
  have habc := avg_le_of_abc_recurrence hL hA hC hη hLBη hT hδT hgrad_nn hstep
  have hpow_exp : (1 + L * A * η ^ 2) ^ T ≤ Real.exp 1 := by
    have h1 : 1 + L * A * η ^ 2 ≤ Real.exp (L * A * η ^ 2) := by
      linarith [Real.add_one_le_exp (L * A * η ^ 2)]
    calc
      (1 + L * A * η ^ 2) ^ T ≤ (Real.exp (L * A * η ^ 2)) ^ T :=
        pow_le_pow_left₀ (by positivity) h1 T
      _ = Real.exp ((T : ℝ) * (L * A * η ^ 2)) := (Real.exp_natCast_mul T (L * A * η ^ 2)).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hpow_exp
    (show 0 ≤ L * C * η + 2 / (η * (T : ℝ)) * δ 0 by positivity)
  linarith [show Real.exp 1 * (L * C * η + 2 / (η * (T : ℝ)) * δ 0) =
    Real.exp 1 * L * C * η + 2 * Real.exp 1 / (η * (T : ℝ)) * δ 0 by ring]

/-- Exponential constant-factor best-iterate bound for the ABC recurrence when
`L * A * η ^ 2 * (T : ℝ) ≤ 1`. -/
theorem min_le_exp_of_abc_recurrence {L A B C η : ℝ} {T : ℕ} {δ gradSq : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1)
    (hLAT : L * A * η ^ 2 * (T : ℝ) ≤ 1) (hT : 0 < T) (hδ0 : 0 ≤ δ 0) (hδT : 0 ≤ δ T)
    (hgrad_nn : ∀ t < T, 0 ≤ gradSq t)
    (hstep : ∀ t < T, δ (t + 1) ≤
      (1 + L * A * η ^ 2) * δ t - η * (1 - L * B * η / 2) * gradSq t + L * C * η ^ 2 / 2) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT)) gradSq ≤
      Real.exp 1 * L * C * η + 2 * Real.exp 1 / (η * (T : ℝ)) * δ 0 :=
  (inf_range_le_avg hT gradSq).trans
    (avg_le_exp_of_abc_recurrence hL hA hC hη hLBη hLAT hT hδ0 hδT hgrad_nn hstep)

end Recurrence

/-! ### Nonconvex SGD convergence under BC and ABC expected smoothness -/

section NonconvexSGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_inner_grad_of_unbiased {f : E → ℝ} {xt gt : Ω → E}
    (hgrad_int : Integrable (fun ω ↦ ‖∇ f (xt ω)‖ ^ 2) P) (hg_mem : MemLp gt 2 P)
    (hunb : ∫ ω, ⟪∇ f (xt ω), gt ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (xt ω)‖ ^ 2 ∂P) :
    Integrable (fun ω ↦ ⟪∇ f (xt ω), gt ω⟫_ℝ) P := by
  by_cases hmeas : AEStronglyMeasurable (fun ω ↦ ⟪∇ f (xt ω), gt ω⟫_ℝ) P
  · refine (hgrad_int.add (hg_mem.integrable_norm_pow two_ne_zero)).mono' hmeas
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (∇ f (xt ω)) (gt ω)
    have hamgm := two_mul_le_add_sq ‖∇ f (xt ω)‖ ‖gt ω‖
    have hprod_nn : 0 ≤ ‖∇ f (xt ω)‖ * ‖gt ω‖ := by positivity
    linarith
  · exfalso
    have hint_zero : ∫ ω, ⟪∇ f (xt ω), gt ω⟫_ℝ ∂P = 0 :=
      integral_undef fun hint ↦ hmeas hint.aestronglyMeasurable
    have hae_zero : (fun ω ↦ ‖∇ f (xt ω)‖ ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hgrad_int).mp (by linarith)
    have hae_inner : (fun _ : Ω ↦ (0 : ℝ)) =ᵐ[P] (fun ω ↦ ⟪∇ f (xt ω), gt ω⟫_ℝ) := by
      filter_upwards [hae_zero] with ω hω
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hω), inner_zero_left]
    exact hmeas (aestronglyMeasurable_const.congr hae_inner)

variable [IsProbabilityMeasure P]

/-- One-step unconditional expected suboptimality descent for random SGD iterates
`x1 ω = x0 ω - η • g0 ω` on a probability space `(Ω, P)`. -/
theorem sgd_one_step_expected_descent {L fStar A B C η : ℝ} {f : E → ℝ} {x0 x1 g0 : Ω → E}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hstep : ∀ ω, x1 ω = x0 ω - η • g0 ω)
    (hf0 : Integrable (fun ω ↦ f (x0 ω)) P) (hf1 : Integrable (fun ω ↦ f (x1 ω)) P)
    (hgrad0 : Integrable (fun ω ↦ ‖∇ f (x0 ω)‖ ^ 2) P) (hg0 : MemLp g0 2 P)
    (hunb0 : ∫ ω, ⟪∇ f (x0 ω), g0 ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x0 ω)‖ ^ 2 ∂P)
    (habc0 : ∫ ω, ‖g0 ω‖ ^ 2 ∂P ≤
      2 * A * ∫ ω, (f (x0 ω) - fStar) ∂P + B * ∫ ω, ‖∇ f (x0 ω)‖ ^ 2 ∂P + C) :
    ∫ ω, (f (x1 ω) - fStar) ∂P ≤
      (1 + L * A * η ^ 2) * ∫ ω, (f (x0 ω) - fStar) ∂P -
        η * (1 - L * B * η / 2) * ∫ ω, ‖∇ f (x0 ω)‖ ^ 2 ∂P + L * C * η ^ 2 / 2 := by
  have hint_in : Integrable (fun ω ↦ η * ⟪∇ f (x0 ω), g0 ω⟫_ℝ) P :=
    (integrable_inner_grad_of_unbiased hgrad0 hg0 hunb0).const_mul η
  have hint_f0 : Integrable (fun ω ↦ f (x0 ω) - fStar) P := hf0.sub (integrable_const fStar)
  have hint_sub : Integrable (fun ω ↦ (f (x0 ω) - fStar) - η * ⟪∇ f (x0 ω), g0 ω⟫_ℝ) P :=
    hint_f0.sub hint_in
  have hint_q : Integrable (fun ω ↦ L / 2 * η ^ 2 * ‖g0 ω‖ ^ 2) P :=
    (hg0.integrable_norm_pow two_ne_zero).const_mul (L / 2 * η ^ 2)
  have hmono : ∫ ω, (f (x1 ω) - fStar) ∂P ≤
      ∫ ω, ((f (x0 ω) - fStar) - η * ⟪∇ f (x0 ω), g0 ω⟫_ℝ + L / 2 * η ^ 2 * ‖g0 ω‖ ^ 2) ∂P :=
    integral_mono (hf1.sub (integrable_const fStar)) (hint_sub.add hint_q) fun ω ↦ by
      rw [hstep ω]; linarith [apply_sub_smul_le_of_hasLipschitzGrad hf (x0 ω) (g0 ω) η]
  rw [integral_add hint_sub hint_q, integral_sub hint_f0 hint_in, integral_const_mul,
    integral_const_mul, hunb0] at hmono
  have hLη : 0 ≤ L / 2 * η ^ 2 := by have := hf.nonneg; positivity
  linarith [mul_le_mul_of_nonneg_left habc0 hLη]

/-- Average-iterate stationarity bound for nonconvex SGD under the BC (`A = 0`) condition. -/
theorem sgd_avg_norm_grad_sq_le_of_bc {L fStar B C η : ℝ} {T : ℕ} {f : E → ℝ} {x g : ℕ → Ω → E}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y : E, fStar ≤ f y)
    (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T)
    (hstep : ∀ t ω, x (t + 1) ω = x t ω - η • g t ω)
    (hfx_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) P)
    (hgrad_int : ∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P)
    (hg_mem : ∀ t, MemLp (g t) 2 P)
    (hunb : ∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P)
    (hbc : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤ B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P ≤
      L * C * η + 2 / (η * (T : ℝ)) * ∫ ω, (f (x 0 ω) - fStar) ∂P := by
  refine avg_le_of_bc_recurrence (δ := fun t ↦ ∫ ω, (f (x t ω) - fStar) ∂P)
    (gradSq := fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) hη hLBη hT
    (integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow (x T ω)))
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun t _ ↦ ?_
  have h1 := sgd_one_step_expected_descent (fStar := fStar) (A := 0) (B := B) (C := C)
    hf (hstep t) (hfx_int t) (hfx_int (t + 1)) (hgrad_int t) (hg_mem t) (hunb t)
    (by linarith [hbc t])
  linarith

/-- Best-iterate stationarity bound for nonconvex SGD under the BC (`A = 0`) second-moment
condition: for `0 < η`, `L * B * η ≤ 1`, and `0 < T`,
`min_{t < T} ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P ≤
L * C * η + 2 / (η * (T : ℝ)) * ∫ ω, (f (x 0 ω) - fStar) ∂P`. -/
theorem sgd_min_norm_grad_sq_le_of_bc {L fStar B C η : ℝ} {T : ℕ} {f : E → ℝ} {x g : ℕ → Ω → E}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y : E, fStar ≤ f y)
    (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T)
    (hstep : ∀ t ω, x (t + 1) ω = x t ω - η • g t ω)
    (hfx_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) P)
    (hgrad_int : ∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P)
    (hg_mem : ∀ t, MemLp (g t) 2 P)
    (hunb : ∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P)
    (hbc : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤ B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      L * C * η + 2 / (η * (T : ℝ)) * ∫ ω, (f (x 0 ω) - fStar) ∂P :=
  (inf_range_le_avg hT _).trans
    (sgd_avg_norm_grad_sq_le_of_bc hf hlow hη hLBη hT hstep hfx_int hgrad_int hg_mem hunb hbc)

/-- Average-iterate stationarity bound for nonconvex SGD under the general ABC expected
smoothness condition. -/
theorem sgd_avg_norm_grad_sq_le_of_abc {L fStar A B C η : ℝ} {T : ℕ} {f : E → ℝ}
    {x g : ℕ → Ω → E} (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y : E, fStar ≤ f y)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T)
    (hstep : ∀ t ω, x (t + 1) ω = x t ω - η • g t ω)
    (hfx_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) P)
    (hgrad_int : ∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P)
    (hg_mem : ∀ t, MemLp (g t) 2 P)
    (hunb : ∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P)
    (habc : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤
      2 * A * ∫ ω, (f (x t ω) - fStar) ∂P + B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P ≤
      (1 + L * A * η ^ 2) ^ T *
        (L * C * η + 2 / (η * (T : ℝ)) * ∫ ω, (f (x 0 ω) - fStar) ∂P) :=
  avg_le_of_abc_recurrence (δ := fun t ↦ ∫ ω, (f (x t ω) - fStar) ∂P)
    (gradSq := fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) hf.nonneg hA hC hη hLBη hT
    (integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow (x T ω)))
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    fun t _ ↦ sgd_one_step_expected_descent hf (hstep t) (hfx_int t) (hfx_int (t + 1))
      (hgrad_int t) (hg_mem t) (hunb t) (habc t)

/-- Best-iterate stationarity bound for nonconvex SGD under the general ABC expected smoothness
condition. -/
theorem sgd_min_norm_grad_sq_le_of_abc {L fStar A B C η : ℝ} {T : ℕ} {f : E → ℝ}
    {x g : ℕ → Ω → E} (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y : E, fStar ≤ f y)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T)
    (hstep : ∀ t ω, x (t + 1) ω = x t ω - η • g t ω)
    (hfx_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) P)
    (hgrad_int : ∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P)
    (hg_mem : ∀ t, MemLp (g t) 2 P)
    (hunb : ∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P)
    (habc : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤
      2 * A * ∫ ω, (f (x t ω) - fStar) ∂P + B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      (1 + L * A * η ^ 2) ^ T *
        (L * C * η + 2 / (η * (T : ℝ)) * ∫ ω, (f (x 0 ω) - fStar) ∂P) :=
  (inf_range_le_avg hT _).trans
    (sgd_avg_norm_grad_sq_le_of_abc hf hlow hA hC hη hLBη hT hstep hfx_int hgrad_int hg_mem
      hunb habc)

/-- Constant-factor exponential average-iterate bound for nonconvex SGD under ABC expected
smoothness when `L * A * η ^ 2 * (T : ℝ) ≤ 1`. -/
theorem sgd_avg_norm_grad_sq_le_exp_of_abc {L fStar A B C η : ℝ} {T : ℕ} {f : E → ℝ}
    {x g : ℕ → Ω → E} (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y : E, fStar ≤ f y)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1)
    (hLAT : L * A * η ^ 2 * (T : ℝ) ≤ 1) (hT : 0 < T)
    (hstep : ∀ t ω, x (t + 1) ω = x t ω - η • g t ω)
    (hfx_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) P)
    (hgrad_int : ∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P)
    (hg_mem : ∀ t, MemLp (g t) 2 P)
    (hunb : ∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P)
    (habc : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤
      2 * A * ∫ ω, (f (x t ω) - fStar) ∂P + B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P ≤
      Real.exp 1 * L * C * η +
        2 * Real.exp 1 / (η * (T : ℝ)) * ∫ ω, (f (x 0 ω) - fStar) ∂P :=
  avg_le_exp_of_abc_recurrence (δ := fun t ↦ ∫ ω, (f (x t ω) - fStar) ∂P)
    (gradSq := fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) hf.nonneg hA hC hη hLBη hLAT hT
    (integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow (x 0 ω)))
    (integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow (x T ω)))
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    fun t _ ↦ sgd_one_step_expected_descent hf (hstep t) (hfx_int t) (hfx_int (t + 1))
      (hgrad_int t) (hg_mem t) (hunb t) (habc t)

/-- Constant-factor exponential best-iterate bound for nonconvex SGD under ABC expected
smoothness when `L * A * η ^ 2 * (T : ℝ) ≤ 1`. -/
theorem sgd_min_norm_grad_sq_le_exp_of_abc {L fStar A B C η : ℝ} {T : ℕ} {f : E → ℝ}
    {x g : ℕ → Ω → E} (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y : E, fStar ≤ f y)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1)
    (hLAT : L * A * η ^ 2 * (T : ℝ) ≤ 1) (hT : 0 < T)
    (hstep : ∀ t ω, x (t + 1) ω = x t ω - η • g t ω)
    (hfx_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) P)
    (hgrad_int : ∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P)
    (hg_mem : ∀ t, MemLp (g t) 2 P)
    (hunb : ∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P)
    (habc : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤
      2 * A * ∫ ω, (f (x t ω) - fStar) ∂P + B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      Real.exp 1 * L * C * η +
        2 * Real.exp 1 / (η * (T : ℝ)) * ∫ ω, (f (x 0 ω) - fStar) ∂P :=
  (inf_range_le_avg hT _).trans
    (sgd_avg_norm_grad_sq_le_exp_of_abc hf hlow hA hC hη hLBη hLAT hT hstep hfx_int hgrad_int
      hg_mem hunb habc)

end NonconvexSGD

/-! ### Concrete stochastic witness and stepsize-threshold sharpness -/

section Witnesses

private lemma hasLipschitzGrad_half_sq_id :
    TauCeti.HasLipschitzGrad 1 (fun z : ℝ ↦ z ^ 2 / 2) id := by
  have h0 : (fun z : ℝ ↦ z ^ 2 / 2) = fun z : ℝ ↦ ‖z‖ ^ 2 / 2 := by
    ext z; simp [Real.norm_eq_abs, sq_abs]
  rw [h0]; exact TauCeti.hasLipschitzGrad_half_norm_sq

private lemma gradient_half_sq_real (y : ℝ) : (∇ fun z : ℝ ↦ z ^ 2 / 2) y = y :=
  hasLipschitzGrad_gradient_eq hasLipschitzGrad_half_sq_id y

private lemma hasLipschitzGrad_half_sq_real :
    TauCeti.HasLipschitzGrad 1 (fun y : ℝ ↦ y ^ 2 / 2) (∇ fun y : ℝ ↦ y ^ 2 / 2) := by
  rw [hasLipschitzGrad_gradient_funext hasLipschitzGrad_half_sq_id]
  exact hasLipschitzGrad_half_sq_id

private lemma hasLipschitzGrad_shifted_half_sq_real (s : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun y : ℝ ↦ (y - s) ^ 2 / 2 - 1 / 2) (fun y : ℝ ↦ y - s) := by
  refine ⟨zero_le_one, fun y ↦ ?_, fun x y ↦ ?_⟩
  · have hcomp : HasFDerivAt (fun z : ℝ ↦ (z - s) ^ 2 / 2 - 1 / 2)
        ((innerSL ℝ (id (y - s))).comp (ContinuousLinearMap.id ℝ ℝ)) y :=
      ((hasLipschitzGrad_half_sq_id.hasFDerivAt (y - s)).comp y
        ((hasFDerivAt_id y).sub_const s)).sub_const (1 / 2)
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  · rw [one_mul, show x - s - (y - s) = x - y by ring]

/-- Non-vacuity witness on `ℝ` (`f y = y ^ 2 / 2`, `L = 1`, `fStar = 0`) over a two-point uniform
Rademacher probability space `(Fin 2, ν)`: smooth sample functions `F : Fin 2 → ℝ → ℝ` with
non-constant stochastic gradients `G` and a genuinely random SGD trajectory `x g : ℕ → Fin 2 → ℝ`
jointly satisfy sample expected smoothness, `Optimization.HasExpectedSmoothness`, and the ABC SGD
hypotheses with `(L, A, B, C) = (1, 1, 1, 1)` and stepsize `η = 1 / 4`. -/
theorem exists_rademacher_expected_smoothness_witness :
    ∃ (ν : Measure (Fin 2)) (_ : IsProbabilityMeasure ν)
      (F G : Fin 2 → ℝ → ℝ) (fStarXi : Fin 2 → ℝ) (x g : ℕ → Fin 2 → ℝ),
      let f : ℝ → ℝ := fun y ↦ y ^ 2 / 2
      TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ (∀ y : ℝ, 0 ≤ f y) ∧
      (∀ ξ, TauCeti.HasLipschitzGrad 1 (F ξ) (G ξ)) ∧ (∀ ξ y, fStarXi ξ ≤ F ξ y) ∧
      (∀ y, f y = ∫ ξ, F ξ y ∂ν) ∧ (∀ y, G 0 y ≠ G 1 y) ∧
      (∀ y, HasExpectedSmoothness ν f 0 1 0 1 y (fun ξ ↦ G ξ y)) ∧
      (∀ t ω, x (t + 1) ω = x t ω - (1 / 4 : ℝ) • g t ω) ∧ x 1 0 ≠ x 1 1 ∧
      (∀ t, Integrable (fun ω ↦ f (x t ω)) ν) ∧
      (∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) ν) ∧ (∀ t, MemLp (g t) 2 ν) ∧
      (∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂ν = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂ν) ∧
      (∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂ν ≤
        2 * 1 * ∫ ω, (f (x t ω) - 0) ∂ν + 1 * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂ν + 1) := by
  let ν : Measure (Fin 2) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  let s : Fin 2 → ℝ := fun ξ ↦ if ξ = 0 then 1 else -1
  let F : Fin 2 → ℝ → ℝ := fun ξ y ↦ (y - s ξ) ^ 2 / 2 - 1 / 2
  let G : Fin 2 → ℝ → ℝ := fun ξ y ↦ y - s ξ
  let fStarXi : Fin 2 → ℝ := fun _ ↦ -1 / 2
  let x : ℕ → Fin 2 → ℝ := fun t ω ↦
    match t with
    | 0 => 1
    | n + 1 => (3 / 4 : ℝ) ^ n * (1 - (1 / 4 : ℝ) * (1 - s ω))
  let g : ℕ → Fin 2 → ℝ := fun t ω ↦
    match t with
    | 0 => G ω 1
    | n + 1 => x (n + 1) ω
  have hint_eval : ∀ h : Fin 2 → ℝ, ∫ ξ, h ξ ∂ν = 1 / 2 * h 0 + 1 / 2 * h 1 := by
    intro h
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [Measure.real, ν]
  have hmem2 : ∀ h : Fin 2 → ℝ, MemLp h 2 ν := fun h ↦
    (memLp_top_of_bound (measurable_of_countable h).aestronglyMeasurable (|h 0| + |h 1|)
      (Eventually.of_forall fun ω ↦ by
        fin_cases ω <;> simp [Real.norm_eq_abs])).mono_exponent le_top
  refine ⟨ν, hprob, F, G, fStarXi, x, g, hasLipschitzGrad_half_sq_real, fun y ↦ by positivity,
    fun ξ ↦ hasLipschitzGrad_shifted_half_sq_real (s ξ),
    fun ξ y ↦ by dsimp [F, fStarXi]; linarith [sq_nonneg (y - s ξ)], ?_, ?_, ?_, ?_, ?_,
    fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun t ↦ hmem2 (g t), ?_, ?_⟩
  · intro y; rw [hint_eval]; dsimp [F, s]; ring
  · intro y hEq; dsimp [G, s] at hEq; linarith
  · intro y
    have hf_eq : y ^ 2 / 2 = ∫ ξ, F ξ y ∂ν := by rw [hint_eval]; dsimp [F, s]; ring
    have hG_unb : ∫ ξ, G ξ y ∂ν = (∇ fun z : ℝ ↦ z ^ 2 / 2) y := by
      rw [hint_eval, gradient_half_sq_real]; dsimp [G, s]; ring
    have hfStar_int : ∫ ξ, fStarXi ξ ∂ν = -1 / 2 := by rw [hint_eval]; dsimp [fStarXi]; ring
    have hes := hasExpectedSmoothness_of_sample_lipschitzGrad (f := fun z : ℝ ↦ z ^ 2 / 2)
      (fStarXi := fStarXi) 0 (fun ξ ↦ hasLipschitzGrad_shifted_half_sq_real (s ξ))
      (fun ξ z ↦ by dsimp [fStarXi]; linarith [sq_nonneg (z - s ξ)])
      Integrable.of_finite Integrable.of_finite hf_eq (hmem2 fun ξ ↦ G ξ y) hG_unb
    rwa [hfStar_int, show 2 * (1 : ℝ) * (0 - -1 / 2) = 1 by ring] at hes
  · intro t ω
    cases t with
    | zero => dsimp [x, g, G]; ring
    | succ n => dsimp [x, g]; rw [pow_succ]; ring
  · dsimp [x, s]; norm_num
  · intro t
    cases t with
    | zero =>
      rw [hint_eval, hint_eval]
      simp only [x, g, G, s, gradient_half_sq_real, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]
      norm_num
    | succ n =>
      congr 1; ext ω
      rw [gradient_half_sq_real]
      simp [g, Real.norm_eq_abs, sq]
  · intro t
    cases t with
    | zero =>
      rw [hint_eval, hint_eval, hint_eval]
      simp only [x, g, G, s, gradient_half_sq_real, Real.norm_eq_abs, sq_abs]
      norm_num
    | succ n =>
      rw [hint_eval, hint_eval, hint_eval]
      simp only [g, gradient_half_sq_real, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x (n + 1) 0), sq_nonneg (x (n + 1) 1)]

/-- Deterministic gradient descent on `f y = y ^ 2 / 2` (`L = 1`) at stepsize
`η = 2 > 1 = 1 / (L * B)` (`B = 1`) oscillates as `x t = (-1) ^ t * x₀` with constant squared
gradient norm `‖∇ f (x t)‖ ^ 2 = x₀ ^ 2`. -/
theorem sgd_oscillation_of_stepsize_two (x₀ : ℝ) {x : ℕ → ℝ} (hx0 : x 0 = x₀)
    (hstep : ∀ t, x (t + 1) = x t - (2 : ℝ) • (∇ fun y : ℝ ↦ y ^ 2 / 2) (x t)) (t : ℕ) :
    x t = (-1 : ℝ) ^ t * x₀ ∧ ‖(∇ fun y : ℝ ↦ y ^ 2 / 2) (x t)‖ ^ 2 = x₀ ^ 2 := by
  have hxt : x t = (-1 : ℝ) ^ t * x₀ := by
    induction t with
    | zero => simpa using hx0
    | succ k ih => rw [hstep k, gradient_half_sq_real, ih, smul_eq_mul, pow_succ]; ring
  refine ⟨hxt, ?_⟩
  rw [gradient_half_sq_real, hxt, Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul, mul_comm t 2,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- Sharpness of `L * B * η ≤ 1` in `Optimization.sgd_min_norm_grad_sq_le_of_bc`: for
`f y = y ^ 2 / 2` (`L = 1`, `fStar = 0`, `B = 1`, `C = 0`) and `x₀ = 1` at `η = 2`, every
hypothesis of `sgd_min_norm_grad_sq_le_of_bc` holds except `L * B * η ≤ 1`, while for every
`T > 0` the best-iterate squared gradient norm equals `1` and strictly exceeds the BC bound. -/
theorem exists_sgd_bc_stepsize_counterexample :
    ∃ (P : Measure Unit) (_ : IsProbabilityMeasure P) (x g : ℕ → Unit → ℝ),
      let f : ℝ → ℝ := fun y ↦ y ^ 2 / 2
      TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ (∀ y : ℝ, 0 ≤ f y) ∧
      (∀ t ω, x (t + 1) ω = x t ω - (2 : ℝ) • g t ω) ∧
      (∀ t, Integrable (fun ω ↦ f (x t ω)) P) ∧
      (∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P) ∧ (∀ t, MemLp (g t) 2 P) ∧
      (∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ∧
      (∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤ 1 * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + 0) ∧
      ∀ (T : ℕ) (hT : 0 < T),
        1 * 0 * (2 : ℝ) + 2 / ((2 : ℝ) * (T : ℝ)) * ∫ ω, (f (x 0 ω) - 0) ∂P <
          (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
            (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) := by
  let P : Measure Unit := Measure.dirac ()
  let x : ℕ → Unit → ℝ := fun t _ ↦ (-1 : ℝ) ^ t
  let g : ℕ → Unit → ℝ := fun t ω ↦ (∇ fun y : ℝ ↦ y ^ 2 / 2) (x t ω)
  refine ⟨P, inferInstance, x, g, hasLipschitzGrad_half_sq_real, fun y ↦ by positivity, ?_,
    fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun t ↦ memLp_const (g t ()),
    ?_, ?_, ?_⟩
  · intro t ω; dsimp [x, g]; rw [gradient_half_sq_real, pow_succ]; ring
  · intro t; simp [P, g, Real.norm_eq_abs, sq]
  · intro t; simp [P, g]
  · intro T hT
    have hgrad1 : ∀ t, ∫ ω, ‖(∇ fun y : ℝ ↦ y ^ 2 / 2) (x t ω)‖ ^ 2 ∂P = 1 := by
      intro t
      rw [integral_dirac]
      dsimp [x]
      rw [gradient_half_sq_real, sq_abs, ← pow_mul, mul_comm t 2, pow_mul, neg_one_sq, one_pow]
    have hinf :
        (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
          (fun t ↦ ∫ ω, ‖(∇ fun y : ℝ ↦ y ^ 2 / 2) (x t ω)‖ ^ 2 ∂P) = 1 := by
      simp_rw [hgrad1]; exact Finset.inf'_const _ _
    rw [hinf, integral_dirac]; dsimp [x]
    have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hfrac : 2 / ((2 : ℝ) * (T : ℝ)) * ((1 : ℝ) ^ 2 / 2 - 0) = 1 / (2 * (T : ℝ)) := by
      field_simp [hTpos.ne']; ring
    have hlt : 1 / (2 * (T : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith

end Witnesses

end Optimization
