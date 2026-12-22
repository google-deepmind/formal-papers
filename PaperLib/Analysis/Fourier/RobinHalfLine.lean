/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Generalized Robin Eigenfunctions, Half-Line Transform, and Bound State

We develop the generalized Robin Fourier transform on the negative half-line $(-\infty, 0]$
associated with the Robin Laplacian $-d^2/dx^2$ subject to the boundary condition
$u'(0) + \alpha u(0) = 0$ and decay at $-\infty$.

For $\alpha > 0$, the spectrum of $-d^2/dx^2$ with the Robin boundary condition is purely
continuous and spanned by the generalized eigenfunctions
$K_\alpha(k, x) = k \cos(kx) - \alpha \sin(kx)$ ($k > 0$). For $\alpha < 0$, an additional
square-integrable bound state $\phi_\alpha(x) = e^{-\alpha x}$ appears with eigenvalue
$-\alpha^2$, orthogonal to every continuous-spectrum mode.

## Main declarations

* `Fourier.robinKernel`: the generalized Robin eigenfunction $K_\alpha(k, x) = k\cos(kx) -
  \alpha\sin(kx)$, with `@[simp]` evaluation and symmetry lemmas, exact spatial derivatives,
  the Robin boundary condition at $x = 0$, and the relation
  `Fourier.deriv_robinKernel_add_mul`.
* `Fourier.robinTransform`: the generalized Robin Fourier transform on $(-\infty, 0]$, with
  linearity, oddness in $k$, $L^1$ growth bound, continuity in $k$, second-order integration by
  parts (`Fourier.robinTransform_second_deriv`), and first-order reduction to the sine transform
  (`Fourier.robinTransform_eq_neg_integral_sin`).
* `Fourier.robinBoundState`, `Fourier.robinBoundCoeff`: the bound state $e^{-\alpha x}$ for
  $\alpha < 0$, its exact $L^2(-\infty, 0]$ norm `Fourier.integral_robinBoundState_sq`,
  projection idempotence `Fourier.robinBoundCoeff_smul_robinBoundState`, and orthogonality to
  the continuous spectrum `Fourier.robinTransform_robinBoundState`.

## References

* Georgia R. Weatherley, Adrianne L. Jenner, Michael C. Dallaston, *Invading and receding
  travelling waves of the Fisher-KPP equation with a mass-conserving, moving boundary*,
  arXiv:2607.02779 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter Topology
open scoped Real

namespace Fourier

/-! ### 1. Robin eigenfunctions -/

section RobinKernel

/-- Generalized Robin eigenfunction $K_\alpha(k, x) = k \cos(k x) - \alpha \sin(k x)$ for the
half-line Robin Laplacian on $(-\infty, 0]$. -/
noncomputable def robinKernel (α k x : ℝ) : ℝ :=
  k * Real.cos (k * x) - α * Real.sin (k * x)

/-- Unfolded definition of `robinKernel`. -/
theorem robinKernel_def (α k x : ℝ) :
    robinKernel α k x = k * Real.cos (k * x) - α * Real.sin (k * x) := by rfl

/-- Evaluation of `robinKernel` at the boundary $x = 0$: $K_\alpha(k, 0) = k$. -/
@[simp]
theorem robinKernel_zero_x (α k : ℝ) : robinKernel α k 0 = k := by
  simp [robinKernel]

/-- Vanishing of `robinKernel` at frequency $k = 0$: $K_\alpha(0, x) = 0$. -/
@[simp]
theorem robinKernel_zero_k (α x : ℝ) : robinKernel α 0 x = 0 := by
  simp [robinKernel]

/-- Oddness of `robinKernel` in the frequency variable $k$: $K_\alpha(-k, x) = -K_\alpha(k, x)$. -/
@[simp]
theorem robinKernel_neg_k (α k x : ℝ) : robinKernel α (-k) x = -robinKernel α k x := by
  simp only [robinKernel, neg_mul, Real.cos_neg, Real.sin_neg]
  ring

/-- The first spatial derivative of `robinKernel α k` is
$x \mapsto -k^2 \sin(k x) - \alpha k \cos(k x)$. -/
theorem hasDerivAt_robinKernel (α k x : ℝ) :
    HasDerivAt (robinKernel α k) (-k ^ 2 * Real.sin (k * x) - α * k * Real.cos (k * x)) x := by
  have hk : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h1 : HasDerivAt (fun y ↦ k * Real.cos (k * y)) (k * (-Real.sin (k * x) * k)) x :=
    ((Real.hasDerivAt_cos (k * x)).comp x hk).const_mul k
  have h2 : HasDerivAt (fun y ↦ α * Real.sin (k * y)) (α * (Real.cos (k * x) * k)) x :=
    ((Real.hasDerivAt_sin (k * x)).comp x hk).const_mul α
  have hsub : HasDerivAt (robinKernel α k)
      (k * (-Real.sin (k * x) * k) - α * (Real.cos (k * x) * k)) x := h1.sub h2
  convert hsub using 1
  ring

/-- The spatial derivative of `robinKernel α k` evaluated via `deriv`. -/
theorem deriv_robinKernel (α k x : ℝ) :
    deriv (robinKernel α k) x = -k ^ 2 * Real.sin (k * x) - α * k * Real.cos (k * x) :=
  (hasDerivAt_robinKernel α k x).deriv

/-- The second spatial derivative of `robinKernel α k` satisfies the Helmholtz equation
$\partial_x^2 K_\alpha(k, x) = -k^2 K_\alpha(k, x)$. -/
theorem hasDerivAt_robinKernel_second (α k x : ℝ) :
    HasDerivAt (deriv (robinKernel α k)) (-k ^ 2 * robinKernel α k x) x := by
  have hfn : deriv (robinKernel α k) =
      fun y ↦ -k ^ 2 * Real.sin (k * y) - α * k * Real.cos (k * y) :=
    funext (deriv_robinKernel α k)
  rw [hfn]
  have hk : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h1 : HasDerivAt (fun y ↦ -k ^ 2 * Real.sin (k * y))
      (-k ^ 2 * (Real.cos (k * x) * k)) x :=
    ((Real.hasDerivAt_sin (k * x)).comp x hk).const_mul (-k ^ 2)
  have h2 : HasDerivAt (fun y ↦ α * k * Real.cos (k * y))
      (α * k * (-Real.sin (k * x) * k)) x :=
    ((Real.hasDerivAt_cos (k * x)).comp x hk).const_mul (α * k)
  convert h1.sub h2 using 1
  simp only [robinKernel]
  ring

/-- Every generalized eigenfunction `robinKernel α k` satisfies the homogeneous Robin boundary
condition $K'(0) + \alpha K(0) = 0$. -/
theorem robinKernel_boundary_cond (α k : ℝ) :
    deriv (robinKernel α k) 0 + α * robinKernel α k 0 = 0 := by
  rw [deriv_robinKernel, robinKernel_zero_x]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero]
  ring

/-- Exact algebraic identity:
$\partial_x K_\alpha(k, x) + \alpha K_\alpha(k, x) = -(\alpha^2 + k^2)\sin(k x)$. -/
theorem deriv_robinKernel_add_mul (α k x : ℝ) :
    deriv (robinKernel α k) x + α * robinKernel α k x = -(α ^ 2 + k ^ 2) * Real.sin (k * x) := by
  rw [deriv_robinKernel, robinKernel_def]
  ring

/-- Pointwise bound $|K_\alpha(k, x)| \le |k| + |\alpha|$. -/
theorem abs_robinKernel_le (α k x : ℝ) : |robinKernel α k x| ≤ |k| + |α| := by
  calc |robinKernel α k x|
      = |k * Real.cos (k * x) - α * Real.sin (k * x)| := rfl
    _ ≤ |k * Real.cos (k * x)| + |α * Real.sin (k * x)| := abs_sub _ _
    _ = |k| * |Real.cos (k * x)| + |α| * |Real.sin (k * x)| := by rw [abs_mul, abs_mul]
    _ ≤ |k| * 1 + |α| * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ = |k| + |α| := by ring

/-- Pointwise bound on the spatial derivative:
$|\partial_x K_\alpha(k, x)| \le |k|(|k| + |\alpha|)$. -/
theorem abs_deriv_robinKernel_le (α k x : ℝ) :
    |deriv (robinKernel α k) x| ≤ |k| * (|k| + |α|) := by
  rw [deriv_robinKernel]
  calc |-k ^ 2 * Real.sin (k * x) - α * k * Real.cos (k * x)|
      ≤ |-k ^ 2 * Real.sin (k * x)| + |α * k * Real.cos (k * x)| := abs_sub _ _
    _ = |k| ^ 2 * |Real.sin (k * x)| + |α| * |k| * |Real.cos (k * x)| := by
        rw [abs_mul, abs_neg, abs_pow, abs_mul, abs_mul]
    _ ≤ |k| ^ 2 * 1 + |α| * |k| * 1 := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact Real.abs_cos_le_one _
    _ = |k| * (|k| + |α|) := by ring

/-- Continuity of `robinKernel` in `(k, x)`. -/
theorem continuous_robinKernel (α : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ robinKernel α p.1 p.2) := by
  simp_rw [robinKernel_def]
  fun_prop

end RobinKernel

/-! ### 2. Generalized Robin Fourier transform -/

section RobinTransform

/-- The generalized Robin Fourier transform on the negative half-line $(-\infty, 0]$,
defined by $\mathcal{F}_\alpha f(k) = \int_{-\infty}^0 f(x) K_\alpha(k, x)\,dx$. -/
noncomputable def robinTransform (α : ℝ) (f : ℝ → ℝ) (k : ℝ) : ℝ :=
  ∫ x in Set.Iic (0 : ℝ), f x * robinKernel α k x

/-- Unfolded definition of `robinTransform`. -/
theorem robinTransform_def (α : ℝ) (f : ℝ → ℝ) (k : ℝ) :
    robinTransform α f k = ∫ x in Set.Iic (0 : ℝ), f x * robinKernel α k x := by rfl

/-- If `f` is integrable on `(-∞, 0]`, then `x ↦ f x * robinKernel α k x` is integrable there. -/
theorem integrableOn_mul_robinKernel {α k : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Iic 0)) :
    IntegrableOn (fun x ↦ f x * robinKernel α k x) (Iic 0) := by
  have hcont : Continuous (fun x ↦ robinKernel α k x) :=
    (continuous_robinKernel α).comp (continuous_const.prodMk continuous_id)
  refine Integrable.mono' (hf.norm.const_mul (|k| + |α|))
    (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, mul_comm (|k| + |α|)]
  exact mul_le_mul_of_nonneg_left (abs_robinKernel_le α k x) (abs_nonneg _)

/-- Vanishing of `robinTransform` on the zero function. -/
@[simp]
theorem robinTransform_zero (α k : ℝ) : robinTransform α (fun _ ↦ 0) k = 0 := by
  simp [robinTransform]

/-- Vanishing of `robinTransform` at frequency $k = 0$. -/
@[simp]
theorem robinTransform_zero_k (α : ℝ) (f : ℝ → ℝ) : robinTransform α f 0 = 0 := by
  simp [robinTransform]

/-- Oddness of `robinTransform α f` in the frequency variable `k`. -/
@[simp]
theorem robinTransform_neg (α : ℝ) (f : ℝ → ℝ) (k : ℝ) :
    robinTransform α f (-k) = -robinTransform α f k := by
  simp only [robinTransform, robinKernel_neg_k, mul_neg, integral_neg]

/-- Additivity of the generalized Robin Fourier transform on `L¹(-∞, 0]`. -/
theorem robinTransform_add {α : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Iic 0)) (hg : IntegrableOn g (Iic 0)) (k : ℝ) :
    robinTransform α (fun x ↦ f x + g x) k = robinTransform α f k + robinTransform α g k := by
  simp only [robinTransform, add_mul]
  exact integral_add (integrableOn_mul_robinKernel hf) (integrableOn_mul_robinKernel hg)

/-- Scalar homogeneity of the generalized Robin Fourier transform. -/
theorem robinTransform_smul (α c : ℝ) (f : ℝ → ℝ) (k : ℝ) :
    robinTransform α (fun x ↦ c * f x) k = c * robinTransform α f k := by
  simp only [robinTransform, mul_assoc, integral_const_mul]

/-- Linear growth bound $|\mathcal{F}_\alpha f(k)| \le (|k| + |\alpha|) \int_{-\infty}^0 |f(x)|\,dx$
for $f \in L^1(-\infty, 0]$. -/
theorem abs_robinTransform_le {α : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Iic 0)) (k : ℝ) :
    |robinTransform α f k| ≤ (|k| + |α|) * ∫ x in Iic (0 : ℝ), |f x| := by
  calc |robinTransform α f k|
      = ‖∫ x in Iic (0 : ℝ), f x * robinKernel α k x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in Iic (0 : ℝ), ‖f x * robinKernel α k x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Iic (0 : ℝ), (|k| + |α|) * |f x| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hf.norm.const_mul (|k| + |α|)) (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, mul_comm (|k| + |α|)]
        exact mul_le_mul_of_nonneg_left (abs_robinKernel_le α k x) (abs_nonneg _)
    _ = (|k| + |α|) * ∫ x in Iic (0 : ℝ), |f x| := integral_const_mul _ _

/-- Continuity of `k ↦ robinTransform α f k` for `f ∈ L¹(-∞, 0]`. -/
theorem continuous_robinTransform {α : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Iic 0)) :
    Continuous (robinTransform α f) := by
  rw [continuous_iff_continuousAt]
  intro k₀
  have hcontOn : ContinuousOn (robinTransform α f) (Metric.ball k₀ 1) := by
    refine continuousOn_of_dominated
      (bound := fun x ↦ (|k₀| + 1 + |α|) * |f x|) ?_ ?_ (hf.norm.const_mul _) ?_
    · intro k _
      exact (integrableOn_mul_robinKernel (α := α) (k := k) hf).aestronglyMeasurable
    · intro k hk
      filter_upwards with x
      have hk' : |k| ≤ |k₀| + 1 := by
        have hdist : |k - k₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hk
        have htri := abs_add_le (k - k₀) k₀
        rw [sub_add_cancel] at htri
        linarith
      rw [Real.norm_eq_abs, abs_mul, mul_comm (|k₀| + 1 + |α|)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_robinKernel_le α k x).trans (by linarith)
    · filter_upwards with x
      have hmul : Continuous (fun k ↦ f x * robinKernel α k x) :=
        continuous_const.mul
          ((continuous_robinKernel α).comp (continuous_id.prodMk continuous_const))
      exact hmul.continuousOn
  exact hcontOn.continuousAt (Metric.ball_mem_nhds k₀ zero_lt_one)

/-- **First-order integration by parts reduction to the sine transform**: for any $C^1$ function
$f$ on $(-\infty, 0]$ with $f, f' \in L^1(-\infty, 0]$ and $\lim_{x \to -\infty} f(x) = 0$,
$$
\mathcal{F}_\alpha f(k) = -\int_{-\infty}^0 (f'(x) + \alpha f(x)) \sin(k x)\,dx
$$
for all $\alpha, k \in \mathbb{R}$. -/
theorem robinTransform_eq_neg_integral_sin {α : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt f (f' x) x)
    (hf : IntegrableOn f (Iic 0)) (hf' : IntegrableOn f' (Iic 0))
    (hbot : Tendsto f atBot (𝓝 0)) (k : ℝ) :
    robinTransform α f k = -∫ x in Iic (0 : ℝ), (f' x + α * f x) * Real.sin (k * x) := by
  have hprod_deriv : ∀ x ∈ Iic (0 : ℝ),
      HasDerivAt (fun y ↦ f y * Real.sin (k * y))
        (f' x * Real.sin (k * x) + f x * (k * Real.cos (k * x))) x := by
    intro x hx
    have hk : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have hsin : HasDerivAt (fun y ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
      (Real.hasDerivAt_sin (k * x)).comp x hk
    convert (hderiv x hx).mul hsin using 1
    ring
  have h1_int : IntegrableOn (fun x ↦ f' x * Real.sin (k * x)) (Iic 0) := by
    have hcont : Continuous fun x ↦ Real.sin (k * x) := by fun_prop
    refine Integrable.mono' hf'.norm
      (hf'.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2_int : IntegrableOn (fun x ↦ f x * (k * Real.cos (k * x))) (Iic 0) := by
    have hcont : Continuous fun x ↦ k * Real.cos (k * x) := by fun_prop
    refine Integrable.mono' (hf.norm.const_mul |k|)
      (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |f x| * (|k| * |Real.cos (k * x)|)
        ≤ |f x| * (|k| * 1) := by gcongr; exact Real.abs_cos_le_one _
      _ = |k| * |f x| := by ring
  have h3_int : IntegrableOn (fun x ↦ f x * (α * Real.sin (k * x))) (Iic 0) := by
    have hcont : Continuous fun x ↦ α * Real.sin (k * x) := by fun_prop
    refine Integrable.mono' (hf.norm.const_mul |α|)
      (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |f x| * (|α| * |Real.sin (k * x)|)
        ≤ |f x| * (|α| * 1) := by gcongr; exact Real.abs_sin_le_one _
      _ = |α| * |f x| := by ring
  have hbot_sin : Tendsto (fun x ↦ f x * Real.sin (k * x)) atBot (𝓝 0) := by
    refine squeeze_zero_norm (fun x ↦ ?_) (by simpa using hbot.norm)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hftc : ∫ x in Iic (0 : ℝ),
      (f' x * Real.sin (k * x) + f x * (k * Real.cos (k * x))) = 0 := by
    have h := integral_Iic_of_hasDerivAt_of_tendsto' hprod_deriv (h1_int.add h2_int) hbot_sin
    simpa using h
  rw [integral_add h1_int h2_int] at hftc
  have hcos_eq : ∫ x in Iic (0 : ℝ), f x * (k * Real.cos (k * x)) =
      -∫ x in Iic (0 : ℝ), f' x * Real.sin (k * x) :=
    eq_neg_of_add_eq_zero_right hftc
  have hrob : robinTransform α f k =
      (∫ x in Iic (0 : ℝ), f x * (k * Real.cos (k * x))) -
      ∫ x in Iic (0 : ℝ), f x * (α * Real.sin (k * x)) := by
    simp only [robinTransform, robinKernel, mul_sub]
    exact integral_sub h2_int h3_int
  have hcomb : ∫ x in Iic (0 : ℝ), (f' x + α * f x) * Real.sin (k * x) =
      (∫ x in Iic (0 : ℝ), f' x * Real.sin (k * x)) +
      ∫ x in Iic (0 : ℝ), f x * (α * Real.sin (k * x)) := by
    have heq : (fun x ↦ (f' x + α * f x) * Real.sin (k * x)) =
        fun x ↦ f' x * Real.sin (k * x) + f x * (α * Real.sin (k * x)) := by
      ext x; ring
    rw [heq]
    exact integral_add h1_int h3_int
  rw [hrob, hcos_eq, hcomb]
  ring

/-- **Second-order integration by parts for the Robin Laplacian**: if $f$ is $C^2$ on $(-\infty, 0]$
with $f, f'' \in L^1(-\infty, 0]$, $f(x), f'(x) \to 0$ as $x \to -\infty$, and the Robin
boundary condition $f'(0) + \alpha f(0) = 0$ holds, then
$$
\mathcal{F}_\alpha f''(k) = -k^2 \mathcal{F}_\alpha f(k).
$$ -/
theorem robinTransform_second_deriv {α : ℝ} {f f' f'' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt f (f' x) x)
    (hderiv' : ∀ x ∈ Iic (0 : ℝ), HasDerivAt f' (f'' x) x)
    (hf : IntegrableOn f (Iic 0)) (hf'' : IntegrableOn f'' (Iic 0))
    (hbot : Tendsto f atBot (𝓝 0)) (hbot' : Tendsto f' atBot (𝓝 0))
    (hbc : f' 0 + α * f 0 = 0) (k : ℝ) :
    robinTransform α f'' k = -k ^ 2 * robinTransform α f k := by
  have hW_deriv : ∀ x ∈ Iic (0 : ℝ),
      HasDerivAt (fun y ↦ f' y * robinKernel α k y - f y * deriv (robinKernel α k) y)
        (f'' x * robinKernel α k x - f x * (-k ^ 2 * robinKernel α k x)) x := by
    intro x hx
    have h1 := (hderiv' x hx).mul (hasDerivAt_robinKernel α k x)
    have h2 := (hderiv x hx).mul (hasDerivAt_robinKernel_second α k x)
    have h1' : HasDerivAt (fun y ↦ f' y * robinKernel α k y)
        (f'' x * robinKernel α k x + f' x * deriv (robinKernel α k) x) x := by
      rw [deriv_robinKernel]
      exact h1
    convert h1'.sub h2 using 1
    ring
  have h1_int : IntegrableOn (fun x ↦ f'' x * robinKernel α k x) (Iic 0) :=
    integrableOn_mul_robinKernel hf''
  have h2_int : IntegrableOn (fun x ↦ f x * (-k ^ 2 * robinKernel α k x)) (Iic 0) := by
    have : (fun x ↦ f x * (-k ^ 2 * robinKernel α k x)) =
        fun x ↦ (-k ^ 2) * (f x * robinKernel α k x) := by ext x; ring
    rw [this]
    exact (integrableOn_mul_robinKernel hf).const_mul _
  have hbot_W : Tendsto
      (fun x ↦ f' x * robinKernel α k x - f x * deriv (robinKernel α k) x) atBot (𝓝 0) := by
    have hbot1 : Tendsto (fun x ↦ f' x * robinKernel α k x) atBot (𝓝 0) := by
      refine squeeze_zero_norm (fun x ↦ ?_) (by simpa using hbot'.norm.const_mul (|k| + |α|))
      rw [Real.norm_eq_abs, abs_mul, mul_comm (|k| + |α|)]
      exact mul_le_mul_of_nonneg_left (abs_robinKernel_le α k x) (abs_nonneg _)
    have hbot2 : Tendsto (fun x ↦ f x * deriv (robinKernel α k) x) atBot (𝓝 0) := by
      refine squeeze_zero_norm (fun x ↦ ?_)
        (by simpa using hbot.norm.const_mul (|k| * (|k| + |α|)))
      rw [Real.norm_eq_abs, abs_mul, mul_comm (|k| * (|k| + |α|))]
      exact mul_le_mul_of_nonneg_left (abs_deriv_robinKernel_le α k x) (abs_nonneg _)
    simpa using hbot1.sub hbot2
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hW_deriv (h1_int.sub h2_int) hbot_W
  have hzero_bc : f' 0 * robinKernel α k 0 - f 0 * deriv (robinKernel α k) 0 = 0 := by
    have hKbc := robinKernel_boundary_cond α k
    have hK' : deriv (robinKernel α k) 0 = -α * robinKernel α k 0 := by linarith
    rw [hK']
    calc f' 0 * robinKernel α k 0 - f 0 * (-α * robinKernel α k 0)
        = (f' 0 + α * f 0) * robinKernel α k 0 := by ring
      _ = 0 * robinKernel α k 0 := by rw [hbc]
      _ = 0 := zero_mul _
  rw [hzero_bc, sub_zero, integral_sub h1_int h2_int] at hftc
  have h2_eq : ∫ x in Iic (0 : ℝ), f x * (-k ^ 2 * robinKernel α k x) =
      -k ^ 2 * robinTransform α f k := by
    have : (fun x ↦ f x * (-k ^ 2 * robinKernel α k x)) =
        fun x ↦ (-k ^ 2) * (f x * robinKernel α k x) := by ext x; ring
    rw [this, integral_const_mul, robinTransform_def]
  rw [robinTransform_def]
  linarith

end RobinTransform

/-! ### 3. Bound state for α < 0 -/

section BoundState

/-- The Robin bound state $\phi_\alpha(x) = e^{-\alpha x}$ on $(-\infty, 0]$ (square-integrable
when $\alpha < 0$). -/
noncomputable def robinBoundState (α x : ℝ) : ℝ :=
  Real.exp (-α * x)

/-- Unfolded definition of `robinBoundState`. -/
theorem robinBoundState_def (α x : ℝ) : robinBoundState α x = Real.exp (-α * x) := by rfl

/-- Evaluation of the bound state at $x = 0$: $\phi_\alpha(0) = 1$. -/
@[simp]
theorem robinBoundState_zero (α : ℝ) : robinBoundState α 0 = 1 := by
  simp [robinBoundState]

/-- Spatial derivative of the bound state: $\phi_\alpha'(x) = -\alpha \phi_\alpha(x)$. -/
theorem hasDerivAt_robinBoundState (α x : ℝ) :
    HasDerivAt (robinBoundState α) (-α * robinBoundState α x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -α * y) (-α) x := by
    simpa using (hasDerivAt_id x).const_mul (-α)
  have h : HasDerivAt (robinBoundState α) (Real.exp (-α * x) * (-α)) x :=
    (Real.hasDerivAt_exp (-α * x)).comp x hlin
  convert h using 1
  simp only [robinBoundState]
  ring

/-- Spatial derivative of `robinBoundState α` evaluated via `deriv`. -/
theorem deriv_robinBoundState (α x : ℝ) :
    deriv (robinBoundState α) x = -α * robinBoundState α x :=
  (hasDerivAt_robinBoundState α x).deriv

/-- Second spatial derivative of the bound state: $\phi_\alpha''(x) = \alpha^2 \phi_\alpha(x)$. -/
theorem hasDerivAt_robinBoundState_second (α x : ℝ) :
    HasDerivAt (deriv (robinBoundState α)) (α ^ 2 * robinBoundState α x) x := by
  have hfn : deriv (robinBoundState α) = fun y ↦ -α * robinBoundState α y :=
    funext (deriv_robinBoundState α)
  rw [hfn]
  convert (hasDerivAt_robinBoundState α x).const_mul (-α) using 1
  ring

/-- The bound state satisfies the homogeneous Robin boundary condition at $x = 0$. -/
theorem robinBoundState_boundary_cond (α : ℝ) :
    deriv (robinBoundState α) 0 + α * robinBoundState α 0 = 0 := by
  rw [deriv_robinBoundState, robinBoundState_zero]
  ring

/-- For $\alpha < 0$, the bound state decays to $0$ as $x \to -\infty$. -/
theorem tendsto_robinBoundState_atBot {α : ℝ} (hα : α < 0) :
    Tendsto (robinBoundState α) atBot (𝓝 0) := by
  have hpos : 0 < -α := neg_pos.mpr hα
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hpos)

/-- For $\alpha < 0$, the bound state is integrable on $(-\infty, 0]$. -/
theorem integrableOn_robinBoundState {α : ℝ} (hα : α < 0) :
    IntegrableOn (robinBoundState α) (Iic 0) :=
  integrableOn_exp_mul_Iic (neg_pos.mpr hα) 0

/-- Exact $L^2(-\infty, 0]$ norm squared of the bound state for $\alpha < 0$:
$\int_{-\infty}^0 \phi_\alpha(x)^2\,dx = -(2\alpha)^{-1}$. -/
theorem integral_robinBoundState_sq {α : ℝ} (hα : α < 0) :
    ∫ x in Iic (0 : ℝ), (robinBoundState α x) ^ 2 = -(2 * α)⁻¹ := by
  have hsq : (fun x ↦ (robinBoundState α x) ^ 2) = fun x ↦ Real.exp ((-2 * α) * x) := by
    ext x
    simp only [robinBoundState, sq, ← Real.exp_add]
    ring_nf
  rw [hsq, integral_exp_mul_Iic (by linarith : 0 < -2 * α) 0]
  simp only [mul_zero, Real.exp_zero, one_div]
  ring

/-- Normalized projection coefficient onto the bound state $\phi_\alpha$ for $\alpha < 0$:
$c_\alpha(g) = -2\alpha \int_{-\infty}^0 e^{-\alpha x} g(x)\,dx$. -/
noncomputable def robinBoundCoeff (α : ℝ) (g : ℝ → ℝ) : ℝ :=
  -2 * α * ∫ x in Iic (0 : ℝ), Real.exp (-α * x) * g x

/-- Unfolded definition of `robinBoundCoeff`. -/
theorem robinBoundCoeff_def (α : ℝ) (g : ℝ → ℝ) :
    robinBoundCoeff α g = -2 * α * ∫ x in Iic (0 : ℝ), Real.exp (-α * x) * g x := by rfl

/-- Projection idempotence on multiples of the bound state: for $\alpha < 0$,
$c_\alpha(C \phi_\alpha) = C$. -/
theorem robinBoundCoeff_smul_robinBoundState {α : ℝ} (hα : α < 0) (C : ℝ) :
    robinBoundCoeff α (fun x ↦ C * Real.exp (-α * x)) = C := by
  rw [robinBoundCoeff_def]
  have hrew : (fun x ↦ Real.exp (-α * x) * (C * Real.exp (-α * x))) =
      fun x ↦ C * (robinBoundState α x) ^ 2 := by
    ext x
    simp only [robinBoundState, sq]
    ring
  rw [hrew, integral_const_mul, integral_robinBoundState_sq hα]
  have hne : α ≠ 0 := hα.ne
  field_simp [hne]

/-- Orthogonality of the bound state to all continuous-spectrum modes: for $\alpha < 0$ and all
$k \in \mathbb{R}$, $\mathcal{F}_\alpha(\phi_\alpha)(k) = 0$. -/
theorem robinTransform_robinBoundState {α : ℝ} (hα : α < 0) (k : ℝ) :
    robinTransform α (robinBoundState α) k = 0 := by
  have hderiv : ∀ x ∈ Iic (0 : ℝ),
      HasDerivAt (fun y ↦ Real.exp (-α * y) * Real.sin (k * y))
        (robinBoundState α x * robinKernel α k x) x := by
    intro x _
    have h1 := hasDerivAt_robinBoundState α x
    have hk : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h2 : HasDerivAt (fun y ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
      (Real.hasDerivAt_sin (k * x)).comp x hk
    have hmul : HasDerivAt (fun y ↦ Real.exp (-α * y) * Real.sin (k * y))
        (-α * robinBoundState α x * Real.sin (k * x) +
          robinBoundState α x * (Real.cos (k * x) * k)) x := h1.mul h2
    convert hmul using 1
    simp only [robinKernel]
    ring
  have hint : IntegrableOn (fun x ↦ robinBoundState α x * robinKernel α k x) (Iic 0) :=
    integrableOn_mul_robinKernel (integrableOn_robinBoundState hα)
  have hbot : Tendsto (fun x ↦ Real.exp (-α * x) * Real.sin (k * x)) atBot (𝓝 0) := by
    refine squeeze_zero_norm (fun x ↦ ?_) (by simpa using (tendsto_robinBoundState_atBot hα).norm)
    rw [Real.norm_eq_abs, abs_mul, robinBoundState_def]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint hbot
  simpa [robinTransform] using hftc

end BoundState

end Fourier
