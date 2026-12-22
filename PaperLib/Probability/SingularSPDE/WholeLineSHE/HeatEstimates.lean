module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.ParabolicSPDE.DalangRegularity
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Whole-Line Heat-Kernel Algebra, Increment Energies, and Duhamel Heat Equation

Under standard Lean axioms, heat-kernel estimates supporting the 1D whole-line multiplicative
stochastic heat
equation: square and exponential-weight bounds, exact narrow-wedge kernel convolution, continuous
caloric propagator paths, space-time $L^2$ increment energy bounds, Duhamel's heat equation, and
the narrow-wedge initial trace.
-/

@[expose] public section

open MeasureTheory Set Filter Real InnerProductSpace Laplacian
open scoped Topology ContDiff Convolution ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Heat-Kernel Square, Convolution, and Exponential-Weight Estimates -/

section HeatKernelAlgebra

/-- Exact square identity: $G_\alpha(r, z)^2 = (2\sqrt{\pi\alpha r})^{-1} G_{\alpha/2}(r, z)$. -/
theorem lineHeatKernel_sq_eq {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (z : ℝ) :
    lineHeatKernel α r z ^ 2 =
      (2 * √(Real.pi * α * r))⁻¹ * lineHeatKernel (α / 2) r z := by
  rw [lineHeatKernel_of_pos hα hr, lineHeatKernel_of_pos (half_pos hα) hr]
  have h1 : 0 < 2 * Real.pi * α * r := by positivity
  have h2 : 0 < Real.pi * α * r := by positivity
  have hcoef : ((2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ))) ^ 2 =
      (2 * √(Real.pi * α * r))⁻¹ * (2 * Real.pi * (α / 2) * r) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]
    have hmul : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    rw [hmul, Real.rpow_neg_one, show 2 * Real.pi * (α / 2) * r = Real.pi * α * r by ring,
      Real.rpow_neg h2.le, ← Real.sqrt_eq_rpow]
    have hsq : √(Real.pi * α * r) * √(Real.pi * α * r) = Real.pi * α * r :=
      Real.mul_self_sqrt h2.le
    have hne : √(Real.pi * α * r) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
    field_simp [hne, h1.ne', h2.ne']
    linarith [hsq]
  have hexp : (Real.exp (-(z ^ 2) / (2 * α * r))) ^ 2 =
      Real.exp (-(z ^ 2) / (2 * (α / 2) * r)) := by
    rw [← exp_natCast_mul]; congr 1
    have hne : α * r ≠ 0 := by positivity
    field_simp [hne]; ring
  calc ((2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z ^ 2) / (2 * α * r))) ^ 2
      = ((2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ))) ^ 2 *
          (Real.exp (-(z ^ 2) / (2 * α * r))) ^ 2 := mul_pow _ _ 2
    _ = _ := by rw [hcoef, hexp, mul_assoc]

/-- Upper bound $G_\alpha(r, z) \le (2\pi\alpha r)^{-1/2}$. -/
theorem lineHeatKernel_le {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (z : ℝ) :
    lineHeatKernel α r z ≤ (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ)) := by
  rw [lineHeatKernel_of_pos hα hr]
  refine mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) ?_
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))

/-- Shifted Chapman–Kolmogorov identity
$\int G_\alpha(r_1, x - y) G_\alpha(r_2, y - z)\,dy = G_\alpha(r_1 + r_2, x - z)$. -/
theorem integral_lineHeatKernel_mul_lineHeatKernel {α r₁ r₂ : ℝ} (hα : 0 < α) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (x z : ℝ) :
    (∫ y : ℝ, lineHeatKernel α r₁ (x - y) * lineHeatKernel α r₂ (y - z)) =
      lineHeatKernel α (r₁ + r₂) (x - z) := by
  have h := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ ↦ lineHeatKernel α r₁ (x - z - y) * lineHeatKernel α r₂ y) z
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α r₁ (x - y) * lineHeatKernel α r₂ (y - z)) =
      fun y ↦ lineHeatKernel α r₁ (x - z - (y - z)) * lineHeatKernel α r₂ (y - z) := by
    ext y; ring_nf
  rw [hcongr, h, lineHeatKernel_convolution hα hr₁ hr₂ (x - z)]

/-- Exact spatial $L^2$ norm of the heat kernel:
$\int G_\alpha(r, x - y)^2\,dy = (2\sqrt{\pi\alpha r})^{-1}$. -/
theorem integral_lineHeatKernel_sq {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (x : ℝ) :
    (∫ y : ℝ, lineHeatKernel α r (x - y) ^ 2) = (2 * √(Real.pi * α * r))⁻¹ := by
  simp_rw [lineHeatKernel_sq_eq hα hr]
  rw [MeasureTheory.integral_const_mul,
    show (fun y : ℝ ↦ lineHeatKernel (α / 2) r (x - y)) =
        fun y ↦ lineHeatKernel (α / 2) r (y - x) from
      funext fun y ↦ by rw [← lineHeatKernel_neg, neg_sub],
    integral_sub_right_eq_self (lineHeatKernel (α / 2) r) x,
    integral_lineHeatKernel (half_pos hα) hr, mul_one]

/-- Integrability of $y \mapsto G_\alpha(r, x - y)^2$. -/
theorem integrable_lineHeatKernel_sq {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) ^ 2) := by
  simp_rw [lineHeatKernel_sq_eq hα hr]
  refine (((integrable_lineHeatKernel (half_pos hα) hr).comp_sub_right x).const_mul
    ((2 * √(Real.pi * α * r))⁻¹)).congr (.of_forall fun y ↦ ?_)
  dsimp only; rw [← lineHeatKernel_neg, neg_sub]

/-- Exact narrow-wedge squared heat-kernel convolution identity:
$\int G_\alpha(t - s, x - y)^2 G_\alpha(s, y)^2\,dy =
\frac{\sqrt{t}}{2\sqrt{\pi\alpha}\sqrt{(t-s)s}} G_\alpha(t, x)^2$. -/
theorem integral_lineHeatKernel_sq_mul_sq {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (hst : s < t)
    (x : ℝ) :
    (∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) =
      (√t / (2 * √(Real.pi * α) * √((t - s) * s))) * lineHeatKernel α t x ^ 2 := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have ht : 0 < t := hs.trans hst
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) =
      fun y ↦ ((2 * √(Real.pi * α * (t - s)))⁻¹ * (2 * √(Real.pi * α * s))⁻¹) *
        (lineHeatKernel (α / 2) (t - s) (x - y) * lineHeatKernel (α / 2) s y) := by
    ext y; rw [lineHeatKernel_sq_eq hα hts, lineHeatKernel_sq_eq hα hs]; ring
  rw [hcongr, MeasureTheory.integral_const_mul, lineHeatKernel_convolution (half_pos hα) hts hs x,
    sub_add_cancel]
  have hsqt := lineHeatKernel_sq_eq hα ht x
  have hGhalf : lineHeatKernel (α / 2) t x =
      (2 * √(Real.pi * α * t)) * lineHeatKernel α t x ^ 2 := by
    have hne : 2 * √(Real.pi * α * t) ≠ 0 := by positivity
    rw [hsqt, mul_inv_cancel_left₀ hne]
  rw [hGhalf, ← mul_assoc]
  congr 1
  rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α),
    Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α),
    Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α),
    Real.sqrt_mul hts.le]
  have hpa : √(Real.pi * α) ≠ 0 := by positivity
  have hst1 : √(t - s) ≠ 0 := by positivity
  have hs1 : √s ≠ 0 := by positivity
  field_simp [hpa, hst1, hs1]

/-- Integrability of $y \mapsto G_\alpha(t - s, x - y)^2 G_\alpha(s, y)^2$. -/
theorem integrable_lineHeatKernel_sq_mul_sq {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (hst : s < t)
    (x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hbd : ∀ y, lineHeatKernel α s y ^ 2 ≤ ((2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ))) ^ 2 :=
    fun y ↦ pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_le hα hs y) 2
  refine ((integrable_lineHeatKernel_sq hα hts x).mul_const
    (((2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ))) ^ 2)).mono' ?_ (.of_forall fun y ↦ ?_)
  · refine (((by fun_prop : Continuous fun y : ℝ ↦
      (2 * Real.pi * α * (t - s)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((x - y) ^ 2) / (2 * α * (t - s)))).pow 2).mul
      ((by fun_prop : Continuous fun y : ℝ ↦
        (2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(y ^ 2) / (2 * α * s))).pow 2)).aestronglyMeasurable.congr
      (.of_forall fun y ↦ ?_)
    simp [lineHeatKernel_of_pos hα hts, lineHeatKernel_of_pos hα hs]
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hbd y) (sq_nonneg _)

/-- Exact Gaussian exponential propagator identity for any $c \in \mathbb{R}$:
$\int G_\alpha(t, x - y) e^{c y}\,dy = e^{c x + c^2 \alpha t / 2}$. -/
theorem lineHeatPropagator_exp_mul {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (c x : ℝ) :
    lineHeatPropagator α t (fun y ↦ Real.exp (c * y)) x =
      Real.exp (c * x + c ^ 2 * α * t / 2) := by
  rw [lineHeatPropagator_def]
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α t (x - y) * Real.exp (c * y)) =
      fun y ↦ Real.exp (c * x + c ^ 2 * α * t / 2) *
        lineHeatKernel α t (y - (x + c * α * t)) := by
    ext y; rw [lineHeatKernel_of_pos hα ht, lineHeatKernel_of_pos hα ht]
    have hsq : -(x - y) ^ 2 / (2 * α * t) + c * y =
        (c * x + c ^ 2 * α * t / 2) + -(y - (x + c * α * t)) ^ 2 / (2 * α * t) := by
      have hne : 2 * α * t ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [mul_assoc, ← Real.exp_add, hsq, Real.exp_add]; ring
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_sub_right_eq_self (lineHeatKernel α t) (x + c * α * t),
    integral_lineHeatKernel hα ht, mul_one]

/-- Integrability of $y \mapsto G_\alpha(t, x - y) e^{c y}$. -/
theorem integrable_lineHeatKernel_mul_exp_mul {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (c x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α t (x - y) * Real.exp (c * y)) := by
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α t (x - y) * Real.exp (c * y)) =
      fun y ↦ Real.exp (c * x + c ^ 2 * α * t / 2) *
        lineHeatKernel α t (y - (x + c * α * t)) := by
    ext y; rw [lineHeatKernel_of_pos hα ht, lineHeatKernel_of_pos hα ht]
    have hsq : -(x - y) ^ 2 / (2 * α * t) + c * y =
        (c * x + c ^ 2 * α * t / 2) + -(y - (x + c * α * t)) ^ 2 / (2 * α * t) := by
      have hne : 2 * α * t ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [mul_assoc, ← Real.exp_add, hsq, Real.exp_add]; ring
  rw [hcongr]
  exact ((integrable_lineHeatKernel hα ht).comp_sub_right (x + c * α * t)).const_mul _

/-- Integrability of $y \mapsto G_\alpha(t, x - y) e^{a |y|}$. -/
theorem integrable_lineHeatKernel_mul_exp_abs {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (a x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α t (x - y) * Real.exp (a * |y|)) := by
  have hsum : Integrable (fun y : ℝ ↦ lineHeatKernel α t (x - y) * Real.exp (a * y) +
      lineHeatKernel α t (x - y) * Real.exp ((-a) * y)) :=
    (integrable_lineHeatKernel_mul_exp_mul hα ht a x).add
      (integrable_lineHeatKernel_mul_exp_mul hα ht (-a) x)
  refine hsum.mono' ?_ (.of_forall fun y ↦ ?_)
  · refine ((by fun_prop : Continuous fun y : ℝ ↦
      ((2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((x - y) ^ 2) / (2 * α * t))) *
        Real.exp (a * |y|)).aestronglyMeasurable).congr (.of_forall fun y ↦ ?_)
    simp [lineHeatKernel_of_pos hα ht]
  · rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (lineHeatKernel_nonneg _ _ _)
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos ((-a) * y)]
    · rw [abs_of_nonpos hy, show a * -y = (-a) * y by ring]; linarith [Real.exp_pos (a * y)]

/-- Sub-exponential propagator bound:
$\int G_\alpha(t, x - y) e^{a |y|}\,dy \le 2 e^{a^2 \alpha t / 2} e^{a |x|}$. -/
theorem integral_lineHeatKernel_mul_exp_abs_le {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    (∫ y : ℝ, lineHeatKernel α t (x - y) * Real.exp (a * |y|)) ≤
      2 * Real.exp (a ^ 2 * α * t / 2) * Real.exp (a * |x|) := by
  have hle : (∫ y : ℝ, lineHeatKernel α t (x - y) * Real.exp (a * |y|)) ≤
      ∫ y : ℝ, (lineHeatKernel α t (x - y) * Real.exp (a * y) +
        lineHeatKernel α t (x - y) * Real.exp ((-a) * y)) := by
    refine integral_mono (integrable_lineHeatKernel_mul_exp_abs hα ht a x)
      ((integrable_lineHeatKernel_mul_exp_mul hα ht a x).add
        (integrable_lineHeatKernel_mul_exp_mul hα ht (-a) x)) fun y ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (lineHeatKernel_nonneg _ _ _)
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos ((-a) * y)]
    · rw [abs_of_nonpos hy, show a * -y = (-a) * y by ring]; linarith [Real.exp_pos (a * y)]
  rw [integral_add (integrable_lineHeatKernel_mul_exp_mul hα ht a x)
    (integrable_lineHeatKernel_mul_exp_mul hα ht (-a) x)] at hle
  have h1 := lineHeatPropagator_exp_mul hα ht a x
  have h2 := lineHeatPropagator_exp_mul hα ht (-a) x
  rw [lineHeatPropagator_def] at h1 h2
  rw [h1, h2] at hle
  have he1 : Real.exp (a * x + a ^ 2 * α * t / 2) ≤
      Real.exp (a ^ 2 * α * t / 2) * Real.exp (a * |x|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self x])
  have he2 : Real.exp ((-a) * x + (-a) ^ 2 * α * t / 2) ≤
      Real.exp (a ^ 2 * α * t / 2) * Real.exp (a * |x|) := by
    rw [← Real.exp_add, neg_sq]; exact Real.exp_le_exp.mpr (by nlinarith [neg_le_abs x])
  linarith

/-- Integrability of $y \mapsto G_\alpha(r, x - y)^2 e^{a |y|}$. -/
theorem integrable_lineHeatKernel_sq_mul_exp_abs {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (a x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) ^ 2 * Real.exp (a * |y|)) := by
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α r (x - y) ^ 2 * Real.exp (a * |y|)) =
      fun y ↦ (2 * √(Real.pi * α * r))⁻¹ *
        (lineHeatKernel (α / 2) r (x - y) * Real.exp (a * |y|)) := by
    ext y; rw [lineHeatKernel_sq_eq hα hr, mul_assoc]
  rw [hcongr]
  exact (integrable_lineHeatKernel_mul_exp_abs (half_pos hα) hr a x).const_mul _

/-- Exponential-weight bound for the squared heat kernel:
$\int G_\alpha(r, x - y)^2 e^{a |y|}\,dy \le \frac{e^{a^2 \alpha r / 4}}{\sqrt{\pi\alpha r}}
e^{a |x|}$. -/
theorem integral_lineHeatKernel_sq_mul_exp_abs_le {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    (∫ y : ℝ, lineHeatKernel α r (x - y) ^ 2 * Real.exp (a * |y|)) ≤
      (Real.exp (a ^ 2 * α * r / 4) / √(Real.pi * α * r)) * Real.exp (a * |x|) := by
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α r (x - y) ^ 2 * Real.exp (a * |y|)) =
      fun y ↦ (2 * √(Real.pi * α * r))⁻¹ *
        (lineHeatKernel (α / 2) r (x - y) * Real.exp (a * |y|)) := by
    ext y; rw [lineHeatKernel_sq_eq hα hr, mul_assoc]
  rw [hcongr, MeasureTheory.integral_const_mul]
  have h := integral_lineHeatKernel_mul_exp_abs_le (half_pos hα) hr ha x
  calc (2 * √(Real.pi * α * r))⁻¹ *
        ∫ y : ℝ, lineHeatKernel (α / 2) r (x - y) * Real.exp (a * |y|)
      ≤ (2 * √(Real.pi * α * r))⁻¹ *
          (2 * Real.exp (a ^ 2 * (α / 2) * r / 2) * Real.exp (a * |x|)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (Real.exp (a ^ 2 * α * r / 4) / √(Real.pi * α * r)) * Real.exp (a * |x|) := by
        rw [show a ^ 2 * (α / 2) * r / 2 = a ^ 2 * α * r / 4 by ring]
        have hne : √(Real.pi * α * r) ≠ 0 := by positivity
        field_simp [hne]

/-- Scaling change of variables for the heat propagator:
$(P_t^\alpha f)(x) = \int G_1(1, u) f(x - \sqrt{\alpha t}\,u)\,du$ for $\alpha > 0, t > 0$. -/
theorem lineHeatPropagator_eq_integral_std {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (f : ℝ → ℝ) (x : ℝ) :
    lineHeatPropagator α t f x =
      ∫ u : ℝ, lineHeatKernel 1 1 u * f (x - √(α * t) * u) := by
  rw [lineHeatPropagator_def]
  have hσ : 0 < √(α * t) := Real.sqrt_pos.mpr (mul_pos hα ht)
  have h1 : (∫ y : ℝ, lineHeatKernel α t (x - y) * f y) =
      ∫ z : ℝ, lineHeatKernel α t z * f (x - z) := by
    have hsub := integral_sub_left_eq_self (fun y : ℝ ↦ lineHeatKernel α t (x - y) * f y) volume x
    simpa only [sub_sub_cancel] using hsub.symm
  rw [h1]
  have hmul := Measure.integral_comp_mul_left (fun z : ℝ ↦ lineHeatKernel α t z * f (x - z))
    (√(α * t))
  rw [abs_of_pos (inv_pos.mpr hσ), smul_eq_mul] at hmul
  have hscale : (∫ z : ℝ, lineHeatKernel α t z * f (x - z)) =
      ∫ u : ℝ, √(α * t) * (lineHeatKernel α t (√(α * t) * u) * f (x - √(α * t) * u)) := by
    rw [MeasureTheory.integral_const_mul, hmul, mul_inv_cancel_left₀ hσ.ne']
  rw [hscale]
  congr 1 with u
  rw [lineHeatKernel_of_pos hα ht, lineHeatKernel_of_pos one_pos one_pos]
  have hsq : (√(α * t) * u) ^ 2 / (2 * α * t) = u ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hα ht).le]
    have hne : α * t ≠ 0 := (mul_pos hα ht).ne'
    field_simp [hne]
  have hcoef : √(α * t) * (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi * 1 * 1) ^ (-(1 / 2 : ℝ)) := by
    rw [show 2 * Real.pi * 1 * 1 = 2 * Real.pi by ring,
      show 2 * Real.pi * α * t = (2 * Real.pi) * (α * t) by ring,
      Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_neg (mul_pos hα ht).le, ← Real.sqrt_eq_rpow]
    field_simp [hσ.ne']
  rw [neg_div, neg_div, hsq, show 2 * (1 : ℝ) * 1 = 2 by ring, ← mul_assoc, ← mul_assoc, hcoef]

/-- Continuous caloric trajectory $t \mapsto P_t^\alpha z_0$ on $[0, T] \times \mathbb{R}$ for
continuous sub-exponential initial data $z_0$. -/
noncomputable def lineHeatPropagatorPath (α T : ℝ) (z₀ : C(ℝ, ℝ)) :
    C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := by
  classical
  exact if h : 0 < α ∧ HasSubexpGrowth z₀ then
    ContinuousMap.curry
      ⟨fun p : Icc (0 : ℝ) T × ℝ ↦ ∫ u : ℝ, lineHeatKernel 1 1 u * z₀ (p.2 - √(α * p.1.val) * u), by
        rcases h with ⟨hα, C, hC, κ, hκ, hbound⟩
        rw [continuous_iff_continuousAt]
        intro ⟨t₀, x₀⟩
        have hdom_int : Integrable (fun u : ℝ ↦
            lineHeatKernel 1 1 u * (C * Real.exp (κ * (|x₀| + 1)) *
              Real.exp ((κ * √(α * max T 0)) * |u|))) := by
          have h := integrable_lineHeatKernel_mul_exp_abs one_pos one_pos
            (κ * √(α * max T 0)) 0
          have hcongr : (fun u : ℝ ↦ lineHeatKernel 1 1 u * (C * Real.exp (κ * (|x₀| + 1)) *
              Real.exp ((κ * √(α * max T 0)) * |u|))) =
              fun u ↦ (C * Real.exp (κ * (|x₀| + 1))) *
                (lineHeatKernel 1 1 (0 - u) * Real.exp ((κ * √(α * max T 0)) * |u|)) := by
            ext u; rw [zero_sub, lineHeatKernel_neg]; ring
          rw [hcongr]; exact h.const_mul _
        refine continuousAt_of_dominated (bound := fun u : ℝ ↦
            lineHeatKernel 1 1 u * (C * Real.exp (κ * (|x₀| + 1)) *
              Real.exp ((κ * √(α * max T 0)) * |u|))) ?_ ?_ hdom_int ?_
        · refine Eventually.of_forall fun p ↦ ?_
          have hc : Continuous (fun u : ℝ ↦ lineHeatKernel 1 1 u * z₀ (p.2 - √(α * p.1.val) * u)) :=
            ((by fun_prop : Continuous fun u : ℝ ↦ (2 * Real.pi * 1 * 1) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(u ^ 2) / (2 * 1 * 1))).congr fun u ↦
                (lineHeatKernel_of_pos one_pos one_pos u).symm).mul
              (z₀.continuous.comp (by fun_prop))
          exact hc.aestronglyMeasurable
        · have hnhd : {p : Icc (0 : ℝ) T × ℝ | |p.2 - x₀| < 1} ∈ 𝓝 (t₀, x₀) :=
            (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const))
              continuous_const).mem_nhds (by simp)
          filter_upwards [hnhd] with p hp
          filter_upwards with u
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (lineHeatKernel_nonneg _ _ _)
          calc |z₀ (p.2 - √(α * p.1.val) * u)|
              ≤ C * Real.exp (κ * |p.2 - √(α * p.1.val) * u|) := hbound _
            _ ≤ C * Real.exp (κ * ((|x₀| + 1) + √(α * max T 0) * |u|)) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_left ?_ hκ)) hC
                have hx : |p.2| ≤ |x₀| + 1 := by
                  have htri := abs_sub_abs_le_abs_sub p.2 x₀
                  linarith [hp]
                have ht : √(α * p.1.val) ≤ √(α * max T 0) :=
                  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (p.1.property.2.trans
                      (le_max_left T 0))
                    hα.le)
                calc |p.2 - √(α * p.1.val) * u|
                    ≤ |p.2| + |√(α * p.1.val) * u| := abs_sub _ _
                  _ = |p.2| + √(α * p.1.val) * |u| := by
                      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                  _ ≤ (|x₀| + 1) + √(α * max T 0) * |u| := by
                      gcongr
            _ = C * Real.exp (κ * (|x₀| + 1)) * Real.exp ((κ * √(α * max T 0)) * |u|) := by
                rw [mul_add, Real.exp_add, mul_assoc, mul_assoc]
        · filter_upwards with u
          exact (continuous_const.mul (z₀.continuous.comp
            (continuous_snd.sub ((Real.continuous_sqrt.comp
              (continuous_const.mul (continuous_subtypeVal.comp continuous_fst))).mul
              continuous_const)))).continuousAt⟩
  else 0

/-- `lineHeatPropagatorPath` vanishes when $\alpha \le 0$. -/
@[simp] theorem lineHeatPropagatorPath_of_alpha_nonpos {α : ℝ} (hα : α ≤ 0) (T : ℝ)
    (z₀ : C(ℝ, ℝ)) : lineHeatPropagatorPath α T z₀ = 0 := by
  unfold lineHeatPropagatorPath
  simp [not_lt.mpr hα]

/-- Evaluation of `lineHeatPropagatorPath` at $t = 0$. -/
theorem lineHeatPropagatorPath_zero {α T : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)}
    (hz₀ : HasSubexpGrowth z₀) (h0 : (0 : ℝ) ∈ Icc 0 T) (x : ℝ) :
    lineHeatPropagatorPath α T z₀ ⟨0, h0⟩ x = z₀ x := by
  unfold lineHeatPropagatorPath
  rw [dite_eq_left ⟨hα, hz₀⟩, ContinuousMap.curry_apply]
  simp only [ContinuousMap.coe_mk, mul_zero, Real.sqrt_zero, zero_mul, sub_zero,
    MeasureTheory.integral_mul_const, integral_lineHeatKernel one_pos one_pos, one_mul]

/-- Evaluation of `lineHeatPropagatorPath` at $t > 0$. -/
theorem lineHeatPropagatorPath_of_pos {α T : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)}
    (hz₀ : HasSubexpGrowth z₀) {t : Icc (0 : ℝ) T} (ht : 0 < t.val) (x : ℝ) :
    lineHeatPropagatorPath α T z₀ t x = lineHeatPropagator α t.val z₀ x := by
  unfold lineHeatPropagatorPath
  rw [dite_eq_left ⟨hα, hz₀⟩, ContinuousMap.curry_apply]
  exact (lineHeatPropagator_eq_integral_std hα ht z₀ x).symm

/-- Sub-exponential bound for `lineHeatPropagatorPath`. -/
theorem abs_lineHeatPropagatorPath_le {α T : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)}
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hbound : ∀ x, |z₀ x| ≤ C * Real.exp (κ * |x|))
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    |lineHeatPropagatorPath α T z₀ t x| ≤
      2 * C * Real.exp (κ ^ 2 * α * max T 0 / 2) * Real.exp (κ * |x|) := by
  have hz₀ : HasSubexpGrowth z₀ := ⟨C, hC, κ, hκ, hbound⟩
  rcases eq_or_lt_of_le t.property.1 with ht0 | htpos
  · have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, t.property.1.trans t.property.2⟩
    rw [show t = ⟨0, h0⟩ from Subtype.ext ht0.symm, lineHeatPropagatorPath_zero hα hz₀ h0 x]
    have hexp : 1 ≤ Real.exp (κ ^ 2 * α * max T 0 / 2) :=
      Real.one_le_exp (by positivity)
    have h1 : C ≤ 2 * C * Real.exp (κ ^ 2 * α * max T 0 / 2) := by nlinarith
    exact (hbound x).trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  · rw [lineHeatPropagatorPath_of_pos hα hz₀ htpos x, lineHeatPropagator_def]
    calc |∫ y : ℝ, lineHeatKernel α t.val (x - y) * z₀ y|
        ≤ ∫ y : ℝ, |lineHeatKernel α t.val (x - y) * z₀ y| := abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, C * (lineHeatKernel α t.val (x - y) * Real.exp (κ * |y|)) := by
          refine integral_mono ?_
            ((integrable_lineHeatKernel_mul_exp_abs hα htpos κ x).const_mul C) fun y ↦ ?_
          · refine ((integrable_lineHeatKernel_mul_exp_abs hα htpos κ x).const_mul C).mono' ?_
              (.of_forall fun y ↦ ?_)
            · refine (((by fun_prop : Continuous fun y : ℝ ↦
                (2 * Real.pi * α * t.val) ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-((x - y) ^ 2) / (2 * α * t.val))).mul z₀.continuous).abs
                |>.aestronglyMeasurable).congr (.of_forall fun y ↦ ?_)
              simp [lineHeatKernel_of_pos hα htpos]
            · rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul,
                abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
              have := mul_le_mul_of_nonneg_left (hbound y) (lineHeatKernel_nonneg α t.val (x - y))
              linarith
          · rw [abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
            have := mul_le_mul_of_nonneg_left (hbound y) (lineHeatKernel_nonneg α t.val (x - y))
            linarith
      _ = C * ∫ y : ℝ, lineHeatKernel α t.val (x - y) * Real.exp (κ * |y|) :=
          MeasureTheory.integral_const_mul C _
      _ ≤ C * (2 * Real.exp (κ ^ 2 * α * t.val / 2) * Real.exp (κ * |x|)) :=
          mul_le_mul_of_nonneg_left (integral_lineHeatKernel_mul_exp_abs_le hα htpos hκ x) hC
      _ ≤ 2 * C * Real.exp (κ ^ 2 * α * max T 0 / 2) * Real.exp (κ * |x|) := by
          have hexp : Real.exp (κ ^ 2 * α * t.val / 2) ≤ Real.exp (κ ^ 2 * α * max T 0 / 2) :=
            Real.exp_le_exp.mpr (by
              have htT : t.val ≤ max T 0 := t.property.2.trans (le_max_left T 0)
              have hka : 0 ≤ κ ^ 2 * α := by positivity
              nlinarith)
          have hnn : 0 ≤ 2 * C * Real.exp (κ * |x|) := by positivity
          nlinarith

end HeatKernelAlgebra


/-! ### 3. Space-Time $L^2$ Heat-Kernel Increment Energy Bounds -/

section HeatKernelIncrements

/-- Spatial $L^2$ heat-kernel increment energy bound for `lineHeatKernel α`:
$\int_0^t \int_{\mathbb{R}} (G_\alpha(t - s, x - z) - G_\alpha(t - s, y - z))^2\,dz\,ds \le
\frac{9}{2\alpha\sqrt{2\pi}} |x - y|$. -/
theorem integral_lineHeatKernel_spatial_inc_le {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (x y : ℝ) :
    (∫ s in Ioc 0 t, ∫ z : ℝ,
        (lineHeatKernel α (t - s) (x - z) - lineHeatKernel α (t - s) (y - z)) ^ 2) ≤
      (9 / (2 * α * √(2 * Real.pi))) * |x - y| := by
  have hscale : (∫ s in Ioc 0 t, ∫ z : ℝ,
      (lineHeatKernel α (t - s) (x - z) - lineHeatKernel α (t - s) (y - z)) ^ 2) =
      (2 / α) * sheSpatialIncrementEnergy (α * t / 2) x y := by
    rw [sheSpatialIncrementEnergy_def]
    have hcongr : (∫ s in Ioc 0 t, ∫ z : ℝ,
        (lineHeatKernel α (t - s) (x - z) - lineHeatKernel α (t - s) (y - z)) ^ 2) =
        ∫ s in Ioc 0 t, ∫ z : ℝ,
          (TauCeti.heatKernel (α * t / 2 - (α / 2) * s) (x - z) -
            TauCeti.heatKernel (α * t / 2 - (α / 2) * s) (y - z)) ^ 2 := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hts : 0 < t - s := sub_pos.mpr hs.2
      congr 1 with z
      rw [lineHeatKernel_eq_tauCeti_heatKernel hα hts,
        lineHeatKernel_eq_tauCeti_heatKernel hα hts,
        show α * (t - s) / 2 = α * t / 2 - α / 2 * s by ring]
    rw [hcongr, ← intervalIntegral.integral_of_le ht,
      ← intervalIntegral.integral_of_le (by positivity : 0 ≤ α * t / 2)]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ ∫ z : ℝ,
        (TauCeti.heatKernel (α * t / 2 - u) (x - z) -
          TauCeti.heatKernel (α * t / 2 - u) (y - z)) ^ 2)
      (a := 0) (b := t) (c := α / 2) (by positivity)
    rw [mul_zero, show α / 2 * t = α * t / 2 by ring, inv_div, smul_eq_mul] at hcomp
    exact hcomp
  rw [hscale]
  calc (2 / α) * sheSpatialIncrementEnergy (α * t / 2) x y
      ≤ (2 / α) * ((9 / (4 * √(2 * Real.pi))) * |x - y|) :=
        mul_le_mul_of_nonneg_left (sheSpatialIncrementEnergy_le (by positivity) x y) (by positivity)
    _ = (9 / (2 * α * √(2 * Real.pi))) * |x - y| := by ring

/-- Temporal $L^2$ heat-kernel increment energy bound for `lineHeatKernel α`: for $0 \le s \le t$,
$\int_0^s \int (G_\alpha(t - r, x - z) - G_\alpha(s - r, x - z))^2\,dz\,dr +
\int_s^t \int G_\alpha(t - r, x - z)^2\,dz\,dr \le
\frac{\sqrt{2}}{\sqrt{\pi\alpha}}\sqrt{t - s}$. -/
theorem integral_lineHeatKernel_temporal_inc_le {α s t : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hst : s ≤ t)
    (x : ℝ) :
    (∫ r in Ioc 0 s, ∫ z : ℝ,
        (lineHeatKernel α (t - r) (x - z) - lineHeatKernel α (s - r) (x - z)) ^ 2) +
      (∫ r in Ioc s t, ∫ z : ℝ, lineHeatKernel α (t - r) (x - z) ^ 2) ≤
      (√2 / √(Real.pi * α)) * √(t - s) := by
  have h1 : (∫ r in Ioc 0 s, ∫ z : ℝ,
      (lineHeatKernel α (t - r) (x - z) - lineHeatKernel α (s - r) (x - z)) ^ 2) =
      (2 / α) * ∫ u in Ioc 0 (α * s / 2), ∫ z : ℝ,
        (TauCeti.heatKernel (α * t / 2 - u) (x - z) -
          TauCeti.heatKernel (α * s / 2 - u) (x - z)) ^ 2 := by
    have hcongr : (∫ r in Ioc 0 s, ∫ z : ℝ,
        (lineHeatKernel α (t - r) (x - z) - lineHeatKernel α (s - r) (x - z)) ^ 2) =
        ∫ r in Ioc 0 s, ∫ z : ℝ,
          (TauCeti.heatKernel (α * t / 2 - (α / 2) * r) (x - z) -
            TauCeti.heatKernel (α * s / 2 - (α / 2) * r) (x - z)) ^ 2 := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hsr : 0 < s - r := sub_pos.mpr hr.2
      have htr : 0 < t - r := hsr.trans_le (sub_le_sub_right hst r)
      congr 1 with z
      rw [lineHeatKernel_eq_tauCeti_heatKernel hα htr,
        lineHeatKernel_eq_tauCeti_heatKernel hα hsr,
        show α * (t - r) / 2 = α * t / 2 - α / 2 * r by ring,
        show α * (s - r) / 2 = α * s / 2 - α / 2 * r by ring]
    rw [hcongr, ← intervalIntegral.integral_of_le hs,
      ← intervalIntegral.integral_of_le (by positivity : 0 ≤ α * s / 2)]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ ∫ z : ℝ,
        (TauCeti.heatKernel (α * t / 2 - u) (x - z) -
          TauCeti.heatKernel (α * s / 2 - u) (x - z)) ^ 2)
      (a := 0) (b := s) (c := α / 2) (by positivity)
    rw [mul_zero, show α / 2 * s = α * s / 2 by ring, inv_div, smul_eq_mul] at hcomp
    exact hcomp
  have h2 : (∫ r in Ioc s t, ∫ z : ℝ, lineHeatKernel α (t - r) (x - z) ^ 2) =
      (2 / α) * ∫ u in Ioc (α * s / 2) (α * t / 2), ∫ z : ℝ,
        TauCeti.heatKernel (α * t / 2 - u) (x - z) ^ 2 := by
    have hcongr : (∫ r in Ioc s t, ∫ z : ℝ, lineHeatKernel α (t - r) (x - z) ^ 2) =
        ∫ r in Ioc s t, ∫ z : ℝ,
          TauCeti.heatKernel (α * t / 2 - (α / 2) * r) (x - z) ^ 2 := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have htr : 0 < t - r := sub_pos.mpr hr.2
      congr 1 with z
      rw [lineHeatKernel_eq_tauCeti_heatKernel hα htr,
        show α * (t - r) / 2 = α * t / 2 - α / 2 * r by ring]
    rw [hcongr, ← intervalIntegral.integral_of_le hst,
      ← intervalIntegral.integral_of_le (by nlinarith : α * s / 2 ≤ α * t / 2)]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ ∫ z : ℝ, TauCeti.heatKernel (α * t / 2 - u) (x - z) ^ 2)
      (a := s) (b := t) (c := α / 2) (by positivity)
    rw [show α / 2 * s = α * s / 2 by ring, show α / 2 * t = α * t / 2 by ring,
      inv_div, smul_eq_mul] at hcomp
    exact hcomp
  rw [h1, h2, ← mul_add, ← sheTemporalIncrementEnergy_def]
  have hle := sheTemporalIncrementEnergy_le (s := α * s / 2) (t := α * t / 2)
    (by positivity) (by nlinarith) x
  calc (2 / α) * sheTemporalIncrementEnergy (α * s / 2) (α * t / 2) x
      ≤ (2 / α) * (√(α * t / 2 - α * s / 2) / √Real.pi) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (√2 / √(Real.pi * α)) * √(t - s) := by
        rw [show α * t / 2 - α * s / 2 = (α / 2) * (t - s) by ring,
          Real.sqrt_mul (by positivity : 0 ≤ α / 2), Real.sqrt_div hα.le,
          Real.sqrt_mul Real.pi_pos.le]
        have hsqa : √α ^ 2 = α := Real.sq_sqrt hα.le
        have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have ha_ne : √α ≠ 0 := by positivity
        have h2_ne : √2 ≠ 0 := by positivity
        have hp_ne : √Real.pi ≠ 0 := by positivity
        field_simp [ha_ne, h2_ne, hp_ne, hα.ne']
        rw [hsqa, hsq2]; ring

/-- Exact time-space $L^2$ norm of `lineHeatKernel α` over $(0, t] \times \mathbb{R}$:
$\int_0^t \int_{\mathbb{R}} G_\alpha(t - s, x - y)^2\,dy\,ds = \sqrt{t / (\pi\alpha)}$. -/
theorem integral_Ioc_lineHeatKernel_sq {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (x : ℝ) :
    (∫ s in Ioc 0 t, ∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2) =
      √t / √(Real.pi * α) := by
  have hcongr : ∫ s in Ioc 0 t, ∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 =
      (2 * √(Real.pi * α))⁻¹ * ∫ s in Ioo 0 t, (√(t - s))⁻¹ := by
    rw [integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [integral_lineHeatKernel_sq hα (sub_pos.mpr hs.2) x,
      Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α), mul_inv, mul_inv]; ring
  rw [hcongr, integral_Ioo_inv_sqrt_sub ht]
  have hne : √(Real.pi * α) ≠ 0 := by positivity
  field_simp [hne]

/-- Pointwise Lipschitz bound for the heat kernel when time is bounded below by $r_0 > 0$:
$|G_\alpha(r_1, u_1) - G_\alpha(r_2, u_2)| \le C(\alpha, r_0) (|r_1 - r_2| + |u_1 - u_2|)$ for
$r_1, r_2 \ge r_0$. -/
theorem abs_lineHeatKernel_sub_le_of_ge {α r₀ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) :
    ∃ L ≥ (0 : ℝ), ∀ r₁ r₂ u₁ u₂ : ℝ, r₀ ≤ r₁ → r₀ ≤ r₂ →
      |lineHeatKernel α r₁ u₁ - lineHeatKernel α r₂ u₂| ≤ L * (|r₁ - r₂| + |u₁ - u₂|) := by
  have hye : ∀ y : ℝ, 0 ≤ y → y * Real.exp (-y) ≤ 1 := fun y hy ↦ by
    have h1 : y + 1 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    rw [Real.exp_neg]
    calc y * (Real.exp y)⁻¹ ≤ (Real.exp y) * (Real.exp y)⁻¹ := by
          gcongr; linarith
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos y).ne'
  let c₀ : ℝ := (2 * Real.pi * α * r₀) ^ (-(1 / 2 : ℝ))
  let L₁ : ℝ := c₀ * (3 / (2 * r₀))
  let L₂ : ℝ := c₀ * (1 / √(α * r₀))
  refine ⟨max L₁ L₂, le_trans (by positivity : (0 : ℝ) ≤ L₁) (le_max_left _ _),
    fun r₁ r₂ u₁ u₂ hr₁ hr₂ ↦ ?_⟩
  have htime : |lineHeatKernel α r₁ u₁ - lineHeatKernel α r₂ u₁| ≤ L₁ * |r₁ - r₂| := by
    let g : ℝ → ℝ := fun r ↦ (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(u₁ ^ 2) / (2 * α * r))
    have hg_eq : ∀ r ≥ r₀, lineHeatKernel α r u₁ = g r := fun r hr ↦
      lineHeatKernel_of_pos hα (hr₀.trans_le hr) u₁
    have hg_deriv : ∀ r ≥ r₀, HasDerivAt g
        (g r * (u₁ ^ 2 / (2 * α * r ^ 2) - 1 / (2 * r))) r := fun r hr ↦ by
      have hrpos : 0 < r := hr₀.trans_le hr
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)))
          (-(1 / 2 : ℝ) * (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ) - 1) * (2 * Real.pi * α)) r :=
        (((hasDerivAt_id r).const_mul (2 * Real.pi * α)).rpow_const
          (p := -(1 / 2 : ℝ)) (Or.inl (by dsimp only [id]; positivity))).congr_deriv
            (by dsimp only [id]; ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(u₁ ^ 2) / (2 * α * s)))
          (Real.exp (-(u₁ ^ 2) / (2 * α * r)) * (u₁ ^ 2 / (2 * α * r ^ 2))) r := by
        have hq : HasDerivAt (fun s : ℝ ↦ -(u₁ ^ 2) / (2 * α * s))
            (u₁ ^ 2 / (2 * α * r ^ 2)) r := by
          have := ((hasDerivAt_id r).const_mul (2 * α)).inv (by dsimp only [id]; positivity)
          have h := this.const_mul (-(u₁ ^ 2))
          refine h.congr_deriv ?_
          dsimp only [id]
          have hne : α * r ≠ 0 := by positivity
          field_simp [hne]
        simpa [mul_comm] using hq.exp
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [g]
      have hpow : (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ) - 1) =
          (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * α * r)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one]
      rw [hpow]
      have hne1 : 2 * Real.pi * α * r ≠ 0 := by positivity
      have hne2 : r ≠ 0 := hrpos.ne'
      field_simp [hne1, hne2]; ring
    have hg_bd : ∀ r ≥ r₀, |g r * (u₁ ^ 2 / (2 * α * r ^ 2) - 1 / (2 * r))| ≤ L₁ := fun r hr ↦ by
      have hrpos : 0 < r := hr₀.trans_le hr
      have hc_le : (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ)) ≤ c₀ := by
        dsimp only [c₀]
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left hr (by positivity)) (by norm_num))
      have hy : 0 ≤ u₁ ^ 2 / (2 * α * r) := by positivity
      have he1 : (u₁ ^ 2 / (2 * α * r)) * Real.exp (-(u₁ ^ 2) / (2 * α * r)) ≤ 1 := by
        rw [show -(u₁ ^ 2) / (2 * α * r) = -(u₁ ^ 2 / (2 * α * r)) by ring]
        exact hye _ hy
      have he2 : Real.exp (-(u₁ ^ 2) / (2 * α * r)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      have hterm : |g r * (u₁ ^ 2 / (2 * α * r ^ 2) - 1 / (2 * r))| ≤
          c₀ * (1 / r + 1 / (2 * r)) := by
        dsimp only [g]
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
          abs_of_pos (Real.exp_pos _), mul_assoc]
        refine mul_le_mul hc_le ?_ (by positivity) (by positivity)
        calc Real.exp (-(u₁ ^ 2) / (2 * α * r)) * |u₁ ^ 2 / (2 * α * r ^ 2) - 1 / (2 * r)|
            ≤ Real.exp (-(u₁ ^ 2) / (2 * α * r)) * (u₁ ^ 2 / (2 * α * r ^ 2) + 1 / (2 * r)) := by
              refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Real.exp_pos _).le
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ = ((u₁ ^ 2 / (2 * α * r)) * Real.exp (-(u₁ ^ 2) / (2 * α * r))) / r +
                Real.exp (-(u₁ ^ 2) / (2 * α * r)) * (1 / (2 * r)) := by ring
          _ ≤ 1 / r + 1 * (1 / (2 * r)) := add_le_add
                (div_le_div_of_nonneg_right he1 hrpos.le)
                (mul_le_mul_of_nonneg_right he2 (by positivity))
          _ = 1 / r + 1 / (2 * r) := by ring
      refine hterm.trans ?_
      dsimp only [L₁]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show 1 / r + 1 / (2 * r) = 3 / (2 * r) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    rw [hg_eq r₁ hr₁, hg_eq r₂ hr₂]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun r ↦ g r * (u₁ ^ 2 / (2 * α * r ^ 2) - 1 / (2 * r)))
      (s := Ici r₀) (C := L₁) (fun r hr ↦ (hg_deriv r hr).hasDerivWithinAt)
      (fun r hr ↦ by simpa [Real.norm_eq_abs] using hg_bd r hr) (convex_Ici r₀) hr₂ hr₁
    simpa [Real.norm_eq_abs] using hmvt
  have hspace : |lineHeatKernel α r₂ u₁ - lineHeatKernel α r₂ u₂| ≤ L₂ * |u₁ - u₂| := by
    have hr₂_pos : 0 < r₂ := hr₀.trans_le hr₂
    let h : ℝ → ℝ := fun u ↦ (2 * Real.pi * α * r₂) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(u ^ 2) / (2 * α * r₂))
    have hh_eq : ∀ u, lineHeatKernel α r₂ u = h u := fun u ↦ lineHeatKernel_of_pos hα hr₂_pos u
    have hh_deriv : ∀ u, HasDerivAt h (h u * (-(u / (α * r₂)))) u := fun u ↦ by
      have hq : HasDerivAt (fun v : ℝ ↦ -(v ^ 2) / (2 * α * r₂)) (-(u / (α * r₂))) u := by
        have := ((hasDerivAt_pow 2 u).neg).div_const (2 * α * r₂)
        refine this.congr_deriv ?_
        have hne : α * r₂ ≠ 0 := by positivity
        field_simp [hne]; ring
      simpa [h, mul_assoc] using hq.exp.const_mul ((2 * Real.pi * α * r₂) ^ (-(1 / 2 : ℝ)))
    have hh_bd : ∀ u, |h u * (-(u / (α * r₂)))| ≤ L₂ := fun u ↦ by
      have hc_le : (2 * Real.pi * α * r₂) ^ (-(1 / 2 : ℝ)) ≤ c₀ := by
        dsimp only [c₀]
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left hr₂ (by positivity)) (by norm_num))
      dsimp only [h, L₂]
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_pos (Real.exp_pos _), abs_neg, abs_div, abs_of_pos (mul_pos hα hr₂_pos), mul_assoc]
      refine mul_le_mul hc_le ?_ (by positivity) (by positivity)
      have ht_bd : |u| / √(α * r₂) * Real.exp (-(u ^ 2) / (2 * α * r₂)) ≤ 1 := by
        have hsq1 : u ^ 2 / (α * r₂) ≤ Real.exp (u ^ 2 / (α * r₂)) := by
          linarith [Real.add_one_le_exp (u ^ 2 / (α * r₂))]
        have hsq_pos : (|u| / √(α * r₂)) ^ 2 = u ^ 2 / (α * r₂) := by
          rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
        have hexp_sq : (Real.exp (u ^ 2 / (2 * α * r₂))) ^ 2 = Real.exp (u ^ 2 / (α * r₂)) := by
          rw [← exp_natCast_mul]; congr 1; ring
        have hle_exp : |u| / √(α * r₂) ≤ Real.exp (u ^ 2 / (2 * α * r₂)) :=
          le_of_sq_le_sq (by rw [hsq_pos, hexp_sq]; exact hsq1) (Real.exp_pos _).le
        rw [show -(u ^ 2) / (2 * α * r₂) = -(u ^ 2 / (2 * α * r₂)) by ring, Real.exp_neg]
        calc |u| / √(α * r₂) * (Real.exp (u ^ 2 / (2 * α * r₂)))⁻¹
            ≤ Real.exp (u ^ 2 / (2 * α * r₂)) * (Real.exp (u ^ 2 / (2 * α * r₂)))⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
      have hfactor : Real.exp (-(u ^ 2) / (2 * α * r₂)) * (|u| / (α * r₂)) =
          (1 / √(α * r₂)) * (|u| / √(α * r₂) * Real.exp (-(u ^ 2) / (2 * α * r₂))) := by
        have hsqa : √(α * r₂) ^ 2 = α * r₂ := Real.sq_sqrt (by positivity)
        have ha_ne : √(α * r₂) ≠ 0 := by positivity
        field_simp [ha_ne]
        rw [hsqa]; ring
      rw [hfactor]
      calc (1 / √(α * r₂)) * (|u| / √(α * r₂) * Real.exp (-(u ^ 2) / (2 * α * r₂)))
          ≤ (1 / √(α * r₂)) * 1 := mul_le_mul_of_nonneg_left ht_bd (by positivity)
        _ = 1 / √(α * r₂) := mul_one _
        _ ≤ 1 / √(α * r₀) := div_le_div_of_nonneg_left zero_le_one (by positivity)
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr₂ hα.le))
    rw [hh_eq u₁, hh_eq u₂]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := fun u ↦ h u * (-(u / (α * r₂))))
      (s := univ) (C := L₂) (fun u _ ↦ (hh_deriv u).hasDerivWithinAt)
      (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hh_bd u) convex_univ (mem_univ u₂) (mem_univ u₁)
    simpa [Real.norm_eq_abs] using hmvt
  calc |lineHeatKernel α r₁ u₁ - lineHeatKernel α r₂ u₂|
      ≤ |lineHeatKernel α r₁ u₁ - lineHeatKernel α r₂ u₁| +
          |lineHeatKernel α r₂ u₁ - lineHeatKernel α r₂ u₂| := abs_sub_le _ _ _
    _ ≤ L₁ * |r₁ - r₂| + L₂ * |u₁ - u₂| := add_le_add htime hspace
    _ ≤ max L₁ L₂ * |r₁ - r₂| + max L₁ L₂ * |u₁ - u₂| :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = max L₁ L₂ * (|r₁ - r₂| + |u₁ - u₂|) := by ring

end HeatKernelIncrements

/-! ### 4. Duhamel Heat Equation and Narrow-Wedge Initial Trace -/

section HeatEquationAndTrace

/-- Duhamel heat equation for $C_c^\infty(\mathbb{R})$ test functions:
$(P_t^\alpha \varphi)(x) - \varphi(x) = \frac{\alpha}{2} \int_0^t (P_s^\alpha \varphi'')(x)\,ds$. -/
theorem lineHeatPropagator_sub_eq_integral {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (x : ℝ) :
    lineHeatPropagator α t φ x - φ x =
      (α / 2) * ∫ s in (0 : ℝ)..t, lineHeatPropagator α s (deriv (deriv φ)) x := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hduh := TauCeti.heatKernel_convolution_sub_eq_integral hφ2 hsupp
    (by positivity : 0 < α * t / 2) x
  have hlap : (Δ φ : ℝ → ℝ) = deriv (deriv φ) := by
    ext y; rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
  have hconv_eq : ∀ {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ),
      (TauCeti.heatKernel (α * r / 2) ⋆ g) x = lineHeatPropagator α r g x := fun {r} hr g ↦ by
    rw [convolution_def, lineHeatPropagator_def]
    have hsub := integral_sub_left_eq_self (fun y : ℝ ↦ lineHeatKernel α r (x - y) * g y) volume x
    rw [← hsub]
    congr 1 with y
    rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel,
      lineHeatKernel_eq_tauCeti_heatKernel hα hr y]
  rw [hconv_eq ht φ, hlap] at hduh
  rw [hduh]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ ↦ (TauCeti.heatKernel u ⋆ deriv (deriv φ)) x)
    (a := 0) (b := t) (c := α / 2) (by positivity)
  rw [mul_zero, show α / 2 * t = α * t / 2 by ring, inv_div, smul_eq_mul] at hcomp
  have hcongr : ∫ s in (0 : ℝ)..t, lineHeatPropagator α s (deriv (deriv φ)) x =
      ∫ s in (0 : ℝ)..t, (TauCeti.heatKernel ((α / 2) * s) ⋆ deriv (deriv φ)) x := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le ht.le] at hs
    rw [show α / 2 * s = α * s / 2 by ring, hconv_eq hs.1]
  rw [hcongr, hcomp, ← mul_assoc, show α / 2 * (2 / α) = 1 by field_simp [hα.ne'], one_mul]

/-- Narrow-wedge initial trace for the deterministic heat kernel:
$\int_{\mathbb{R}} G_\alpha(t, x) \varphi(x)\,dx \to \varphi(0)$ as $t \downarrow 0^+$. -/
theorem tendsto_lineHeatKernel_pairing_zero {α : ℝ} (hα : 0 < α) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ lineSpatialPairing (lineHeatKernel α t) φ) (𝓝[>] 0) (𝓝 (φ 0)) := by
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hsupp
  have hlim : Tendsto (fun t : ℝ ↦ ∫ u : ℝ, lineHeatKernel 1 1 u * φ (-(√(α * t) * u)))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, lineHeatKernel 1 1 u * φ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ lineHeatKernel 1 1 u * M)
      ?_ ?_ ((integrable_lineHeatKernel one_pos one_pos).mul_const M) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      have hc : Continuous (fun u : ℝ ↦ lineHeatKernel 1 1 u * φ (-(√(α * t) * u))) :=
        ((by fun_prop : Continuous fun u : ℝ ↦ (2 * Real.pi * 1 * 1) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(u ^ 2) / (2 * 1 * 1))).congr fun u ↦
            (lineHeatKernel_of_pos one_pos one_pos u).symm).mul (hφ.comp (by fun_prop))
      exact hc.aestronglyMeasurable
    · refine Eventually.of_forall fun t ↦ .of_forall fun u ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM _)
        (lineHeatKernel_nonneg _ _ _)
    · refine .of_forall fun u ↦ ?_
      have ht0 : Tendsto (fun t : ℝ ↦ -(√(α * t) * u)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ -(√(α * t) * u)) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul (hφ.continuousAt.tendsto.comp ht0)
  rw [MeasureTheory.integral_mul_const, integral_lineHeatKernel one_pos one_pos, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hp := lineHeatPropagator_eq_integral_std hα ht φ 0
  rw [lineHeatPropagator_def] at hp
  rw [lineSpatialPairing_def]
  simp only [zero_sub] at hp
  rw [← hp]
  congr 1 with y; rw [lineHeatKernel_neg]

end HeatEquationAndTrace


end ProbabilityTheory
