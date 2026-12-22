module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Hyperbolic Fourier Transform and Inverse Mellin Moments of $(\pi/4)/\sin(\pi w/4)$

This module establishes the closed-form inverse Mellin transforms used by the rational-weight
approximate functional equation (`RationalAfe`):
1. `integral_exp_div_cosh_pi`: $\int_{-\infty}^\infty \frac{e^{ixy}}{\cosh(\pi y)}\,dy =
   \frac{1}{\cosh(x/2)}$.
2. `mellinSin4_moment0`, `mellinSin4_moment1`, `mellinSin4_moment2`: closed-form moments
   $\frac{1}{2\pi}\int_{-\infty}^\infty (1 + iv)^k u^{1+iv} \frac{\pi/4}{\sin(\pi(1+iv)/4)}\,dv$
   for $k = 0, 1, 2$ in terms of $p(u) = (1 + u^{-4})^{-1}$.
3. Elementary exponential moment integrals $\int_{\mathbb{R}} |v|^k e^{-a|v|}\,dv$ and tail
   integrals $\int_V^\infty v^k e^{-av}\,dv$ for $k = 0, 1, 2$.
-/

@[expose] public section
open scoped Pointwise

open Complex Real Filter Topology MeasureTheory

namespace Nat.ExplicitPrimeAbundancy

/-- The Mellin kernel $(\pi/4)/\sin(\pi w/4)$ of the degree-4 rational approximate functional
equation. -/
noncomputable def mellinKernel4 (w : ℂ) : ℂ :=
  ((Real.pi / 4 : ℝ) : ℂ) / Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * w)

/-- Explicit formula for `mellinKernel4`. -/
theorem mellinKernel4_def (w : ℂ) :
    mellinKernel4 w =
      ((Real.pi / 4 : ℝ) : ℂ) / Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * w) := rfl

/-- The degree-4 logistic weight $p(x) = (1 + e^{-4x})^{-1}$. -/
noncomputable def logisticWeight4 (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-4 * x))

/-- Explicit formula for `logisticWeight4`. -/
theorem logisticWeight4_def (x : ℝ) :
    logisticWeight4 x = 1 / (1 + Real.exp (-4 * x)) := rfl

@[simp]
theorem logisticWeight4_zero : logisticWeight4 0 = 1 / 2 := by
  rw [logisticWeight4_def]
  norm_num

/-- Exact modulus squared of `Complex.sin (x + y * I)` for real `x, y`. -/
theorem norm_sin_ofReal_add_mul_I_sq (x y : ℝ) :
    ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = Real.sin x ^ 2 + Real.sinh y ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.cosh_sq y
  nlinarith

/-- Exact modulus squared of `Complex.cosh (x + y * I)` for real `x, y`. -/
theorem norm_cosh_ofReal_add_mul_I_sq (x y : ℝ) :
    ‖Complex.cosh ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = Real.sinh x ^ 2 + Real.cos y ^ 2 := by
  have h : Complex.cosh ((x : ℂ) + (y : ℂ) * I) =
      ((Real.cosh x * Real.cos y : ℝ) : ℂ) + ((Real.sinh x * Real.sin y : ℝ) : ℂ) * I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]
    push_cast; ring
  rw [h, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  have h1 := Real.sin_sq_add_cos_sq y
  have h2 := Real.cosh_sq x
  nlinarith

/-- Lower bound `|Real.sinh y| ≤ ‖Complex.sin (x + y * I)‖`. -/
theorem abs_sinh_le_norm_sin (x y : ℝ) :
    |Real.sinh y| ≤ ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ := by
  have h := norm_sin_ofReal_add_mul_I_sq x y
  have hsq : |Real.sinh y| ^ 2 ≤ ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    rw [sq_abs, h]; nlinarith [sq_nonneg (Real.sin x)]
  nlinarith [abs_nonneg (Real.sinh y), norm_nonneg (Complex.sin ((x : ℂ) + (y : ℂ) * I))]

/-- Lower bound `|Real.sinh x| ≤ ‖Complex.cosh (x + y * I)‖`. -/
theorem abs_sinh_le_norm_cosh (x y : ℝ) :
    |Real.sinh x| ≤ ‖Complex.cosh ((x : ℂ) + (y : ℂ) * I)‖ := by
  have h := norm_cosh_ofReal_add_mul_I_sq x y
  have hsq : |Real.sinh x| ^ 2 ≤ ‖Complex.cosh ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    rw [sq_abs, h]; nlinarith [sq_nonneg (Real.cos y)]
  nlinarith [abs_nonneg (Real.sinh x), norm_nonneg (Complex.cosh ((x : ℂ) + (y : ℂ) * I))]

/-- Exponential lower bound on `|sin(π(1 + i v)/4)|` for all `v : ℝ`. -/
theorem exp_div_two_sqrt_two_le_norm_sin_pi_div_four (v : ℝ) :
    Real.exp (Real.pi * |v| / 4) / (2 * Real.sqrt 2) ≤
      ‖Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * (1 + (v : ℂ) * I))‖ := by
  have harg : ((Real.pi / 4 : ℝ) : ℂ) * (1 + (v : ℂ) * I) =
      ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * v / 4 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg]
  set z : ℂ := ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * v / 4 : ℝ) : ℂ) * I
  have hsq := norm_sin_ofReal_add_mul_I_sq (Real.pi / 4) (Real.pi * v / 4)
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hcosh : Real.exp (Real.pi * |v| / 4) / 2 ≤ Real.cosh (Real.pi * v / 4) := by
    rw [Real.cosh_eq]
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
      linarith [Real.exp_pos (-(Real.pi * v / 4))]
    · rw [abs_of_nonpos hv]
      have hneg : -(Real.pi * v / 4) = Real.pi * (-v) / 4 := by ring
      rw [hneg]
      linarith [Real.exp_pos (Real.pi * v / 4)]
  have hcsq : Real.cosh (Real.pi * v / 4) ^ 2 / 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    have hc2 := Real.cosh_sq (Real.pi * v / 4)
    nlinarith [sq_nonneg (Real.sinh (Real.pi * v / 4))]
  have hlhs_sq : (Real.exp (Real.pi * |v| / 4) / (2 * Real.sqrt 2)) ^ 2 ≤
      ‖Complex.sin z‖ ^ 2 := by
    have h1 : (Real.exp (Real.pi * |v| / 4) / (2 * Real.sqrt 2)) ^ 2 =
        (Real.exp (Real.pi * |v| / 4) / 2) ^ 2 / 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_pow]
      ring
    rw [h1]
    have h2 : (Real.exp (Real.pi * |v| / 4) / 2) ^ 2 ≤ Real.cosh (Real.pi * v / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcosh 2
    linarith
  nlinarith [norm_nonneg (Complex.sin z),
    show (0 : ℝ) ≤ Real.exp (Real.pi * |v| / 4) / (2 * Real.sqrt 2) by positivity]

/-- Exponential upper bound on `‖mellinKernel4 (1 + v * I)‖`. -/
theorem norm_mellinKernel4_le (v : ℝ) :
    ‖mellinKernel4 (1 + (v : ℂ) * I)‖ ≤
      (Real.pi * Real.sqrt 2 / 2) * Real.exp (-(Real.pi * |v| / 4)) := by
  rw [mellinKernel4_def, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
  have hden := exp_div_two_sqrt_two_le_norm_sin_pi_div_four v
  have hpos : 0 < Real.exp (Real.pi * |v| / 4) / (2 * Real.sqrt 2) := by positivity
  calc (Real.pi / 4) / ‖Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * (1 + (v : ℂ) * I))‖
      ≤ (Real.pi / 4) / (Real.exp (Real.pi * |v| / 4) / (2 * Real.sqrt 2)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hden
    _ = (Real.pi * Real.sqrt 2 / 2) * Real.exp (-(Real.pi * |v| / 4)) := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos _).ne']
        ring

/-- Exponential integral $\int_V^\infty e^{-a v}\,dv = e^{-a V} / a$ for $a > 0$. -/
theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) (V : ℝ) :
    (∫ v in Set.Ioi V, Real.exp (-a * v)) = Real.exp (-a * V) / a := by
  have hd : ∀ v ∈ Set.Ici V,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x) / a) (Real.exp (-a * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) v := by
      simpa using (hasDerivAt_id v).const_mul (-a)
    have h2 := h1.exp.neg.div_const a
    refine h2.congr_deriv ?_
    field_simp [ha.ne']
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-a * x) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -a * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have h2 := (Real.tendsto_exp_atBot.comp h1).neg.div_const a
    simpa [Function.comp_def] using h2
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun v _ ↦ (Real.exp_pos _).le) htend
  simpa [neg_div, sub_neg_eq_add] using h

private lemma tendsto_pow_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-a * x)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Tendsto.const_mul_atTop ha tendsto_id)
  have h2 : Tendsto (fun x : ℝ ↦ (a * x) ^ k * Real.exp (-(a * x)) / a ^ k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h1.div_const (a ^ k)
  refine h2.congr fun x ↦ ?_
  have : -(a * x) = -a * x := by ring
  rw [this, mul_pow]
  field_simp [pow_ne_zero k ha.ne']

/-- Exponential tail integral $\int_V^\infty v e^{-a v}\,dv = e^{-a V}(a V + 1) / a^2$ for
$a > 0, V \ge 0$. -/
theorem integral_Ioi_mul_exp_neg_mul {a V : ℝ} (ha : 0 < a) (hV : 0 ≤ V) :
    (∫ v in Set.Ioi V, v * Real.exp (-a * v)) = Real.exp (-a * V) * (a * V + 1) / a ^ 2 := by
  have hd : ∀ v ∈ Set.Ici V,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x) * (a * x + 1) / a ^ 2)
        (v * Real.exp (-a * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) v := by
      simpa using (hasDerivAt_id v).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ ↦ a * x + 1) a v := by
      simpa using ((hasDerivAt_id v).const_mul a).add_const 1
    have h3 := (h1.exp.neg.mul h2).div_const (a ^ 2)
    refine h3.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp [ha.ne']; ring
  have htend :
      Tendsto (fun x : ℝ ↦ -Real.exp (-a * x) * (a * x + 1) / a ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_pow_mul_exp_neg_mul ha 1
    have h0 := tendsto_pow_mul_exp_neg_mul ha 0
    have hcomb : Tendsto (fun x : ℝ ↦
        (-a * (x ^ 1 * Real.exp (-a * x)) - x ^ 0 * Real.exp (-a * x)) / a ^ 2)
        atTop (𝓝 0) := by
      simpa using ((h1.const_mul (-a)).sub h0).div_const (a ^ 2)
    refine hcomb.congr fun x ↦ by ring
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun v hv ↦ mul_nonneg (hV.trans hv.le) (Real.exp_pos _).le) htend
  simpa [neg_mul, neg_div, sub_neg_eq_add] using h

/-- Exponential tail integral $\int_V^\infty v^2 e^{-a v}\,dv = e^{-a V}(a^2 V^2 + 2 a V + 2)/a^3$
for $a > 0$. -/
theorem integral_Ioi_sq_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (V : ℝ) :
    (∫ v in Set.Ioi V, v ^ 2 * Real.exp (-a * v)) =
      Real.exp (-a * V) * (a ^ 2 * V ^ 2 + 2 * a * V + 2) / a ^ 3 := by
  have hd : ∀ v ∈ Set.Ici V,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x) * (a ^ 2 * x ^ 2 + 2 * a * x + 2) / a ^ 3)
        (v ^ 2 * Real.exp (-a * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) v := by
      simpa using (hasDerivAt_id v).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ ↦ a ^ 2 * x ^ 2 + 2 * a * x + 2)
        (2 * a ^ 2 * v + 2 * a) v := by
      have hp := (((hasDerivAt_pow 2 v).const_mul (a ^ 2)).add
        ((hasDerivAt_id v).const_mul (2 * a))).add_const 2
      refine hp.congr_deriv ?_; ring
    have h3 := (h1.exp.neg.mul h2).div_const (a ^ 3)
    refine h3.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp [ha.ne']; ring
  have htend : Tendsto
      (fun x : ℝ ↦ -Real.exp (-a * x) * (a ^ 2 * x ^ 2 + 2 * a * x + 2) / a ^ 3)
      atTop (𝓝 0) := by
    have hcomb : Tendsto (fun x : ℝ ↦
        (-(a ^ 2) * (x ^ 2 * Real.exp (-a * x)) + -(2 * a) * (x ^ 1 * Real.exp (-a * x)) +
          -2 * (x ^ 0 * Real.exp (-a * x))) / a ^ 3) atTop (𝓝 0) := by
      simpa using ((((tendsto_pow_mul_exp_neg_mul ha 2).const_mul (-(a ^ 2))).add
        ((tendsto_pow_mul_exp_neg_mul ha 1).const_mul (-(2 * a)))).add
        ((tendsto_pow_mul_exp_neg_mul ha 0).const_mul (-2))).div_const (a ^ 3)
    refine hcomb.congr fun x ↦ by ring
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun v _ ↦ mul_nonneg (sq_nonneg v) (Real.exp_pos _).le) htend
  simpa [neg_mul, neg_div, sub_neg_eq_add] using h

/-- Integrability of `v ↦ |v| ^ k * exp (-a * |v|)` on `ℝ` for `a > 0`. -/
theorem integrable_abs_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun v : ℝ ↦ |v| ^ k * Real.exp (-a * |v|)) volume := by
  have hpos : IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-a * v)) (Set.Ioi 0) volume := by
    have hev : ∀ᶠ v : ℝ in atTop,
        ‖v ^ k * Real.exp (-a * v)‖ ≤ Real.exp (-(a / 2) * v) := by
      have ht := tendsto_pow_mul_exp_neg_mul (by positivity : 0 < a / 2) k
      filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
        Filter.eventually_ge_atTop (0 : ℝ)] with v hv hv0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hv
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsplit : Real.exp (-a * v) = Real.exp (-(a / 2) * v) * Real.exp (-(a / 2) * v) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hv.le
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
    set M' : ℝ := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h1 : IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-a * v)) (Set.Ioc 0 M') volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-a * v)) (Set.Ioi M') volume := by
      refine (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) M').mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact hM v ((le_max_left M 1).trans (Set.mem_Ioi.mp hv).le)
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 M' ∪ Set.Ioi M' :=
      (Set.Ioc_union_Ioi_eq_Ioi hM'.le).symm
    rw [hunion]
    exact h1.union h2
  have hIoi : IntegrableOn (fun v : ℝ ↦ |v| ^ k * Real.exp (-a * |v|)) (Set.Ioi 0) volume := by
    refine hpos.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hv)]
  have hIio : IntegrableOn (fun v : ℝ ↦ |v| ^ k * Real.exp (-a * |v|)) (Set.Iic 0) volume := by
    have hneg := hIoi.comp_neg
    have hset : -(Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by
      ext v; simp
    rw [hset] at hneg
    have hcongr :
        IntegrableOn (fun v : ℝ ↦ |v| ^ k * Real.exp (-a * |v|)) (Set.Iio 0) volume := by
      simpa [abs_neg] using hneg
    have hae : (Set.Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Iic (0 : ℝ) :=
      MeasureTheory.Iio_ae_eq_Iic
    exact hcongr.congr_set_ae hae.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIio.union hIoi

/-- Exact moment integral $\int_0^\infty v^k e^{-a v}\,dv = k! / a^{k+1}$ for $a > 0$. -/
theorem integral_Ioi_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-a * v)) =
      (k.factorial : ℝ) / a ^ (k + 1) := by
  induction k with
  | zero =>
    simpa using integral_Ioi_exp_neg_mul ha 0
  | succ k ih =>
    have hd : ∀ v ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -(x ^ (k + 1) * Real.exp (-a * x)) / a)
          (v ^ (k + 1) * Real.exp (-a * v) -
            ((k + 1 : ℕ) : ℝ) / a * (v ^ k * Real.exp (-a * v))) v := by
      intro v _
      have h1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) v := by
        simpa using (hasDerivAt_id v).const_mul (-a)
      have h2 := ((hasDerivAt_pow (k + 1) v).mul h1.exp).neg.div_const a
      refine h2.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      field_simp [ha.ne']; ring
    have htend :
        Tendsto (fun x : ℝ ↦ -(x ^ (k + 1) * Real.exp (-a * x)) / a) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_mul_exp_neg_mul ha (k + 1)).neg).div_const a
    have hint1 :
        IntegrableOn (fun v : ℝ ↦ v ^ (k + 1) * Real.exp (-a * v)) (Set.Ioi 0) volume := by
      refine (integrable_abs_pow_mul_exp_neg ha (k + 1)).integrableOn.congr_fun
        (fun v hv ↦ by dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hv)]) measurableSet_Ioi
    have hint0 : IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-a * v)) (Set.Ioi 0) volume := by
      refine (integrable_abs_pow_mul_exp_neg ha k).integrableOn.congr_fun
        (fun v hv ↦ by dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hv)]) measurableSet_Ioi
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (hint1.sub (hint0.const_mul (((k + 1 : ℕ) : ℝ) / a))) htend
    rw [zero_pow (Nat.succ_ne_zero k), zero_mul, neg_zero, zero_div, sub_zero,
      integral_sub hint1 (hint0.const_mul _), integral_const_mul, ih] at hftc
    have heq : (∫ v in Set.Ioi (0 : ℝ), v ^ (k + 1) * Real.exp (-a * v)) =
        ((k + 1 : ℕ) : ℝ) / a * ((k.factorial : ℝ) / a ^ (k + 1)) := by linarith
    rw [heq, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [ha.ne']
    ring

/-- Exact symmetric moment integral $\int_{-\infty}^\infty |v|^k e^{-a|v|}\,dv = 2 k! / a^{k+1}$
for $a > 0$. -/
theorem integral_abs_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ v : ℝ, |v| ^ k * Real.exp (-a * |v|)) = 2 * (k.factorial : ℝ) / a ^ (k + 1) := by
  have hint := integrable_abs_pow_mul_exp_neg ha k
  have hsplit : (∫ v : ℝ, |v| ^ k * Real.exp (-a * |v|)) =
      (∫ v in Set.Iic (0 : ℝ), |v| ^ k * Real.exp (-a * |v|)) +
        (∫ v in Set.Ioi (0 : ℝ), |v| ^ k * Real.exp (-a * |v|)) := by
    rw [← MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge h1 h2)
      measurableSet_Ioi hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi,
      MeasureTheory.Measure.restrict_univ]
  have hpos : (∫ v in Set.Ioi (0 : ℝ), |v| ^ k * Real.exp (-a * |v|)) =
      (k.factorial : ℝ) / a ^ (k + 1) := by
    rw [← integral_Ioi_pow_mul_exp_neg ha k]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
      rw [abs_of_pos (Set.mem_Ioi.mp hv)]
  have hneg : (∫ v in Set.Iic (0 : ℝ), |v| ^ k * Real.exp (-a * |v|)) =
      (∫ v in Set.Ioi (0 : ℝ), |v| ^ k * Real.exp (-a * |v|)) := by
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun v : ℝ ↦
        Set.indicator (Set.Ioi (0 : ℝ)) (fun u ↦ |u| ^ k * Real.exp (-a * |u|)) v) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul,
      MeasureTheory.integral_indicator measurableSet_Ioi] at hcomp
    have hind : (fun v : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
          (fun u ↦ |u| ^ k * Real.exp (-a * |u|)) (-v)) =
        Set.indicator (Set.Iio (0 : ℝ)) (fun u ↦ |u| ^ k * Real.exp (-a * |u|)) := by
      ext v
      by_cases hv : v < 0
      · have h1 : -v ∈ Set.Ioi (0 : ℝ) := by simp [hv]
        have h2 : v ∈ Set.Iio (0 : ℝ) := hv
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, abs_neg]
      · have h1 : -v ∉ Set.Ioi (0 : ℝ) := by simp; linarith
        have h2 : v ∉ Set.Iio (0 : ℝ) := hv
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Iio] at hcomp
    exact hcomp
  rw [hsplit, hneg, hpos]
  ring

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have h : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma hasDerivAt_complex_cosh_mul (c w : ℂ) :
    HasDerivAt (fun z : ℂ ↦ Complex.cosh (c * z)) (c * Complex.sinh (c * w)) w := by
  have hfun : (fun z : ℂ ↦ Complex.cosh (c * z)) =
      fun z : ℂ ↦ (Complex.exp (c * z) + Complex.exp (-(c * z))) / 2 := rfl
  rw [hfun]
  have h1 : HasDerivAt (fun z : ℂ ↦ c * z) c w := by
    simpa using (hasDerivAt_id w).const_mul c
  have h2 : HasDerivAt (fun z : ℂ ↦ -(c * z)) (-c) w := h1.neg
  have h3 := (h1.cexp.add h2.cexp).div_const (2 : ℂ)
  refine h3.congr_deriv ?_
  change (Complex.exp (c * w) * c + Complex.exp (-(c * w)) * -c) / 2 =
    c * ((Complex.exp (c * w) - Complex.exp (-(c * w))) / 2)
  ring

private lemma analyticAt_complex_cosh_mul (c w : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ Complex.cosh (c * z)) w := by
  have hfun : (fun z : ℂ ↦ Complex.cosh (c * z)) =
      fun z : ℂ ↦ (Complex.exp (c * z) + Complex.exp (-(c * z))) / 2 := rfl
  rw [hfun]
  exact (((analyticAt_const.mul analyticAt_id).cexp).add
    ((analyticAt_const.mul analyticAt_id).neg.cexp)).div analyticAt_const (by norm_num)

/-- Hyperbolic Fourier transform $\int_{-\infty}^\infty \frac{e^{ixy}}{\cosh(\pi y)}\,dy =
\frac{1}{\cosh(x/2)}$. -/
theorem integral_exp_div_cosh_pi (x : ℝ) :
    (∫ y : ℝ,
        Complex.exp (I * (x : ℂ) * (y : ℂ)) / Complex.cosh ((Real.pi : ℂ) * (y : ℂ))) =
      ((Real.cosh (x / 2))⁻¹ : ℂ) := by
  let f : ℂ → ℂ :=
    fun z ↦ Complex.exp (I * (x : ℂ) * z) / Complex.cosh ((Real.pi : ℂ) * z)
  let U : Set ℂ := {z : ℂ | -(1 / 2 : ℝ) < z.im ∧ z.im < 3 / 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hcosh_ne : ∀ z ∈ U, z ≠ I / 2 → Complex.cosh ((Real.pi : ℂ) * z) ≠ 0 := by
    intro z hz hne h0
    have hsq := norm_cosh_ofReal_add_mul_I_sq (Real.pi * z.re) (Real.pi * z.im)
    have hz_eq : ((Real.pi : ℂ) * z) =
        ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [← hz_eq, h0, norm_zero, zero_pow (by norm_num)] at hsq
    have hsh : Real.sinh (Real.pi * z.re) = 0 := by
      nlinarith [sq_nonneg (Real.cos (Real.pi * z.im))]
    have hcs : Real.cos (Real.pi * z.im) = 0 := by
      nlinarith [sq_nonneg (Real.sinh (Real.pi * z.re))]
    have hre0 : z.re = 0 := by
      rw [Real.sinh_eq] at hsh
      have hexp_eq : Real.exp (Real.pi * z.re) = Real.exp (-(Real.pi * z.re)) := by linarith
      have hmul0 : Real.pi * z.re = 0 := by linarith [Real.exp_injective hexp_eq]
      exact (_root_.mul_eq_zero.mp hmul0).resolve_left Real.pi_pos.ne'
    have him : z.im = 1 / 2 := by
      have hlo : -(Real.pi / 2) < Real.pi * z.im := by nlinarith [hz.1, Real.pi_pos]
      have hhi : Real.pi * z.im < Real.pi + Real.pi / 2 := by nlinarith [hz.2, Real.pi_pos]
      by_contra hne_half
      rcases lt_or_gt_of_ne hne_half with hlt | hgt
      · have hpos : 0 < Real.cos (Real.pi * z.im) :=
          Real.cos_pos_of_mem_Ioo ⟨hlo, by nlinarith [Real.pi_pos]⟩
        linarith
      · have hneg : Real.cos (Real.pi * z.im) < 0 := by
          have := Real.cos_pos_of_mem_Ioo (x := Real.pi * z.im - Real.pi)
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          rw [Real.cos_sub_pi] at this
          linarith
        linarith
    exact hne (Complex.ext (by simp [hre0]) (by simp [him]))
  have hres : TauCeti.Contour.residue f (I / 2) =
      Complex.exp (-(x / 2 : ℝ)) / ((Real.pi : ℂ) * I) := by
    have hg : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (I * (x : ℂ) * z)) (I / 2) :=
      ((analyticAt_const.mul analyticAt_id).cexp)
    have hh : AnalyticAt ℂ (fun z : ℂ ↦ Complex.cosh ((Real.pi : ℂ) * z)) (I / 2) :=
      analyticAt_complex_cosh_mul (Real.pi : ℂ) (I / 2)
    have hh0 : Complex.cosh ((Real.pi : ℂ) * (I / 2)) = 0 := by
      have harg : (Real.pi : ℂ) * (I / 2) = ((Real.pi / 2 : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two,
        Complex.ofReal_zero]
    have hhd : HasDerivAt (fun z : ℂ ↦ Complex.cosh ((Real.pi : ℂ) * z))
        ((Real.pi : ℂ) * I) (I / 2) := by
      refine (hasDerivAt_complex_cosh_mul (Real.pi : ℂ) (I / 2)).congr_deriv ?_
      have harg : (Real.pi : ℂ) * (I / 2) = ((Real.pi / 2 : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]
      simp
    have hh' : deriv (fun z : ℂ ↦ Complex.cosh ((Real.pi : ℂ) * z)) (I / 2) ≠ 0 := by
      rw [hhd.deriv]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') Complex.I_ne_zero
    have hf_eq :
        f = fun z ↦ Complex.exp (I * (x : ℂ) * z) / Complex.cosh ((Real.pi : ℂ) * z) := rfl
    rw [hf_eq, TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg hh hh0 hh', hhd.deriv]
    congr 1
    have : I * (x : ℂ) * (I / 2) = (-(x / 2 : ℝ) : ℂ) := by
      rw [mul_comm I (x : ℂ), mul_assoc, mul_div_assoc', Complex.I_mul_I]
      push_cast; ring
    rw [this]
  -- Rectangle identity for every `R ≥ 1`:
  have hrect : ∀ R : ℝ, 1 ≤ R →
      (1 + Complex.exp ((-x : ℝ) : ℂ)) * (∫ y in (-R)..R, f (y : ℂ)) +
        I * (∫ u in (0 : ℝ)..1, f ((R : ℂ) + (u : ℂ) * I)) -
        I * (∫ u in (0 : ℝ)..1, f ((-R : ℂ) + (u : ℂ) * I)) =
      2 * Complex.exp (-(x / 2 : ℝ)) := by
    intro R hR
    set z₁ : ℂ := (-R : ℂ)
    set z₂ : ℂ := (R : ℂ) + I
    have hRU : Complex.Rectangle z₁ z₂ ⊆ U := by
      intro w hw
      have him : w.im ∈ Set.uIcc z₁.im z₂.im := hw.2
      simp only [z₁, z₂, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.add_im,
        Complex.I_im, zero_add, Set.uIcc_of_le zero_le_one] at him
      exact ⟨by linarith [him.1], by linarith [him.2]⟩
    have hf_diff : DifferentiableOn ℂ f (U \ ({I / 2} : Finset ℂ)) := by
      intro w hw
      have hne : w ≠ I / 2 := by simpa using hw.2
      have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (I * (x : ℂ) * z)) w := by
        fun_prop
      have hden : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.cosh ((Real.pi : ℂ) * z)) w :=
        (hasDerivAt_complex_cosh_mul (Real.pi : ℂ) w).differentiableAt
      exact (hnum.div hden (hcosh_ne w hw.1 hne)).differentiableWithinAt
    have hI2_int : I / 2 ∈ interior (Complex.Rectangle z₁ z₂) := by
      have hopen : IsOpen (Set.Ioo (-R) R ×ℂ Set.Ioo (0 : ℝ) 1) :=
        isOpen_Ioo.reProdIm isOpen_Ioo
      have hsub : Set.Ioo (-R) R ×ℂ Set.Ioo (0 : ℝ) 1 ⊆ Complex.Rectangle z₁ z₂ := by
        intro w hw
        refine ⟨?_, ?_⟩
        · simp only [z₁, z₂, Complex.neg_re, Complex.ofReal_re, Complex.add_re, Complex.I_re,
            add_zero, Set.uIcc_of_le (by linarith : -R ≤ R)]
          exact ⟨hw.1.1.le, hw.1.2.le⟩
        · simp only [z₁, z₂, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.add_im,
            Complex.I_im, zero_add, Set.uIcc_of_le zero_le_one]
          exact ⟨hw.2.1.le, hw.2.2.le⟩
      exact mem_interior.mpr ⟨_, hsub, hopen,
        ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp, by simp; norm_num⟩⟩⟩
    have hoff : ∀ t ∈ Set.uIcc (0 : ℝ) 4,
        Complex.rectBoundary z₁ z₂ t ∉ ({I / 2} : Finset ℂ) := by
      intro t _ hmem
      have hEq : Complex.rectBoundary z₁ z₂ t = I / 2 := by simpa using hmem
      have hfr := Complex.rectBoundary_mem_frontier (z := z₁) (w := z₂) t
      rw [hEq] at hfr
      exact hfr.2 hI2_int
    have hcont_fr : ContinuousOn f (frontier (Complex.Rectangle z₁ z₂)) := by
      intro w hw
      have hwU : w ∈ U := hRU ((Complex.isClosed_rectangle z₁ z₂).frontier_subset hw)
      have hw_ne : w ≠ I / 2 := by
        intro hEq; subst hEq; exact hw.2 hI2_int
      have hnhds : U \ (↑({I / 2} : Finset ℂ) : Set ℂ) ∈ 𝓝 w :=
        (hU_open.sdiff (Finset.finite_toSet ({I / 2} : Finset ℂ)).isClosed).mem_nhds
          ⟨hwU, by simpa using hw_ne⟩
      exact (hf_diff w ⟨hwU, by simpa using hw_ne⟩).differentiableAt hnhds
        |>.continuousAt.continuousWithinAt
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      hU_open hf_diff (Complex.isPiecewiseC1On_rectBoundary z₁ z₂).absolutelyContinuousOnInterval
      (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t))
      (by simp) hoff (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
    rw [Complex.integral_rectBoundary hcont_fr, Finset.sum_singleton] at hres_thm
    have hwind : TauCeti.Contour.windingNumber (Complex.rectBoundary z₁ z₂) 0 4 (I / 2) = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one
        ⟨⟨by simp [z₁]; linarith, by simp [z₂]; linarith⟩,
          ⟨by simp [z₁], by simp [z₂]; norm_num⟩⟩
    simp only [hwind, smul_eq_mul, one_mul, hres] at hres_thm
    have hrhs_simp :
        2 * (Real.pi : ℂ) * I * (Complex.exp (-(x / 2 : ℝ)) / ((Real.pi : ℂ) * I)) =
          2 * Complex.exp (-(x / 2 : ℝ)) := by
      have hpi : (Real.pi : ℂ) * I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') Complex.I_ne_zero
      field_simp [hpi]
    rw [hrhs_simp] at hres_thm
    have htop : ∀ y : ℝ,
        f ((y : ℂ) + (1 : ℝ) * I) = -Complex.exp ((-x : ℝ) : ℂ) * f (y : ℂ) := by
      intro y
      simp only [f, Complex.ofReal_one, one_mul, mul_add]
      rw [Complex.exp_add, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
      have h1 : I * (x : ℂ) * I = ((-x : ℝ) : ℂ) := by
        rw [mul_comm I (x : ℂ), mul_assoc, Complex.I_mul_I]; simp
      rw [h1]
      simp [div_neg, mul_div_assoc]
      ring
    have htop_int : (∫ y in (-R)..R, f ((y : ℂ) + (1 : ℝ) * I)) =
        -Complex.exp ((-x : ℝ) : ℂ) * (∫ y in (-R)..R, f (y : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ htop y
    have hz_simps : z₁.re = -R ∧ z₂.re = R ∧ z₁.im = 0 ∧ z₂.im = 1 := by
      simp [z₁, z₂]
    rw [hz_simps.1, hz_simps.2.1, hz_simps.2.2.1, hz_simps.2.2.2] at hres_thm
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul,
      Complex.ofReal_neg] at hres_thm
    have htop_int' : (∫ y in (-R)..R, f ((y : ℂ) + I)) =
        -Complex.exp ((-x : ℝ) : ℂ) * (∫ y in (-R)..R, f (y : ℂ)) := by
      simpa using htop_int
    rw [htop_int'] at hres_thm
    simp only [z₁]
    linear_combination hres_thm
  -- Bound the vertical edges and send R → ∞:
  have hf_int : Integrable (fun y : ℝ ↦ f (y : ℂ)) volume := by
    have hdom : Integrable (fun y : ℝ ↦ 2 * Real.exp (-(Real.pi * |y|))) volume := by
      simpa using (integrable_abs_pow_mul_exp_neg Real.pi_pos 0).const_mul (2 : ℝ)
    refine hdom.mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.div (by fun_prop) (by fun_prop) fun y ↦ ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    · simp only [f, norm_div]
      have hnum : ‖Complex.exp (I * (x : ℂ) * (y : ℂ))‖ = 1 := by
        have : I * (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hden :
          Real.exp (Real.pi * |y|) / 2 ≤ ‖Complex.cosh ((Real.pi : ℂ) * (y : ℂ))‖ := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-(Real.pi * y))]
        · rw [abs_of_nonpos hy]
          have : -(Real.pi * y) = Real.pi * (-y) := by ring
          rw [this]; linarith [Real.exp_pos (Real.pi * y)]
      rw [hnum]
      calc 1 / ‖Complex.cosh ((Real.pi : ℂ) * (y : ℂ))‖
          ≤ 1 / (Real.exp (Real.pi * |y|) / 2) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hden
        _ = 2 * Real.exp (-(Real.pi * |y|)) := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
  have hedge_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..1, f (((sgn * R : ℝ) : ℂ) + (u : ℂ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ u in (0 : ℝ)..1, f (((sgn * R : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
          Real.exp |x| / Real.sinh (Real.pi * R) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := Real.exp |x| / Real.sinh (Real.pi * R)) (a := (0 : ℝ)) (b := 1)
        (f := fun u : ℝ ↦ f (((sgn * R : ℝ) : ℂ) + (u : ℂ) * I)) fun u hu ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hu
          simp only [f, norm_div]
          have hnum :
              ‖Complex.exp (I * (x : ℂ) * (((sgn * R : ℝ) : ℂ) + (u : ℂ) * I))‖ ≤
                Real.exp |x| := by
            rw [Complex.norm_exp]
            have hre : (I * (x : ℂ) * (((sgn * R : ℝ) : ℂ) + (u : ℂ) * I)).re = -x * u := by
              simp
            rw [hre]
            apply Real.exp_le_exp.mpr
            have h1 : -x * u ≤ |x| * u := mul_le_mul_of_nonneg_right (neg_le_abs x) hu.1.le
            have h2 : |x| * u ≤ |x| * 1 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg x)
            linarith
          have hden : Real.sinh (Real.pi * R) ≤
              ‖Complex.cosh ((Real.pi : ℂ) * (((sgn * R : ℝ) : ℂ) + (u : ℂ) * I))‖ := by
            have harg : (Real.pi : ℂ) * (((sgn * R : ℝ) : ℂ) + (u : ℂ) * I) =
                ((Real.pi * (sgn * R) : ℝ) : ℂ) + ((Real.pi * u : ℝ) : ℂ) * I := by
              push_cast; ring
            rw [harg]
            have hsh := abs_sinh_le_norm_cosh (Real.pi * (sgn * R)) (Real.pi * u)
            have habs : |Real.sinh (Real.pi * (sgn * R))| = Real.sinh (Real.pi * R) := by
              have hval : Real.pi * (sgn * R) = sgn * (Real.pi * R) := by ring
              rw [hval]
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl
              · rw [one_mul, abs_of_pos (sinh_pos_of_pos (by positivity))]
              · rw [neg_one_mul, Real.sinh_neg, abs_neg,
                  abs_of_pos (sinh_pos_of_pos (by positivity))]
            rwa [habs] at hsh
          have hsh_pos : 0 < Real.sinh (Real.pi * R) := sinh_pos_of_pos (by positivity)
          exact div_le_div₀ (Real.exp_pos _).le hnum hsh_pos hden
      simpa using hle
    refine squeeze_zero_norm' (by filter_upwards [hbd] with R hR; simpa using hR) ?_
    have hsh_top : Tendsto (fun R : ℝ ↦ Real.sinh (Real.pi * R)) atTop atTop := by
      have hbase : Tendsto (fun R : ℝ ↦ Real.exp (Real.pi * R) / 2 + (-1)) atTop atTop :=
        ((Real.tendsto_exp_atTop.comp
          (Tendsto.const_mul_atTop Real.pi_pos tendsto_id)).atTop_div_const
          (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' atTop ?_ hbase
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR0
      rw [Real.sinh_eq]
      have h1 : Real.exp (-(Real.pi * R)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      linarith
    exact tendsto_const_nhds.div_atTop hsh_top
  have hbot : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, f (y : ℂ))
      atTop (𝓝 (∫ y : ℝ, f (y : ℂ))) :=
    intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
  have hright : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..1, f ((R : ℂ) + (u : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [one_mul] using hedge_zero 1 (by norm_num)
  have hleft : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..1, f ((-R : ℂ) + (u : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [neg_one_mul] using hedge_zero (-1) (by norm_num)
  have hlhs_tend : Tendsto (fun R : ℝ ↦
        (1 + Complex.exp ((-x : ℝ) : ℂ)) * (∫ y in (-R)..R, f (y : ℂ)) +
          I * (∫ u in (0 : ℝ)..1, f ((R : ℂ) + (u : ℂ) * I)) -
          I * (∫ u in (0 : ℝ)..1, f ((-R : ℂ) + (u : ℂ) * I)))
      atTop (𝓝 ((1 + Complex.exp ((-x : ℝ) : ℂ)) * (∫ y : ℝ, f (y : ℂ)))) := by
    simpa using ((hbot.const_mul (1 + Complex.exp ((-x : ℝ) : ℂ))).add (hright.const_mul I)).sub
      (hleft.const_mul I)
  have heq : (1 + Complex.exp ((-x : ℝ) : ℂ)) * (∫ y : ℝ, f (y : ℂ)) =
      2 * Complex.exp (-(x / 2 : ℝ)) := by
    refine tendsto_nhds_unique hlhs_tend ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    exact (hrect R hR).symm
  have hden_ne : (1 + Complex.exp ((-x : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_re, Complex.zero_re] at hre
    linarith [Real.exp_pos (-x)]
  have hdiv : (∫ y : ℝ, f (y : ℂ)) =
      2 * Complex.exp (-(x / 2 : ℝ)) / (1 + Complex.exp ((-x : ℝ) : ℂ)) :=
    (eq_div_iff hden_ne).mpr (by rw [mul_comm]; exact heq)
  rw [hdiv]
  have hcosh_eq : ((Real.cosh (x / 2))⁻¹ : ℂ) =
      2 * Complex.exp (-(x / 2 : ℝ)) / (1 + Complex.exp ((-x : ℝ) : ℂ)) := by
    rw [Real.cosh_eq]
    push_cast
    have hmul : Complex.exp ((x : ℂ) / 2) * Complex.exp (-((x : ℂ) / 2)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hmul2 : Complex.exp (-((x : ℂ) / 2)) * Complex.exp (-((x : ℂ) / 2)) =
        Complex.exp (-(x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hne_c : Complex.exp ((x : ℂ) / 2) + Complex.exp (-((x : ℂ) / 2)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have h1 : (Complex.exp ((x : ℂ) / 2)).re = Real.exp (x / 2) := by
        rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
      have h2 : (Complex.exp (-((x : ℂ) / 2))).re = Real.exp (-(x / 2)) := by
        rw [show -((x : ℂ) / 2) = ((-(x / 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_ofReal_re]
      rw [Complex.add_re, h1, h2, Complex.zero_re] at hre
      linarith [Real.exp_pos (x / 2), Real.exp_pos (-(x / 2))]
    have hden_ne' : (1 : ℂ) + Complex.exp (-(x : ℂ)) ≠ 0 := by
      simpa [Complex.ofReal_neg] using hden_ne
    rw [inv_div, div_eq_div_iff hne_c hden_ne']
    linear_combination -2 * (hmul + hmul2)
  rw [hcosh_eq]

/-- Zeroth inverse Mellin moment of `mellinKernel4` on `Re w = 1` in exponential form. -/
theorem mellinKernel4_moment0_exp (x : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ v : ℝ, Complex.exp ((x : ℂ) * (1 + (v : ℂ) * I)) *
        mellinKernel4 (1 + (v : ℂ) * I)) =
      (logisticWeight4 x : ℂ) := by
  let g : ℂ → ℂ := fun w ↦ Complex.exp ((x : ℂ) * w) * mellinKernel4 w
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 4}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hsin_ne : ∀ w ∈ U, Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * w) ≠ 0 := by
    intro w hw h0
    have harg : ((Real.pi / 4 : ℝ) : ℂ) * w =
        ((Real.pi * w.re / 4 : ℝ) : ℂ) + ((Real.pi * w.im / 4 : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp <;> ring
    have hsq := norm_sin_ofReal_add_mul_I_sq (Real.pi * w.re / 4) (Real.pi * w.im / 4)
    rw [← harg, h0, norm_zero, zero_pow (by norm_num)] at hsq
    have hsin0 : Real.sin (Real.pi * w.re / 4) = 0 := by
      nlinarith [sq_nonneg (Real.sinh (Real.pi * w.im / 4))]
    have hpos : 0 < Real.sin (Real.pi * w.re / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hw.1, Real.pi_pos])
        (by nlinarith [hw.2, Real.pi_pos])
    linarith
  have hg_diff : DifferentiableOn ℂ g U := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp ((x : ℂ) * z)) w := by fun_prop
    have h2 :
        DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * z)) w := by
      fun_prop
    have h3 : DifferentiableAt ℂ mellinKernel4 w := by
      rw [funext mellinKernel4_def]
      exact (differentiableAt_const _).div h2 (hsin_ne w hw)
    exact (h1.mul h3).differentiableWithinAt
  -- Shift Re w = 1 to Re w = 2 via rectangle `[1, 2] × [-R, R]` with no poles inside:
  have hrect : ∀ R : ℝ, 1 ≤ R →
      (∫ u in (1 : ℝ)..2, g ((u : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ u in (1 : ℝ)..2, g ((u : ℂ) + (R : ℂ) * I)) +
        I * (∫ v in (-R)..R, g ((2 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-R)..R, g ((1 : ℂ) + (v : ℂ) * I)) = 0 := by
    intro R hR
    set z₁ : ℂ := (1 : ℂ) + ((-R : ℝ) : ℂ) * I
    set z₂ : ℂ := (2 : ℂ) + (R : ℂ) * I
    have hRU : Complex.Rectangle z₁ z₂ ⊆ U := by
      intro w hw
      have hz1 : z₁.re = 1 := by simp [z₁]
      have hz2 : z₂.re = 2 := by simp [z₂]
      have hre : w.re ∈ Set.Icc (1 : ℝ) 2 := by
        simpa [hz1, hz2, Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hw.1
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous (S := ∅)
      hU_open (by simpa using hg_diff)
      (Complex.isPiecewiseC1On_rectBoundary z₁ z₂).absolutelyContinuousOnInterval
      (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t))
      (by simp) (by simp) (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
    have hcont : ContinuousOn g (frontier (Complex.Rectangle z₁ z₂)) :=
      hg_diff.continuousOn.mono fun w hw ↦
        hRU ((Complex.isClosed_rectangle z₁ z₂).frontier_subset hw)
    rw [Complex.integral_rectBoundary hcont, Finset.sum_empty, smul_zero] at hres_thm
    have hz : z₁.re = 1 ∧ z₂.re = 2 ∧ z₁.im = -R ∧ z₂.im = R := by simp [z₁, z₂]
    rw [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2] at hres_thm
    simpa [smul_eq_mul] using hres_thm
  -- Horizontal edges vanish as R → ∞:
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..2, g ((u : ℂ) + (((sgn * R : ℝ) : ℂ)) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ u in (1 : ℝ)..2, g ((u : ℂ) + (((sgn * R : ℝ) : ℂ)) * I)‖ ≤
          (Real.exp (2 * |x|) * (Real.pi / 4)) / Real.sinh (Real.pi * R / 4) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (Real.exp (2 * |x|) * (Real.pi / 4)) / Real.sinh (Real.pi * R / 4))
        (a := (1 : ℝ)) (b := 2)
        (f := fun u : ℝ ↦ g ((u : ℂ) + (((sgn * R : ℝ) : ℂ)) * I)) fun u hu ↦ by
          rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
          simp only [g, mellinKernel4_def, norm_mul, norm_div, Complex.norm_real,
            Real.norm_eq_abs]
          rw [abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have hnum : ‖Complex.exp ((x : ℂ) * ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I))‖ ≤
              Real.exp (2 * |x|) := by
            rw [Complex.norm_exp]
            have hre : ((x : ℂ) * ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)).re = x * u := by simp
            rw [hre]
            apply Real.exp_le_exp.mpr
            have h1 : x * u ≤ |x| * u :=
              mul_le_mul_of_nonneg_right (le_abs_self x) (by linarith [hu.1])
            have h2 : |x| * u ≤ |x| * 2 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg x)
            linarith
          have hden : Real.sinh (Real.pi * R / 4) ≤
              ‖Complex.sin (((Real.pi / 4 : ℝ) : ℂ) *
                ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I))‖ := by
            have harg : ((Real.pi / 4 : ℝ) : ℂ) * ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I) =
                ((Real.pi * u / 4 : ℝ) : ℂ) + ((Real.pi * (sgn * R) / 4 : ℝ) : ℂ) * I := by
              push_cast; ring
            rw [harg]
            have hsh := abs_sinh_le_norm_sin (Real.pi * u / 4) (Real.pi * (sgn * R) / 4)
            have habs : |Real.sinh (Real.pi * (sgn * R) / 4)| = Real.sinh (Real.pi * R / 4) := by
              have hval : Real.pi * (sgn * R) / 4 = sgn * (Real.pi * R / 4) := by ring
              rw [hval]
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl
              · rw [one_mul, abs_of_pos (sinh_pos_of_pos (by positivity))]
              · rw [neg_one_mul, Real.sinh_neg, abs_neg,
                  abs_of_pos (sinh_pos_of_pos (by positivity))]
            rwa [habs] at hsh
          have hsh_pos : 0 < Real.sinh (Real.pi * R / 4) := sinh_pos_of_pos (by positivity)
          rw [← mul_div_assoc]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hnum (by positivity)) hsh_pos hden
      have h21 : |(2 : ℝ) - 1| = 1 := by norm_num
      rw [h21, mul_one] at hle
      exact hle
    refine squeeze_zero_norm' (by filter_upwards [hbd] with R hR; simpa using hR) ?_
    have hsh_top : Tendsto (fun R : ℝ ↦ Real.sinh (Real.pi * R / 4)) atTop atTop := by
      have hlin : Tendsto (fun R : ℝ ↦ Real.pi * R / 4) atTop atTop :=
        (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < Real.pi / 4) tendsto_id).congr
          fun R ↦ by dsimp only [id]; ring
      have hbase : Tendsto (fun R : ℝ ↦ Real.exp (Real.pi * R / 4) / 2 + (-1)) atTop atTop :=
        ((Real.tendsto_exp_atTop.comp hlin).atTop_div_const
          (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' atTop ?_ hbase
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR0
      rw [Real.sinh_eq]
      have h1 : Real.exp (-(Real.pi * R / 4)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      linarith
    exact tendsto_const_nhds.div_atTop hsh_top
  -- Integrability on Re w = 1 and Re w = 2:
  have hg1_int : Integrable (fun v : ℝ ↦ g (1 + (v : ℂ) * I)) volume := by
    have hdom : Integrable (fun v : ℝ ↦
        (Real.exp x * (Real.pi * Real.sqrt 2 / 2)) * Real.exp (-(Real.pi / 4) * |v|)) volume := by
      simpa [mul_assoc] using
        (integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) 0).const_mul
          (Real.exp x * (Real.pi * Real.sqrt 2 / 2))
    refine hdom.mono' ?_ (ae_of_all _ fun v ↦ ?_)
    · have hc : Continuous (fun v : ℝ ↦ g (1 + (v : ℂ) * I)) :=
        hg_diff.continuousOn.comp_continuous (by fun_prop) fun v ↦ ⟨by simp, by simp⟩
      exact hc.aestronglyMeasurable
    · simp only [g, norm_mul, Complex.norm_exp]
      have hre : ((x : ℂ) * (1 + (v : ℂ) * I)).re = x := by simp
      rw [hre]
      have hk := norm_mellinKernel4_le v
      have hexp : -(Real.pi * |v| / 4) = -(Real.pi / 4) * |v| := by ring
      rw [hexp] at hk
      calc Real.exp x * ‖mellinKernel4 (1 + (v : ℂ) * I)‖
          ≤ Real.exp x * ((Real.pi * Real.sqrt 2 / 2) * Real.exp (-(Real.pi / 4) * |v|)) :=
            mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
        _ = (Real.exp x * (Real.pi * Real.sqrt 2 / 2)) * Real.exp (-(Real.pi / 4) * |v|) := by ring
  have hg2_eq : ∀ v : ℝ, g ((2 : ℂ) + (v : ℂ) * I) =
      Complex.exp (2 * (x : ℂ)) * ((Real.pi / 4 : ℝ) : ℂ) *
        (Complex.exp (I * ((x : ℂ) * (v : ℂ))) /
          Complex.cosh (((Real.pi / 4 : ℝ) : ℂ) * (v : ℂ))) := by
    intro v
    simp only [g, mellinKernel4_def]
    have hsin : Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * ((2 : ℂ) + (v : ℂ) * I)) =
        Complex.cosh (((Real.pi / 4 : ℝ) : ℂ) * (v : ℂ)) := by
      have harg : ((Real.pi / 4 : ℝ) : ℂ) * ((2 : ℂ) + (v : ℂ) * I) =
          ((Real.pi / 2 : ℝ) : ℂ) + (((Real.pi / 4 : ℝ) : ℂ) * (v : ℂ)) * I := by
        push_cast; ring
      rw [harg, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp
    rw [hsin]
    have hexp : Complex.exp ((x : ℂ) * ((2 : ℂ) + (v : ℂ) * I)) =
        Complex.exp (2 * (x : ℂ)) * Complex.exp (I * ((x : ℂ) * (v : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hg2_int : Integrable (fun v : ℝ ↦ g ((2 : ℂ) + (v : ℂ) * I)) volume := by
    have hdom : Integrable (fun v : ℝ ↦
        (Real.exp (2 * x) * (Real.pi / 2)) * Real.exp (-(Real.pi / 4) * |v|)) volume := by
      simpa [mul_assoc] using
        (integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) 0).const_mul
          (Real.exp (2 * x) * (Real.pi / 2))
    refine hdom.mono' ?_ (ae_of_all _ fun v ↦ ?_)
    · have hc : Continuous (fun v : ℝ ↦ g ((2 : ℂ) + (v : ℂ) * I)) :=
        hg_diff.continuousOn.comp_continuous (by fun_prop) fun v ↦
          ⟨by simp, by simp; norm_num⟩
      exact hc.aestronglyMeasurable
    · rw [hg2_eq v, norm_mul, norm_mul, norm_div]
      have h1 : ‖Complex.exp (2 * (x : ℂ))‖ = Real.exp (2 * x) := by
        rw [Complex.norm_exp]; simp
      have h2 : ‖((Real.pi / 4 : ℝ) : ℂ)‖ = Real.pi / 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h3 : ‖Complex.exp (I * ((x : ℂ) * (v : ℂ)))‖ = 1 := by
        have : I * ((x : ℂ) * (v : ℂ)) = ((x * v : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have h4 : Real.exp (Real.pi / 4 * |v|) / 2 ≤
          ‖Complex.cosh (((Real.pi / 4 : ℝ) : ℂ) * (v : ℂ))‖ := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
        rcases le_total 0 v with hv | hv
        · rw [abs_of_nonneg hv]; linarith [Real.exp_pos (-(Real.pi / 4 * v))]
        · rw [abs_of_nonpos hv]
          have : -(Real.pi / 4 * v) = Real.pi / 4 * (-v) := by ring
          rw [this]; linarith [Real.exp_pos (Real.pi / 4 * v)]
      rw [h1, h2, h3]
      calc Real.exp (2 * x) * (Real.pi / 4) *
              (1 / ‖Complex.cosh (((Real.pi / 4 : ℝ) : ℂ) * (v : ℂ))‖)
          ≤ Real.exp (2 * x) * (Real.pi / 4) * (1 / (Real.exp (Real.pi / 4 * |v|) / 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left zero_le_one (by positivity) h4) (by positivity)
        _ = (Real.exp (2 * x) * (Real.pi / 2)) * Real.exp (-(Real.pi / 4) * |v|) := by
            rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring
  -- Equate the two vertical integrals by sending R → ∞:
  have hshift :
      (∫ v : ℝ, g (1 + (v : ℂ) * I)) = ∫ v : ℝ, g ((2 : ℂ) + (v : ℂ) * I) := by
    have hbot := hhoriz (-1) (by norm_num)
    have htop := hhoriz 1 (by norm_num)
    have hv1 := intervalIntegral_tendsto_integral hg1_int tendsto_neg_atTop_atBot tendsto_id
    have hv2 := intervalIntegral_tendsto_integral hg2_int tendsto_neg_atTop_atBot tendsto_id
    have hlhs : Tendsto (fun R : ℝ ↦
        (∫ u in (1 : ℝ)..2, g ((u : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ u in (1 : ℝ)..2, g ((u : ℂ) + (R : ℂ) * I)) +
          I * (∫ v in (-R)..R, g ((2 : ℂ) + (v : ℂ) * I)) -
          I * (∫ v in (-R)..R, g ((1 : ℂ) + (v : ℂ) * I)))
        atTop (𝓝 (I * (∫ v : ℝ, g ((2 : ℂ) + (v : ℂ) * I)) -
          I * (∫ v : ℝ, g ((1 : ℂ) + (v : ℂ) * I)))) := by
      have hbot' :
          Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..2, g ((u : ℂ) + ((-R : ℝ) : ℂ) * I))
            atTop (𝓝 0) := by simpa [neg_one_mul] using hbot
      have htop' : Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..2, g ((u : ℂ) + (R : ℂ) * I))
          atTop (𝓝 0) := by simpa [one_mul] using htop
      simpa using ((hbot'.sub htop').add (hv2.const_mul I)).sub (hv1.const_mul I)
    have h0 : I * (∫ v : ℝ, g ((2 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ, g ((1 : ℂ) + (v : ℂ) * I)) = 0 := by
      refine tendsto_nhds_unique hlhs ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      exact (hrect R hR).symm
    have hmul : I * ((∫ v : ℝ, g ((2 : ℂ) + (v : ℂ) * I)) -
        (∫ v : ℝ, g ((1 : ℂ) + (v : ℂ) * I))) = 0 := by linear_combination h0
    have hsub : (∫ v : ℝ, g ((2 : ℂ) + (v : ℂ) * I)) -
        (∫ v : ℝ, g ((1 : ℂ) + (v : ℂ) * I)) = 0 :=
      (_root_.mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
    linear_combination -hsub
  -- Evaluate the Re w = 2 integral via `v = 4 * y` and `integral_exp_div_cosh_pi`:
  change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, g (1 + (v : ℂ) * I)) =
    (logisticWeight4 x : ℂ)
  rw [hshift]
  simp_rw [hg2_eq]
  rw [MeasureTheory.integral_const_mul]
  have hsub4 : (∫ v : ℝ, Complex.exp (I * ((x : ℂ) * (v : ℂ))) /
        Complex.cosh (((Real.pi / 4 : ℝ) : ℂ) * (v : ℂ))) =
      4 * ∫ y : ℝ, Complex.exp (I * ((4 * x : ℝ) : ℂ) * (y : ℂ)) /
        Complex.cosh ((Real.pi : ℂ) * (y : ℂ)) := by
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun v : ℝ ↦ Complex.exp (I * ((x : ℂ) * (v : ℂ))) /
        Complex.cosh (((Real.pi / 4 : ℝ) : ℂ) * (v : ℂ))) (4 : ℝ)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹), Complex.real_smul] at hcomp
    push_cast at hcomp
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have hmul := congrArg (fun z : ℂ ↦ (4 : ℂ) * z) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ h4, one_mul] at hmul
    push_cast
    rw [← hmul]
    congr 1; congr 1; ext y
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hsub4, integral_exp_div_cosh_pi (4 * x)]
  have hhalf : (4 * x) / 2 = 2 * x := by ring
  rw [hhalf, logisticWeight4_def, Real.cosh_eq]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hmul : Complex.exp (2 * (x : ℂ)) * Complex.exp (-(2 * (x : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hmul2 : Complex.exp (-(2 * (x : ℂ))) * Complex.exp (-(2 * (x : ℂ))) =
      Complex.exp (-4 * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hne1 : Complex.exp (2 * (x : ℂ)) + Complex.exp (-(2 * (x : ℂ))) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have h1 : (Complex.exp (2 * (x : ℂ))).re = Real.exp (2 * x) := by
      rw [show 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
    have h2 : (Complex.exp (-(2 * (x : ℂ)))).re = Real.exp (-(2 * x)) := by
      rw [show -(2 * (x : ℂ)) = ((-(2 * x) : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_ofReal_re]
    rw [Complex.add_re, h1, h2, Complex.zero_re] at hre
    linarith [Real.exp_pos (2 * x), Real.exp_pos (-(2 * x))]
  have hne2 : (1 : ℂ) + Complex.exp (-4 * (x : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have h1 : (Complex.exp (-4 * (x : ℂ))).re = Real.exp (-4 * x) := by
      rw [show -4 * (x : ℂ) = ((-4 * x : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
    rw [Complex.add_re, Complex.one_re, h1, Complex.zero_re] at hre
    linarith [Real.exp_pos (-4 * x)]
  have hlhs : (2 * (Real.pi : ℂ))⁻¹ *
      (Complex.exp (2 * (x : ℂ)) * ((Real.pi : ℂ) / 4) *
        (4 * ((Complex.exp (2 * (x : ℂ)) + Complex.exp (-(2 * (x : ℂ)))) / 2)⁻¹)) =
      Complex.exp (2 * (x : ℂ)) /
        (Complex.exp (2 * (x : ℂ)) + Complex.exp (-(2 * (x : ℂ)))) := by
    field_simp [hpi, hne1]
  rw [hlhs, div_eq_div_iff hne1 hne2]
  linear_combination
    -Complex.exp (2 * (x : ℂ)) * hmul2 + Complex.exp (-(2 * (x : ℂ))) * hmul

private lemma hasDerivAt_mellinKernel4_moment_exp (k : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, (1 + (v : ℂ) * I) ^ k * Complex.exp ((y : ℂ) * (1 + (v : ℂ) * I)) *
          mellinKernel4 (1 + (v : ℂ) * I))
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, (1 + (v : ℂ) * I) ^ (k + 1) * Complex.exp ((x : ℂ) * (1 + (v : ℂ) * I)) *
          mellinKernel4 (1 + (v : ℂ) * I)) x := by
  let F : ℝ → ℝ → ℂ := fun y v ↦
    (1 + (v : ℂ) * I) ^ k * Complex.exp ((y : ℂ) * (1 + (v : ℂ) * I)) *
      mellinKernel4 (1 + (v : ℂ) * I)
  let F' : ℝ → ℝ → ℂ := fun y v ↦
    (1 + (v : ℂ) * I) ^ (k + 1) * Complex.exp ((y : ℂ) * (1 + (v : ℂ) * I)) *
      mellinKernel4 (1 + (v : ℂ) * I)
  let s : Set ℝ := Set.Ioo (x - 1) (x + 1)
  have hs : s ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  let bound : ℝ → ℝ := fun v ↦
    Real.exp (x + 1) * (Real.pi * Real.sqrt 2 / 2) *
      (2 ^ (k + 1) * (1 + |v| ^ (k + 1))) * Real.exp (-(Real.pi / 4) * |v|)
  have hbound_int : Integrable bound volume := by
    have h0 := integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) 0
    have hk := integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) (k + 1)
    have hadd := h0.add hk
    have hmul := hadd.const_mul
      (Real.exp (x + 1) * (Real.pi * Real.sqrt 2 / 2) * 2 ^ (k + 1))
    refine hmul.congr (ae_of_all _ fun v ↦ ?_)
    simp only [bound, Pi.add_apply, pow_zero, one_mul]
    ring
  have hnorm_1iv : ∀ v : ℝ, ‖(1 : ℂ) + (v : ℂ) * I‖ ≤ 1 + |v| := by
    intro v
    calc ‖(1 : ℂ) + (v : ℂ) * I‖
        ≤ ‖(1 : ℂ)‖ + ‖(v : ℂ) * I‖ := norm_add_le _ _
      _ = 1 + |v| := by simp
  have hpow_le : ∀ (m : ℕ) (v : ℝ), (1 + |v|) ^ m ≤ 2 ^ m * (1 + |v| ^ m) := by
    intro m v
    rcases le_total |v| 1 with hv | hv
    · calc (1 + |v|) ^ m ≤ (1 + 1) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = 2 ^ m * 1 := by norm_num
        _ ≤ 2 ^ m * (1 + |v| ^ m) :=
          mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (abs_nonneg v) m]) (by positivity)
    · calc (1 + |v|) ^ m ≤ (|v| + |v|) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = 2 ^ m * |v| ^ m := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ m * (1 + |v| ^ m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcont_kern : Continuous (fun v : ℝ ↦ mellinKernel4 (1 + (v : ℂ) * I)) := by
    rw [funext mellinKernel4_def]
    refine continuous_const.div (by fun_prop) fun v ↦ ?_
    intro h0
    have hpos := exp_div_two_sqrt_two_le_norm_sin_pi_div_four v
    rw [h0, norm_zero] at hpos
    linarith [show (0 : ℝ) < Real.exp (Real.pi * |v| / 4) / (2 * Real.sqrt 2) by positivity]
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) volume :=
    Filter.Eventually.of_forall fun y ↦
      (Continuous.mul (Continuous.mul (by fun_prop) (by fun_prop))
        hcont_kern).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x) volume :=
    (Continuous.mul (Continuous.mul (by fun_prop) (by fun_prop))
      hcont_kern).aestronglyMeasurable
  have hF_int : Integrable (F x) volume := by
    have h0 := integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) 0
    have hk := integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) k
    have hdom : Integrable (fun v : ℝ ↦
        Real.exp x * (Real.pi * Real.sqrt 2 / 2) * (2 ^ k * (1 + |v| ^ k)) *
          Real.exp (-(Real.pi / 4) * |v|)) volume := by
      refine ((h0.add hk).const_mul (Real.exp x * (Real.pi * Real.sqrt 2 / 2) * 2 ^ k)).congr
        (ae_of_all _ fun v ↦ by simp only [Pi.add_apply, pow_zero, one_mul]; ring)
    refine hdom.mono' (Continuous.mul (Continuous.mul (by fun_prop) (by fun_prop))
      hcont_kern).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    simp only [F, norm_mul, norm_pow, Complex.norm_exp]
    have hre : ((x : ℂ) * (1 + (v : ℂ) * I)).re = x := by simp
    rw [hre]
    have hp1 : ‖(1 : ℂ) + (v : ℂ) * I‖ ^ k ≤ 2 ^ k * (1 + |v| ^ k) :=
      (pow_le_pow_left₀ (norm_nonneg _) (hnorm_1iv v) k).trans (hpow_le k v)
    have hk2 := norm_mellinKernel4_le v
    have hexp : -(Real.pi * |v| / 4) = -(Real.pi / 4) * |v| := by ring
    rw [hexp] at hk2
    have hmul1 : ‖(1 : ℂ) + (v : ℂ) * I‖ ^ k * Real.exp x ≤
        (2 ^ k * (1 + |v| ^ k)) * Real.exp x :=
      mul_le_mul_of_nonneg_right hp1 (Real.exp_pos _).le
    have hmul2 := mul_le_mul hmul1 hk2 (norm_nonneg _) (by positivity)
    linarith
  have hbd : ∀ᵐ v ∂volume, ∀ y ∈ s, ‖F' y v‖ ≤ bound v := by
    refine ae_of_all _ fun v y hy ↦ ?_
    simp only [F', bound, norm_mul, norm_pow, Complex.norm_exp]
    have hre : ((y : ℂ) * (1 + (v : ℂ) * I)).re = y := by simp
    rw [hre]
    have hp1 : ‖(1 : ℂ) + (v : ℂ) * I‖ ^ (k + 1) ≤ 2 ^ (k + 1) * (1 + |v| ^ (k + 1)) :=
      (pow_le_pow_left₀ (norm_nonneg _) (hnorm_1iv v) (k + 1)).trans (hpow_le (k + 1) v)
    have hexp_y : Real.exp y ≤ Real.exp (x + 1) := Real.exp_le_exp.mpr hy.2.le
    have hk2 := norm_mellinKernel4_le v
    have hexp : -(Real.pi * |v| / 4) = -(Real.pi / 4) * |v| := by ring
    rw [hexp] at hk2
    have hmul1 : ‖(1 : ℂ) + (v : ℂ) * I‖ ^ (k + 1) * Real.exp y ≤
        (2 ^ (k + 1) * (1 + |v| ^ (k + 1))) * Real.exp (x + 1) :=
      mul_le_mul hp1 hexp_y (Real.exp_pos _).le (by positivity)
    have hmul2 := mul_le_mul hmul1 hk2 (norm_nonneg _) (by positivity)
    linarith
  have hdiff : ∀ᵐ v ∂volume, ∀ y ∈ s, HasDerivAt (fun z : ℝ ↦ F z v) (F' y v) y := by
    refine ae_of_all _ fun v y _ ↦ ?_
    have h1 :
        HasDerivAt (fun z : ℝ ↦ (z : ℂ) * (1 + (v : ℂ) * I)) (1 + (v : ℂ) * I) y := by
      simpa using (hasDerivAt_id y).ofReal_comp.mul_const (1 + (v : ℂ) * I)
    have h2 := ((h1.cexp.const_mul ((1 + (v : ℂ) * I) ^ k)).mul_const
      (mellinKernel4 (1 + (v : ℂ) * I)))
    refine h2.congr_deriv ?_
    simp only [F', pow_succ]; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbd hbound_int hdiff).2
  exact hd.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)

private lemma hasDerivAt_logisticWeight4 (x : ℝ) :
    HasDerivAt logisticWeight4 (4 * logisticWeight4 x * (1 - logisticWeight4 x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-4 * y)) (-4 * Real.exp (-4 * x)) x := by
    have ha : HasDerivAt (fun y : ℝ ↦ -4 * y) (-4) x := by
      simpa using (hasDerivAt_id x).const_mul (-4 : ℝ)
    simpa [mul_comm] using ha.exp.const_add (1 : ℝ)
  have hpos : 1 + Real.exp (-4 * x) ≠ 0 := (by positivity : 0 < 1 + Real.exp (-4 * x)).ne'
  have hinv : HasDerivAt (fun y : ℝ ↦ (1 + Real.exp (-4 * y))⁻¹)
      (-(-4 * Real.exp (-4 * x)) / (1 + Real.exp (-4 * x)) ^ 2) x := h1.inv hpos
  have hfun_r : (fun y : ℝ ↦ (1 + Real.exp (-4 * y))⁻¹) = logisticWeight4 := by
    funext y; rw [logisticWeight4_def, one_div]
  rw [hfun_r] at hinv
  refine hinv.congr_deriv ?_
  rw [logisticWeight4_def]
  field_simp [hpos]
  ring

private lemma logisticWeight4_log {u : ℝ} (hu : 0 < u) :
    logisticWeight4 (Real.log u) = 1 / (1 + u ^ (-4 : ℝ)) := by
  rw [logisticWeight4_def, Real.rpow_def_of_pos hu, mul_comm (-4 : ℝ)]

private lemma cpow_eq_cexp_log {u : ℝ} (hu : 0 < u) (w : ℂ) :
    (u : ℂ) ^ w = Complex.exp ((Real.log u : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le]

/-- First inverse Mellin moment of `mellinKernel4` on `Re w = 1` in exponential form. -/
theorem mellinKernel4_moment1_exp (x : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ v : ℝ, (1 + (v : ℂ) * I) * Complex.exp ((x : ℂ) * (1 + (v : ℂ) * I)) *
        mellinKernel4 (1 + (v : ℂ) * I)) =
      ((4 * logisticWeight4 x * (1 - logisticWeight4 x) : ℝ) : ℂ) := by
  have hd1 := hasDerivAt_mellinKernel4_moment_exp 0 x
  have hfun : (fun y : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, (1 + (v : ℂ) * I) ^ 0 * Complex.exp ((y : ℂ) * (1 + (v : ℂ) * I)) *
          mellinKernel4 (1 + (v : ℂ) * I)) = fun y : ℝ ↦ (logisticWeight4 y : ℂ) := by
    funext y
    simpa [pow_zero, one_mul] using mellinKernel4_moment0_exp y
  rw [hfun] at hd1
  have hd2 : HasDerivAt (fun y : ℝ ↦ (logisticWeight4 y : ℂ))
      ((4 * logisticWeight4 x * (1 - logisticWeight4 x) : ℝ) : ℂ) x :=
    (hasDerivAt_logisticWeight4 x).ofReal_comp
  simpa [pow_one] using hd1.unique hd2

/-- Second inverse Mellin moment of `mellinKernel4` on `Re w = 1` in exponential form. -/
theorem mellinKernel4_moment2_exp (x : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ v : ℝ, (1 + (v : ℂ) * I) ^ 2 * Complex.exp ((x : ℂ) * (1 + (v : ℂ) * I)) *
        mellinKernel4 (1 + (v : ℂ) * I)) =
      ((16 * logisticWeight4 x * (1 - logisticWeight4 x) *
        (1 - 2 * logisticWeight4 x) : ℝ) : ℂ) := by
  have hd1 := hasDerivAt_mellinKernel4_moment_exp 1 x
  have hfun : (fun y : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, (1 + (v : ℂ) * I) ^ 1 * Complex.exp ((y : ℂ) * (1 + (v : ℂ) * I)) *
          mellinKernel4 (1 + (v : ℂ) * I)) =
      fun y : ℝ ↦ ((4 * logisticWeight4 y * (1 - logisticWeight4 y) : ℝ) : ℂ) := by
    funext y
    simpa [pow_one] using mellinKernel4_moment1_exp y
  rw [hfun] at hd1
  have hd2 :
      HasDerivAt (fun y : ℝ ↦ ((4 * logisticWeight4 y * (1 - logisticWeight4 y) : ℝ) : ℂ))
        ((16 * logisticWeight4 x * (1 - logisticWeight4 x) *
          (1 - 2 * logisticWeight4 x) : ℝ) : ℂ) x := by
    have hlogi := hasDerivAt_logisticWeight4 x
    have hreal : HasDerivAt (fun y : ℝ ↦ 4 * logisticWeight4 y * (1 - logisticWeight4 y))
        (16 * logisticWeight4 x * (1 - logisticWeight4 x) * (1 - 2 * logisticWeight4 x)) x := by
      have hprod := (hlogi.const_mul 4).mul ((hasDerivAt_const x (1 : ℝ)).sub hlogi)
      refine hprod.congr_deriv ?_
      simp only [Pi.sub_apply]
      ring
    exact hreal.ofReal_comp
  exact hd1.unique hd2

/-- Zeroth inverse Mellin moment in power form `u ^ (1 + v * I)` for `u > 0`. -/
theorem mellinSin4_moment0 {u : ℝ} (hu : 0 < u) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ v : ℝ, (u : ℂ) ^ (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I)) =
      ((1 / (1 + u ^ (-4 : ℝ)) : ℝ) : ℂ) := by
  simpa only [cpow_eq_cexp_log hu, logisticWeight4_log hu] using
    mellinKernel4_moment0_exp (Real.log u)

/-- First inverse Mellin moment in power form `(1 + v * I) * u ^ (1 + v * I)` for `u > 0`. -/
theorem mellinSin4_moment1 {u : ℝ} (hu : 0 < u) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ v : ℝ, (1 + (v : ℂ) * I) * (u : ℂ) ^ (1 + (v : ℂ) * I) *
        mellinKernel4 (1 + (v : ℂ) * I)) =
      let p : ℝ := 1 / (1 + u ^ (-4 : ℝ))
      ((4 * p * (1 - p) : ℝ) : ℂ) := by
  simpa only [cpow_eq_cexp_log hu, logisticWeight4_log hu] using
    mellinKernel4_moment1_exp (Real.log u)

/-- Second inverse Mellin moment in power form `(1 + v * I) ^ 2 * u ^ (1 + v * I)` for `u > 0`. -/
theorem mellinSin4_moment2 {u : ℝ} (hu : 0 < u) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ v : ℝ, (1 + (v : ℂ) * I) ^ 2 * (u : ℂ) ^ (1 + (v : ℂ) * I) *
        mellinKernel4 (1 + (v : ℂ) * I)) =
      let p : ℝ := 1 / (1 + u ^ (-4 : ℝ))
      ((16 * p * (1 - p) * (1 - 2 * p) : ℝ) : ℂ) := by
  simpa only [cpow_eq_cexp_log hu, logisticWeight4_log hu] using
    mellinKernel4_moment2_exp (Real.log u)

end Nat.ExplicitPrimeAbundancy

