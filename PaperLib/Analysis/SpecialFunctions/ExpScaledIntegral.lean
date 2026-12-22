module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Exponentially Scaled Exponential Integral

This module develops the real analytic theory of the exponentially scaled exponential integral
$\mathcal{E}(x) = e^{1/x} E_1(1/x) = -e^{1/x} \mathrm{Ei}(-1/x)$ for $x > 0$ (extended by $0$
for $x \le 0$):

- **Definition and special-function bridges**: `Real.expScaledE1`, its unfolding and domain
  lemmas `Real.expScaledE1_def`, `Real.expScaledE1_of_nonpos`, `Real.expScaledE1_of_pos`, and
  bridges `Real.expScaledE1_eq_exp_mul_expIntegralE1` and
  `Real.expScaledE1_eq_exp_mul_upperIncompleteGamma` to `Real.expIntegralE1` and
  `Real.upperIncompleteGamma`.
- **Laplace and Frullani integral representations**:
  $\mathcal{E}(x) = \int_0^\infty \frac{x e^{-t}}{1 + t x}\,dt$ for $x \ge 0$
  (`Real.expScaledE1_eq_integral_Ioi`), the regularized difference representation
  $\mathcal{E}(x) = \int_0^\infty \left(\frac{e^{-t}}{t} - \frac{e^{-t}}{t(1 + t x)}\right)\,dt$
  for $x > 0$ (`Real.expScaledE1_eq_integral_Ioi_sub`), and Frullani's integral
  $\log(1 + a) = \int_0^\infty \frac{e^{-t} - e^{-t(1 + a)}}{t}\,dt$ for $a \ge 0$
  (`Real.log_one_add_eq_integral_Ioi_sub`).
- **Small-$x$ bounds and boundary slope**: two-sided polynomial bounds
  $x - x^2 \le \mathcal{E}(x) \le x$ for $x \ge 0$ (`Real.sub_sq_le_expScaledE1`,
  `Real.expScaledE1_le_self`) and right-hand slope
  $\lim_{x \to 0^+} \mathcal{E}(x) / x = 1$ (`Real.tendsto_expScaledE1_div_nhdsGT_zero`).
- **Derivatives, continuity, and strict concavity on $[0, \infty)$**: first derivative
  $\mathcal{E}'(x) = e^{1/x} x^{-2} \mathrm{Ei}(-1/x) + x^{-1} > 0$ (`Real.hasDerivAt_expScaledE1`,
  `Real.expIntegral_neg_inv_add_mul_exp_nonneg`, `Real.deriv_expScaledE1_pos`), second derivative
  $\mathcal{E}''(x) = -e^{1/x} x^{-4} (1 + 2x) \mathrm{Ei}(-1/x) - x^{-3} - x^{-2} =
  -\int_0^\infty \frac{2 t e^{-t}}{(1 + t x)^3}\,dt < 0$ (`Real.hasDerivAt_deriv_expScaledE1`,
  `Real.secondDeriv_expScaledE1_eq_integral_Ioi`, `Real.secondDeriv_expScaledE1_neg`), continuity
  on $[0, \infty)$ (`Real.continuousWithinAt_expScaledE1_zero`,
  `Real.continuousOn_expScaledE1_Ici`), and strict concavity (`Real.strictConcaveOn_expScaledE1`,
  `Real.concaveOn_expScaledE1`).
- **Concrete witnesses**: evaluations at $x = 0, -1, 1$ and strict concavity witness on
  $(0, \infty)$.

## Main declarations

- `Real.expScaledE1`, `Real.expScaledE1_def`, `Real.expScaledE1_of_nonpos`,
  `Real.expScaledE1_of_pos`, `Real.expScaledE1_eq_exp_mul_expIntegralE1`,
  `Real.expIntegralE1_eq_upperIncompleteGamma`, `Real.expScaledE1_eq_exp_mul_upperIncompleteGamma`,
  `Real.expScaledE1_pos`, `Real.expScaledE1_nonneg`.
- `Real.integrableOn_mul_exp_neg_div_one_add`, `Real.expScaledE1_eq_integral_Ioi`,
  `Real.expScaledE1_eq_integral_Ioi_sub`, `Real.log_one_add_eq_integral_Ioi_sub`.
- `Real.sub_sq_le_expScaledE1`, `Real.expScaledE1_le_self`,
  `Real.tendsto_expScaledE1_div_nhdsGT_zero`.
- `Real.hasDerivAt_expScaledE1`, `Real.expIntegral_neg_inv_add_mul_exp_nonneg`,
  `Real.deriv_expScaledE1_nonneg`, `Real.hasDerivAt_deriv_expScaledE1`,
  `Real.secondDeriv_expScaledE1_eq_integral_Ioi`, `Real.secondDeriv_expScaledE1_neg`,
  `Real.secondDeriv_expScaledE1_nonpos`, `Real.deriv_expScaledE1_pos`,
  `Real.continuousWithinAt_expScaledE1_zero`, `Real.continuousOn_expScaledE1_Ici`,
  `Real.strictMonoOn_expScaledE1`, `Real.strictConcaveOn_expScaledE1`,
  `Real.concaveOn_expScaledE1`.
- `Real.expScaledE1_zero`, `Real.expScaledE1_neg_one`, `Real.expScaledE1_one`,
  `Real.expScaledE1_one_pos`, `Real.expScaledE1_one_lt_one`, `Real.expScaledE1_midpoint_gt`.

## References

* Zhiguo Ding, H. Vincent Poor, *Advantages of NOMA for Multi-User BackCom Networks*,
  arXiv:2105.14830 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

open Filter MeasureTheory Set
open scoped Topology

section CoreDefinition

/-- The exponentially scaled exponential integral
$\mathcal{E}(x) = -e^{1/x}\mathrm{Ei}(-1/x) = e^{1/x} E_1(1/x)$ for $x > 0$, extended by $0$
for $x \le 0$. -/
noncomputable def expScaledE1 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else -Real.exp (x⁻¹) * Real.cauchyExpIntegral (-x⁻¹)

/-- Definitional unfolding lemma for `Real.expScaledE1`. -/
lemma expScaledE1_def :
    expScaledE1 = fun x : ℝ ↦
      if x ≤ 0 then 0 else -Real.exp (x⁻¹) * Real.cauchyExpIntegral (-x⁻¹) :=
  rfl

/-- Totalized value of `Real.expScaledE1` on $(-\infty, 0]$. -/
@[simp, grind =]
lemma expScaledE1_of_nonpos {x : ℝ} (hx : x ≤ 0) : expScaledE1 x = 0 := by
  simp only [expScaledE1_def, ite_eq_left hx]

/-- Evaluation of `Real.expScaledE1` on $(0, \infty)$ in terms of `Real.cauchyExpIntegral`. -/
lemma expScaledE1_of_pos {x : ℝ} (hx : 0 < x) :
    expScaledE1 x = -Real.exp (x⁻¹) * Real.cauchyExpIntegral (-x⁻¹) := by
  simp only [expScaledE1_def, ite_eq_right (not_le.mpr hx)]

/-- Bridge relating `Real.expScaledE1` and `Real.expIntegralE1` for $x > 0$:
$\mathcal{E}(x) = e^{1/x} E_1(1/x)$. -/
theorem expScaledE1_eq_exp_mul_expIntegralE1 {x : ℝ} (hx : 0 < x) :
    expScaledE1 x = Real.exp (x⁻¹) * Real.expIntegralE1 (x⁻¹) := by
  rw [expScaledE1_of_pos hx, cauchyExpIntegral_neg_eq_neg_expIntegralE1 (inv_pos.mpr hx)]
  ring

/-- Identification of `Real.expIntegralE1` with `Real.upperIncompleteGamma 0` on $(0, \infty)$. -/
theorem expIntegralE1_eq_upperIncompleteGamma {y : ℝ} (hy : 0 < y) :
    Real.expIntegralE1 y = Real.upperIncompleteGamma 0 y := by
  rw [expIntegralE1_apply, upperIncompleteGamma_eq_integral hy.le]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (_ : y < t) ↦ ?_
  rw [zero_sub, rpow_neg_one, inv_mul_eq_div]

/-- Bridge relating `Real.expScaledE1` and `Real.upperIncompleteGamma 0` for $x > 0$:
$\mathcal{E}(x) = e^{1/x} \Gamma(0, 1/x)$. -/
theorem expScaledE1_eq_exp_mul_upperIncompleteGamma {x : ℝ} (hx : 0 < x) :
    expScaledE1 x = Real.exp (x⁻¹) * Real.upperIncompleteGamma 0 (x⁻¹) := by
  rw [expScaledE1_eq_exp_mul_expIntegralE1 hx,
    expIntegralE1_eq_upperIncompleteGamma (inv_pos.mpr hx)]

/-- Strict positivity of `Real.expScaledE1` on $(0, \infty)$. -/
theorem expScaledE1_pos {x : ℝ} (hx : 0 < x) : 0 < expScaledE1 x := by
  rw [expScaledE1_eq_exp_mul_expIntegralE1 hx]
  exact mul_pos (exp_pos _) (expIntegralE1_pos (inv_pos.mpr hx))

/-- Global nonnegativity of `Real.expScaledE1` on $\mathbb{R}$. -/
theorem expScaledE1_nonneg (x : ℝ) : 0 ≤ expScaledE1 x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expScaledE1_of_nonpos hx]
  · exact (expScaledE1_pos hx).le

end CoreDefinition

section LaplaceRepresentations

private lemma indicator_Ioi_zero_comp_add (a : ℝ) (g : ℝ → ℝ) :
    (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ g (x + a)) =
      fun x : ℝ ↦ (Ioi a).indicator g (x + a) := by
  ext x
  by_cases hx : (0 : ℝ) < x
  · have hxa : a < x + a := by linarith
    rw [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 hxa)]
  · have hxa : ¬ a < x + a := by linarith
    rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
      indicator_of_notMem (show x + a ∉ Ioi a from hxa)]

private lemma integral_Ioi_comp_add (a : ℝ) (g : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), g (x + a) = ∫ t in Ioi a, g t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_zero_comp_add]
  exact integral_add_right_eq_self ((Ioi a).indicator g) a

private lemma integrableOn_exp_neg_zero :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one zero_lt_one le_rfl
  refine h.congr_fun (fun t (_ : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [sub_self, rpow_zero, one_mul, one_mul]

private lemma integral_exp_neg_zero :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
  have h := integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one zero_lt_one
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-t) =
      ∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (-(1 * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (_ : 0 < t) ↦ ?_
    rw [sub_self, rpow_zero, one_mul, one_mul]
  rw [hcongr, h, one_rpow, Gamma_one, one_mul]

private lemma integrableOn_mul_exp_neg_zero :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
    (by norm_num : (0 : ℝ) < 2) zero_lt_one le_rfl
  refine h.congr_fun (fun t (_ : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, one_mul]

private lemma integral_mul_exp_neg_zero :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) = 1 := by
  have h := integral_Ioi_zero_rpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 2) zero_lt_one
  have hcongr : ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) =
      ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-(1 * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (_ : 0 < t) ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, one_mul]
  rw [hcongr, h, one_rpow, Gamma_two, one_mul]

/-- Integrability of the Laplace kernel $t \mapsto \frac{x e^{-t}}{1 + t x}$ on $(0, \infty)$
for every $x \ge 0$. -/
theorem integrableOn_mul_exp_neg_div_one_add {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (x * Real.exp (-t)) / (1 + t * x)) (Ioi 0) := by
  refine ((integrableOn_exp_neg_zero).const_mul x).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hden : 1 ≤ 1 + t * x := by nlinarith
  have hpos : 0 < 1 + t * x := by positivity
  have hnum : 0 ≤ x * Real.exp (-t) := mul_nonneg hx (exp_pos _).le
  have hdiv : 0 ≤ (x * Real.exp (-t)) / (1 + t * x) := div_nonneg hnum hpos.le
  simp only [Real.norm_eq_abs, abs_of_nonneg hdiv]
  exact div_le_self hnum hden

/-- Laplace integral representation of `Real.expScaledE1`: for every $x \ge 0$,
$\mathcal{E}(x) = \int_0^\infty \frac{x e^{-t}}{1 + t x}\,dt$. -/
theorem expScaledE1_eq_integral_Ioi {x : ℝ} (hx : 0 ≤ x) :
    expScaledE1 x = ∫ t in Set.Ioi (0 : ℝ), (x * Real.exp (-t)) / (1 + t * x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [expScaledE1_eq_exp_mul_expIntegralE1 hx_pos, expIntegralE1_apply,
      ← integral_Ioi_comp_add (x⁻¹) (fun s : ℝ ↦ Real.exp (-s) / s), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have h1 : t + x⁻¹ ≠ 0 := by positivity
    have h2 : 1 + t * x ≠ 0 := by positivity
    have hexp : Real.exp (x⁻¹) * Real.exp (-(t + x⁻¹)) = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (x⁻¹) * (Real.exp (-(t + x⁻¹)) / (t + x⁻¹))
      _ = (Real.exp (x⁻¹) * Real.exp (-(t + x⁻¹))) / (t + x⁻¹) := by ring
      _ = Real.exp (-t) / (t + x⁻¹) := by rw [hexp]
      _ = (x * Real.exp (-t)) / (1 + t * x) := by
        field_simp [hx_pos.ne', h1, h2]
        ring

/-- Regularized difference Laplace integral representation of `Real.expScaledE1`: for every
$x > 0$,
$\mathcal{E}(x) = \int_0^\infty \left(\frac{e^{-t}}{t} - \frac{e^{-t}}{t(1 + t x)}\right)\,dt$. -/
theorem expScaledE1_eq_integral_Ioi_sub {x : ℝ} (hx : 0 < x) :
    expScaledE1 x =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) / t - Real.exp (-t) / (t * (1 + t * x))) := by
  rw [expScaledE1_eq_integral_Ioi hx.le]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hden : 1 + t * x ≠ 0 := by positivity
  field_simp [ht.ne', hden]
  ring

/-- Frullani integral identity for $\log(1 + a)$: for every $a \ge 0$,
$\log(1 + a) = \int_0^\infty \frac{e^{-t} - e^{-t(1 + a)}}{t}\,dt$. -/
theorem log_one_add_eq_integral_Ioi_sub {a : ℝ} (ha : 0 ≤ a) :
    Real.log (1 + a) =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - Real.exp (-t * (1 + a))) / t := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · let F : ℝ × ℝ → ℝ := fun z ↦ Real.exp (-z.1 * (1 + z.2))
    let s : Set ℝ := Ioi (0 : ℝ)
    let uSet : Set ℝ := Ioc (0 : ℝ) a
    have hdom1 : IntegrableOn (fun z : ℝ × ℝ ↦ Real.exp (-z.1) * (1 : ℝ))
        (s ×ˢ uSet) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact integrableOn_exp_neg_zero.mul_prod
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
    have hF1 : IntegrableOn F (s ×ˢ uSet) (volume.prod volume) := by
      refine hdom1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with z hz
      simp only [F, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_one]
      have hz1 : 0 < z.1 := hz.1
      have hz2 : 0 < z.2 := hz.2.1
      exact exp_le_exp.mpr (by nlinarith)
    have hdom2 : IntegrableOn (fun z : ℝ × ℝ ↦ (1 : ℝ) * Real.exp (-z.2))
        (uSet ×ˢ s) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mul_prod
        integrableOn_exp_neg_zero
    have hF2 : IntegrableOn (fun z : ℝ × ℝ ↦ F z.swap) (uSet ×ˢ s) (volume.prod volume) := by
      refine hdom2.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with z hz
      simp only [F, Prod.swap, Real.norm_eq_abs, abs_of_pos (exp_pos _), one_mul]
      have hz1 : 0 < z.1 := hz.1.1
      have hz2 : 0 < z.2 := hz.2
      exact exp_le_exp.mpr (by nlinarith)
    have hswap : ∫ t in s, ∫ u in uSet, Real.exp (-t * (1 + u)) =
        ∫ u in uSet, ∫ t in s, Real.exp (-t * (1 + u)) := by
      rw [← setIntegral_prod F hF1, ← setIntegral_prod_swap s uSet F,
        setIntegral_prod (fun z : ℝ × ℝ ↦ F z.swap) hF2]
      rfl
    have hlhs : ∫ t in s, ∫ u in uSet, Real.exp (-t * (1 + u)) =
        ∫ t in s, (Real.exp (-t) - Real.exp (-t * (1 + a))) / t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [← intervalIntegral.integral_of_le ha_pos.le]
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) a,
          HasDerivAt (fun v : ℝ ↦ -Real.exp (-t * (1 + v)) / t)
            (Real.exp (-t * (1 + u))) u := by
        intro u _
        have hlin : HasDerivAt (fun v : ℝ ↦ -t * (1 + v)) (-t) u :=
          (((hasDerivAt_id u).const_add 1).const_mul (-t)).congr_deriv (by ring)
        have hdiv : HasDerivAt (fun v : ℝ ↦ -Real.exp (-t * (1 + v)) / t)
            (-(Real.exp (-t * (1 + u)) * (-t)) / t) u :=
          hlin.exp.neg.div_const t
        refine hdiv.congr_deriv ?_
        field_simp [ht.ne']
      have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-t * (1 + u))) volume 0 a :=
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-t * (1 + u))).intervalIntegrable 0 a
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [add_zero, mul_one]
      ring
    have hrhs : ∫ u in uSet, ∫ t in s, Real.exp (-t * (1 + u)) = Real.log (1 + a) := by
      have hinner : ∫ u in uSet, ∫ t in s, Real.exp (-t * (1 + u)) =
          ∫ u in (0 : ℝ)..a, (1 + u)⁻¹ := by
        have hcongr_u : ∫ u in uSet, ∫ t in s, Real.exp (-t * (1 + u)) =
            ∫ u in uSet, (1 + u)⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun u (hu : u ∈ Ioc 0 a) ↦ ?_
          have hcongr : ∫ t in s, Real.exp (-t * (1 + u)) =
              ∫ t in s, Real.exp (-(1 + u) * t) :=
            setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by congr 1; ring
          rw [hcongr, integral_exp_mul_Ioi (by linarith [hu.1] : -(1 + u) < 0) 0]
          simp only [mul_zero, exp_zero, neg_div, div_neg, neg_neg, one_div]
        rw [hcongr_u, ← intervalIntegral.integral_of_le ha_pos.le]
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) a,
          HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 + u)⁻¹ u := by
        intro u hu
        rw [uIcc_of_le ha_pos.le] at hu
        have h1u : 1 + u ≠ 0 := by linarith [hu.1]
        simpa using ((hasDerivAt_id u).const_add 1).log h1u
      have hint : IntervalIntegrable (fun u : ℝ ↦ (1 + u)⁻¹) volume 0 a := by
        refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
        rw [uIcc_of_le ha_pos.le] at hu
        have h1u : 1 + u ≠ 0 := by linarith [hu.1]
        exact (by fun_prop (disch := assumption) :
          ContinuousAt (fun v : ℝ ↦ (1 + v)⁻¹) u).continuousWithinAt
      rw [hinner, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_zero, log_one,
        sub_zero]
    linarith

end LaplaceRepresentations

section SmallXBounds

/-- Quadratic lower bound on $[0, \infty)$: $x - x^2 \le \mathcal{E}(x)$ for every $x \ge 0$. -/
theorem sub_sq_le_expScaledE1 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 ≤ expScaledE1 x := by
  rw [expScaledE1_eq_integral_Ioi hx]
  let g : ℝ → ℝ := fun t ↦ x * Real.exp (-t) - x ^ 2 * (t * Real.exp (-t))
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrableOn_exp_neg_zero.const_mul x).sub
      (integrableOn_mul_exp_neg_zero.const_mul (x ^ 2))
  have hg_val : ∫ t in Ioi (0 : ℝ), g t = x - x ^ 2 := by
    rw [integral_sub (integrableOn_exp_neg_zero.const_mul x)
        (integrableOn_mul_exp_neg_zero.const_mul (x ^ 2)),
      integral_const_mul, integral_const_mul, integral_exp_neg_zero,
      integral_mul_exp_neg_zero, mul_one, mul_one]
  have hle : ∫ t in Ioi (0 : ℝ), g t ≤
      ∫ t in Ioi (0 : ℝ), (x * Real.exp (-t)) / (1 + t * x) := by
    refine setIntegral_mono_on hg_int (integrableOn_mul_exp_neg_div_one_add hx)
      measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hden : 0 < 1 + t * x := by positivity
    rw [le_div_iff₀ hden]
    have hdiff : x * Real.exp (-t) - g t * (1 + t * x) = t ^ 2 * x ^ 3 * Real.exp (-t) := by
      dsimp [g]
      ring
    have hpos : 0 ≤ t ^ 2 * x ^ 3 * Real.exp (-t) := by positivity
    linarith
  linarith

/-- Linear upper bound on $[0, \infty)$: $\mathcal{E}(x) \le x$ for every $x \ge 0$. -/
theorem expScaledE1_le_self {x : ℝ} (hx : 0 ≤ x) : expScaledE1 x ≤ x := by
  rw [expScaledE1_eq_integral_Ioi hx]
  have hle : ∫ t in Ioi (0 : ℝ), (x * Real.exp (-t)) / (1 + t * x) ≤
      ∫ t in Ioi (0 : ℝ), x * Real.exp (-t) := by
    refine setIntegral_mono_on (integrableOn_mul_exp_neg_div_one_add hx)
      (integrableOn_exp_neg_zero.const_mul x) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    exact div_le_self (mul_nonneg hx (exp_pos _).le) (by nlinarith)
  rwa [integral_const_mul, integral_exp_neg_zero, mul_one] at hle

/-- Right-hand slope of `Real.expScaledE1` at the origin:
$\lim_{x \to 0^+} \frac{\mathcal{E}(x)}{x} = 1$. -/
theorem tendsto_expScaledE1_div_nhdsGT_zero :
    Filter.Tendsto (fun x : ℝ ↦ expScaledE1 x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hlow : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      ((continuousAt_const.sub continuousAt_id).tendsto).mono_left nhdsWithin_le_nhds
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [le_div_iff₀ hx]
    linarith [sub_sq_le_expScaledE1 hx.le]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [div_le_iff₀ hx, one_mul]
    exact expScaledE1_le_self hx.le

end SmallXBounds

section CalculusAndConcavity

/-- First derivative of `Real.expScaledE1` on $(0, \infty)$:
$\mathcal{E}'(x) = e^{1/x} x^{-2} \mathrm{Ei}(-1/x) + x^{-1}$. -/
theorem hasDerivAt_expScaledE1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt expScaledE1
      (Real.exp (x⁻¹) * x ^ (-2 : ℤ) * Real.cauchyExpIntegral (-x⁻¹) + x⁻¹) x := by
  have hev : expScaledE1 =ᶠ[𝓝 x]
      fun y : ℝ ↦ -Real.exp (y⁻¹) * Real.cauchyExpIntegral (-y⁻¹) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    exact expScaledE1_of_pos hy
  have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
  have hneginv : HasDerivAt (fun y : ℝ ↦ -y⁻¹) (-(-(x ^ 2)⁻¹)) x := hinv.neg
  have h1 : HasDerivAt (fun y : ℝ ↦ -Real.exp (y⁻¹)) (Real.exp (x⁻¹) * x ^ (-2 : ℤ)) x := by
    refine hinv.exp.neg.congr_deriv ?_
    simp only [zpow_neg, zpow_two]
    ring
  have hEi : HasDerivAt Real.cauchyExpIntegral (Real.exp (-x⁻¹) / (-x⁻¹)) (-x⁻¹) :=
    hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr (inv_ne_zero hx.ne'))
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.cauchyExpIntegral (-y⁻¹)) (-Real.exp (-x⁻¹) * x⁻¹) x := by
    refine (hEi.comp x hneginv).congr_deriv ?_
    field_simp [hx.ne']
  have hprod : HasDerivAt (fun y : ℝ ↦ -Real.exp (y⁻¹) * Real.cauchyExpIntegral (-y⁻¹))
      ((Real.exp (x⁻¹) * x ^ (-2 : ℤ)) * Real.cauchyExpIntegral (-x⁻¹) +
        (-Real.exp (x⁻¹)) * (-Real.exp (-x⁻¹) * x⁻¹)) x :=
    h1.mul h2
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hexp : Real.exp (x⁻¹) * Real.exp (-x⁻¹) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (Real.exp (x⁻¹) * x ^ (-2 : ℤ)) * Real.cauchyExpIntegral (-x⁻¹) +
        (-Real.exp (x⁻¹)) * (-Real.exp (-x⁻¹) * x⁻¹)
    _ = Real.exp (x⁻¹) * x ^ (-2 : ℤ) * Real.cauchyExpIntegral (-x⁻¹) +
          (Real.exp (x⁻¹) * Real.exp (-x⁻¹)) * x⁻¹ := by ring
    _ = Real.exp (x⁻¹) * x ^ (-2 : ℤ) * Real.cauchyExpIntegral (-x⁻¹) + x⁻¹ := by
      rw [hexp, one_mul]

/-- Positivity estimate $\mathrm{Ei}(-1/x) + x e^{-1/x} \ge 0$ for every $x > 0$. -/
theorem expIntegral_neg_inv_add_mul_exp_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ Real.cauchyExpIntegral (-x⁻¹) + x * Real.exp (-x⁻¹) := by
  have hxinv : 0 < x⁻¹ := inv_pos.mpr hx
  rw [cauchyExpIntegral_neg_eq_neg_expIntegralE1 hxinv]
  have hle := expIntegralE1_le_exp_neg_div hxinv
  rw [div_eq_mul_inv, inv_inv, mul_comm (Real.exp (-x⁻¹)) x] at hle
  linarith

/-- Nonnegativity of the first derivative of `Real.expScaledE1` on $(0, \infty)$. -/
theorem deriv_expScaledE1_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ deriv expScaledE1 x := by
  rw [(hasDerivAt_expScaledE1 hx).deriv]
  have hexp : Real.exp (x⁻¹) * Real.exp (-x⁻¹) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfac : Real.exp (x⁻¹) * x ^ (-2 : ℤ) * Real.cauchyExpIntegral (-x⁻¹) + x⁻¹ =
      Real.exp (x⁻¹) * x ^ (-2 : ℤ) * (Real.cauchyExpIntegral (-x⁻¹) + x * Real.exp (-x⁻¹)) := by
    have hmul : Real.exp (x⁻¹) * x ^ (-2 : ℤ) * (x * Real.exp (-x⁻¹)) =
        (Real.exp (x⁻¹) * Real.exp (-x⁻¹)) * (x ^ (-2 : ℤ) * x) := by ring
    rw [mul_add, hmul, hexp, one_mul]
    simp only [zpow_neg, zpow_two]
    field_simp [hx.ne']
  rw [hfac]
  exact mul_nonneg (mul_nonneg (exp_pos _).le (zpow_nonneg hx.le _))
    (expIntegral_neg_inv_add_mul_exp_nonneg hx)

/-- Second derivative of `Real.expScaledE1` on $(0, \infty)$:
$\mathcal{E}''(x) = -e^{1/x} x^{-4} (1 + 2x)\,\mathrm{Ei}(-1/x) - x^{-3} - x^{-2}$. -/
theorem hasDerivAt_deriv_expScaledE1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv expScaledE1)
      (-Real.exp (x⁻¹) * x ^ (-4 : ℤ) * (1 + 2 * x) * Real.cauchyExpIntegral (-x⁻¹) -
        x ^ (-3 : ℤ) - x ^ (-2 : ℤ)) x := by
  have hev : deriv expScaledE1 =ᶠ[𝓝 x]
      fun y : ℝ ↦ Real.exp (y⁻¹) * y ^ (-2 : ℤ) * Real.cauchyExpIntegral (-y⁻¹) + y⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    exact (hasDerivAt_expScaledE1 hy).deriv
  have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
  have hneginv : HasDerivAt (fun y : ℝ ↦ -y⁻¹) (-(-(x ^ 2)⁻¹)) x := hinv.neg
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (y⁻¹)) (Real.exp (x⁻¹) * (-(x ^ 2)⁻¹)) x := hinv.exp
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (-2 : ℤ)) (((-2 : ℤ) : ℝ) * x ^ (-2 - 1 : ℤ)) x :=
    hasDerivAt_zpow (-2) x (Or.inl hx.ne')
  have hEi : HasDerivAt Real.cauchyExpIntegral (Real.exp (-x⁻¹) / (-x⁻¹)) (-x⁻¹) :=
    hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr (inv_ne_zero hx.ne'))
  have h3 : HasDerivAt (fun y : ℝ ↦ Real.cauchyExpIntegral (-y⁻¹))
      ((Real.exp (-x⁻¹) / (-x⁻¹)) * (-(-(x ^ 2)⁻¹))) x := by
    refine (hEi.comp x hneginv).congr_deriv rfl
  have hsum : HasDerivAt
      (fun y : ℝ ↦ Real.exp (y⁻¹) * y ^ (-2 : ℤ) * Real.cauchyExpIntegral (-y⁻¹) + y⁻¹)
      (((Real.exp (x⁻¹) * (-(x ^ 2)⁻¹)) * x ^ (-2 : ℤ) +
          Real.exp (x⁻¹) * (((-2 : ℤ) : ℝ) * x ^ (-2 - 1 : ℤ))) *
          Real.cauchyExpIntegral (-x⁻¹) +
        (Real.exp (x⁻¹) * x ^ (-2 : ℤ)) *
          ((Real.exp (-x⁻¹) / (-x⁻¹)) * (-(-(x ^ 2)⁻¹))) +
        (-(x ^ 2)⁻¹)) x :=
    ((h1.mul h2).mul h3).add hinv
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  have hexp : Real.exp (x⁻¹) * Real.exp (-x⁻¹) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcancel : (Real.exp (x⁻¹) * x ^ (-2 : ℤ)) *
      ((Real.exp (-x⁻¹) / (-x⁻¹)) * (-(-(x ^ 2)⁻¹))) =
      (Real.exp (x⁻¹) * Real.exp (-x⁻¹)) *
        (x ^ (-2 : ℤ) * ((1 / (-x⁻¹)) * (-(-(x ^ 2)⁻¹)))) := by ring
  rw [hcancel, hexp, one_mul]
  simp only [show (-2 - 1 : ℤ) = -3 by rfl, zpow_neg, zpow_ofNat, Int.cast_neg, Int.cast_ofNat]
  field_simp [hx.ne']
  ring

private lemma integrableOn_two_mul_exp_neg_div_cube {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (2 * t * Real.exp (-t)) / (1 + t * x) ^ 3) (Ioi 0) := by
  refine (integrableOn_mul_exp_neg_zero.const_mul 2).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hden : 1 ≤ (1 + t * x) ^ 3 := one_le_pow₀ (by nlinarith)
  have hpos : 0 < (1 + t * x) ^ 3 := by positivity
  have hnum : 0 ≤ 2 * t * Real.exp (-t) := by positivity
  have hdiv : 0 ≤ (2 * t * Real.exp (-t)) / (1 + t * x) ^ 3 := div_nonneg hnum hpos.le
  simp only [Real.norm_eq_abs, abs_of_nonneg hdiv]
  calc (2 * t * Real.exp (-t)) / (1 + t * x) ^ 3
    _ ≤ (2 * t * Real.exp (-t)) / 1 := div_le_div_of_nonneg_left hnum zero_lt_one hden
    _ = 2 * (t * Real.exp (-t)) := by ring

/-- Integral representation of the second derivative of `Real.expScaledE1` on $(0, \infty)$:
$\mathcal{E}''(x) = -\int_0^\infty \frac{2 t e^{-t}}{(1 + t x)^3}\,dt$. -/
theorem secondDeriv_expScaledE1_eq_integral_Ioi {x : ℝ} (hx : 0 < x) :
    deriv^[2] expScaledE1 x =
      -∫ t in Set.Ioi (0 : ℝ), (2 * t * Real.exp (-t)) / (1 + t * x) ^ 3 := by
  change deriv (deriv expScaledE1) x = _
  rw [(hasDerivAt_deriv_expScaledE1 hx).deriv]
  have hlead : -Real.exp (x⁻¹) * x ^ (-4 : ℤ) * (1 + 2 * x) * Real.cauchyExpIntegral (-x⁻¹) =
      (x ^ (-4 : ℤ) * (1 + 2 * x)) * expScaledE1 x := by
    rw [expScaledE1_of_pos hx]
    ring
  rw [hlead, expScaledE1_eq_integral_Ioi hx.le, ← integral_const_mul]
  let A : ℝ := x ^ (-2 : ℤ) + 2 * x⁻¹
  let B : ℝ := x ^ (-3 : ℤ) + x ^ (-2 : ℤ)
  let H : ℝ → ℝ := fun t ↦ -Real.exp (-t) * ((A * t + B) / (1 + t * x) ^ 2)
  let f₁ : ℝ → ℝ := fun t ↦ (x ^ (-4 : ℤ) * (1 + 2 * x)) * ((x * Real.exp (-t)) / (1 + t * x))
  let f₂ : ℝ → ℝ := fun t ↦ (2 * t * Real.exp (-t)) / (1 + t * x) ^ 3
  have hf₁_int : IntegrableOn f₁ (Ioi 0) :=
    (integrableOn_mul_exp_neg_div_one_add hx.le).const_mul _
  have hf₂_int : IntegrableOn f₂ (Ioi 0) := integrableOn_two_mul_exp_neg_div_cube hx
  have hH_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt H (f₁ t + f₂ t) t := by
    intro t (ht : 0 ≤ t)
    have hden : 1 + t * x ≠ 0 := by positivity
    have hexp_d : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t :=
      (hasDerivAt_neg t).exp.neg.congr_deriv (by ring)
    have hnum_d : HasDerivAt (fun u : ℝ ↦ A * u + B) A t :=
      (((hasDerivAt_id t).const_mul A).add_const B).congr_deriv (by simp)
    have hden_d : HasDerivAt (fun u : ℝ ↦ (1 + u * x) ^ 2) (2 * (1 + t * x) * x) t :=
      ((((hasDerivAt_id t).mul_const x).const_add 1).pow 2).congr_deriv (by simp)
    have hquot_d : HasDerivAt (fun u : ℝ ↦ (A * u + B) / (1 + u * x) ^ 2)
        ((A * (1 + t * x) ^ 2 - (A * t + B) * (2 * (1 + t * x) * x)) / ((1 + t * x) ^ 2) ^ 2)
        t :=
      hnum_d.div hden_d (pow_ne_zero 2 hden)
    refine (hexp_d.mul hquot_d).congr_deriv ?_
    dsimp only [A, B, f₁, f₂]
    simp only [zpow_neg, zpow_ofNat]
    field_simp [hx.ne', hden]
    ring
  have hH_tendsto : Tendsto H atTop (𝓝 0) := by
    have hmaj : Tendsto (fun t : ℝ ↦ A * (t ^ 1 * Real.exp (-t)) + B * Real.exp (-t))
        atTop (𝓝 0) := by
      have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul A
      have h2 := tendsto_exp_neg_atTop_nhds_zero.const_mul B
      simpa using h1.add h2
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hden1 : 1 ≤ (1 + t * x) ^ 2 := one_le_pow₀ (by nlinarith)
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos (-t)), abs_div,
      abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    calc Real.exp (-t) * ((A * t + B) / (1 + t * x) ^ 2)
      _ ≤ Real.exp (-t) * ((A * t + B) / 1) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) zero_lt_one hden1) (exp_pos _).le
      _ = A * (t ^ 1 * Real.exp (-t)) + B * Real.exp (-t) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv (hf₁_int.add hf₂_int) hH_tendsto
  have hH0 : H 0 = -(x ^ (-3 : ℤ) + x ^ (-2 : ℤ)) := by
    dsimp only [H, B]
    simp
  rw [integral_add hf₁_int hf₂_int, hH0, sub_neg_eq_add] at hftc
  linarith

/-- Strict negativity of the second derivative of `Real.expScaledE1` on $(0, \infty)$. -/
theorem secondDeriv_expScaledE1_neg {x : ℝ} (hx : 0 < x) :
    deriv^[2] expScaledE1 x < 0 := by
  rw [secondDeriv_expScaledE1_eq_integral_Ioi hx, neg_lt_zero]
  let f₂ : ℝ → ℝ := fun t ↦ (2 * t * Real.exp (-t)) / (1 + t * x) ^ 3
  have hf₂_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < f₂ t := fun t (ht : 0 < t) ↦
    div_pos (mul_pos (mul_pos two_pos ht) (exp_pos _)) (pow_pos (by positivity) 3)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_two_mul_exp_neg_div_cube hx)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hf₂_pos t ht).le
  · have hsup : Function.support f₂ ∩ Ioi 0 = Ioi 0 :=
      Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf₂_pos t h).ne', h⟩⟩
    rw [hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- Nonpositivity of the second derivative of `Real.expScaledE1` on $(0, \infty)$. -/
theorem secondDeriv_expScaledE1_nonpos {x : ℝ} (hx : 0 < x) :
    deriv^[2] expScaledE1 x ≤ 0 :=
  (secondDeriv_expScaledE1_neg hx).le

/-- Strict positivity of the first derivative of `Real.expScaledE1` on $(0, \infty)$. -/
theorem deriv_expScaledE1_pos {x : ℝ} (hx : 0 < x) :
    0 < deriv expScaledE1 x := by
  have hanti : StrictAntiOn (deriv expScaledE1) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun y hy ↦
      (hasDerivAt_deriv_expScaledE1 hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Ioi] at hy
    exact secondDeriv_expScaledE1_neg hy
  have hlt : deriv expScaledE1 (x + 1) < deriv expScaledE1 x :=
    hanti hx (by linarith : 0 < x + 1) (by linarith)
  exact lt_of_le_of_lt (deriv_expScaledE1_nonneg (by linarith)) hlt

/-- Right-continuity of `Real.expScaledE1` at $x = 0$ on $[0, \infty)$. -/
theorem continuousWithinAt_expScaledE1_zero :
    ContinuousWithinAt expScaledE1 (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, expScaledE1_of_nonpos le_rfl]
  have hlow : Tendsto (fun x : ℝ ↦ x - x ^ 2) (𝓝[≥] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ x - x ^ 2) (𝓝[≥] 0) (𝓝 (0 - 0 ^ 2)) :=
      ((continuousAt_id.sub (continuousAt_id.pow 2)).tendsto).mono_left nhdsWithin_le_nhds
    simpa using h
  have hhigh : Tendsto (fun x : ℝ ↦ x) (𝓝[≥] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
    exact sub_sq_le_expScaledE1 hx
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
    exact expScaledE1_le_self hx

/-- Continuity of `Real.expScaledE1` on $[0, \infty)$. -/
theorem continuousOn_expScaledE1_Ici : ContinuousOn expScaledE1 (Set.Ici 0) := by
  intro x (hx : 0 ≤ x)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact continuousWithinAt_expScaledE1_zero
  · exact (hasDerivAt_expScaledE1 hx_pos).continuousAt.continuousWithinAt

/-- Strict monotonicity of `Real.expScaledE1` on $[0, \infty)$. -/
theorem strictMonoOn_expScaledE1 : StrictMonoOn expScaledE1 (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_expScaledE1_Ici fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_expScaledE1_pos hx

/-- Strict concavity of `Real.expScaledE1` on $[0, \infty)$. -/
theorem strictConcaveOn_expScaledE1 : StrictConcaveOn ℝ (Set.Ici 0) expScaledE1 := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) continuousOn_expScaledE1_Ici fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact secondDeriv_expScaledE1_neg hx

/-- Concavity of `Real.expScaledE1` on $[0, \infty)$. -/
theorem concaveOn_expScaledE1 : ConcaveOn ℝ (Set.Ici 0) expScaledE1 :=
  strictConcaveOn_expScaledE1.concaveOn

end CalculusAndConcavity

section Witnesses

/-- Concrete evaluation at $x = 0$: `Real.expScaledE1 0 = 0`. -/
theorem expScaledE1_zero : expScaledE1 0 = 0 :=
  expScaledE1_of_nonpos le_rfl

/-- Concrete evaluation at $x = -1$: `Real.expScaledE1 (-1) = 0`. -/
theorem expScaledE1_neg_one : expScaledE1 (-1) = 0 :=
  expScaledE1_of_nonpos (by norm_num)

/-- Concrete evaluation at $x = 1$: `Real.expScaledE1 1 = Real.exp 1 * Real.expIntegralE1 1`. -/
theorem expScaledE1_one : expScaledE1 1 = Real.exp 1 * Real.expIntegralE1 1 := by
  simpa using expScaledE1_eq_exp_mul_expIntegralE1 zero_lt_one

/-- Concrete positivity witness at $x = 1$: `0 < Real.expScaledE1 1`. -/
theorem expScaledE1_one_pos : 0 < expScaledE1 1 :=
  expScaledE1_pos zero_lt_one

/-- Concrete upper bound witness at $x = 1$: `Real.expScaledE1 1 < 1`. -/
theorem expScaledE1_one_lt_one : expScaledE1 1 < 1 := by
  rw [expScaledE1_eq_integral_Ioi zero_le_one, ← sub_pos]
  have hsub : 1 - ∫ t in Ioi (0 : ℝ), (1 * Real.exp (-t)) / (1 + t * 1) =
      ∫ t in Ioi (0 : ℝ), (t * Real.exp (-t)) / (1 + t) := by
    have hdiff : ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - (1 * Real.exp (-t)) / (1 + t * 1)) =
        ∫ t in Ioi (0 : ℝ), (t * Real.exp (-t)) / (1 + t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hden : 1 + t ≠ 0 := by positivity
      field_simp [hden]
      ring
    rw [integral_sub integrableOn_exp_neg_zero (integrableOn_mul_exp_neg_div_one_add zero_le_one),
      integral_exp_neg_zero] at hdiff
    exact hdiff
  rw [hsub]
  let g : ℝ → ℝ := fun t ↦ (t * Real.exp (-t)) / (1 + t)
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine integrableOn_mul_exp_neg_zero.mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hden : 1 ≤ 1 + t := by linarith
    have hpos : 0 < 1 + t := by positivity
    have hnum : 0 ≤ t * Real.exp (-t) := mul_nonneg ht.le (exp_pos _).le
    have hdiv : 0 ≤ (t * Real.exp (-t)) / (1 + t) := div_nonneg hnum hpos.le
    simp only [g, Real.norm_eq_abs, abs_of_nonneg hdiv]
    exact div_le_self hnum hden
  have hg_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < g t := fun t (ht : 0 < t) ↦
    div_pos (mul_pos ht (exp_pos _)) (by positivity)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hg_int).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hg_pos t ht).le
  · have hsup : Function.support g ∩ Ioi 0 = Ioi 0 :=
      Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hg_pos t h).ne', h⟩⟩
    rw [hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- Concrete strict concavity witness on $(0, \infty)$:
`(1 / 2 : ℝ) * expScaledE1 1 + (1 / 2 : ℝ) * expScaledE1 3 < expScaledE1 2`. -/
theorem expScaledE1_midpoint_gt :
    (1 / 2 : ℝ) * expScaledE1 1 + (1 / 2 : ℝ) * expScaledE1 3 < expScaledE1 2 := by
  have h := strictConcaveOn_expScaledE1.2
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (show (3 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (by norm_num : (1 : ℝ) ≠ 3)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [smul_eq_mul, show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2 by norm_num] using h

end Witnesses

end Real
