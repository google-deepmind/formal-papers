/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cosine Integral Representation and Uniform Growth Bounds for Mittag-Leffler Functions

Establishes the real-line cosine integral representation of the one-parameter Mittag-Leffler
function $E_\alpha(-x^\alpha)$ for $0 < \alpha < 2$ and $x \ge 0$ (and $E_\alpha(-|x|^\alpha)$
for all $x \in \mathbb{R}$), its decay at $+\infty$, and bounds uniform in $t$ on
$t^{\alpha - 1} |E_{\alpha, \alpha}(-t^\alpha)|$ for $0 < \alpha \le 2$.

The integral representation is proved by combining Cauchy's integral formula on the strip
$[-R, R] \times [-\pi/2, \pi/2]$ with Lerch's Laplace uniqueness theorem.

## Main declarations

- `Real.integrableOn_mittagLeffler_cosineKernel`: half-line integrability of the cosine kernel
  $t^{\alpha - 1} \cos(x t) / (1 + 2 t^\alpha \cos(\pi \alpha / 2) + t^{2\alpha})$ for
  $0 < \alpha < 2$.
- `Real.mittagLefflerOne_neg_rpow_eq_integral`: cosine integral representation of
  $E_\alpha(-x^\alpha)$ for $0 < \alpha < 2$ and $x \ge 0$.
- `Real.mittagLefflerOne_neg_abs_rpow_eq_integral`: even extension $E_\alpha(-|x|^\alpha)$ for all
  $x \in \mathbb{R}$.
- `Real.tendsto_mittagLefflerOne_neg_rpow_atTop`: decay $E_\alpha(-x^\alpha) \to 0$ as
  $x \to +\infty$ for $0 < \alpha < 2$.
- `Real.exists_bound_rpow_mul_abs_mittagLeffler_self_of_ge_one`: bound uniform in $t \ge 1$ on
  $t^{\alpha - 1} |E_{\alpha, \alpha}(-t^\alpha)|$ for each $0 < \alpha \le 2$.
- `Real.exists_bound_rpow_mul_abs_mittagLeffler_self`: bound uniform in $t \ge 0$ on
  $t^{\alpha - 1} |E_{\alpha, \alpha}(-t^\alpha)|$ for each $1 \le \alpha \le 2$.

## References

* Uyen Le, Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the
  periodic domain via Mittag-Leffler's function*, arXiv:2101.02269 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexOrder Real Topology

namespace Real

/-! ### Kernel Positivity and Integrability -/

private lemma ml_quad_denom_ge_sin_sq {α : ℝ} (u : ℝ) :
    Real.sin (Real.pi * α / 2) ^ 2 ≤
      1 + 2 * u * Real.cos (Real.pi * α / 2) + u ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * α / 2)
  have hsq : 0 ≤ (u + Real.cos (Real.pi * α / 2)) ^ 2 := sq_nonneg _
  linarith

private lemma ml_quad_denom_ge_mul_sin_sq {α : ℝ} (u : ℝ) :
    u ^ 2 * Real.sin (Real.pi * α / 2) ^ 2 ≤
      1 + 2 * u * Real.cos (Real.pi * α / 2) + u ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * α / 2)
  have hsq : 0 ≤ (u * Real.cos (Real.pi * α / 2) + 1) ^ 2 := sq_nonneg _
  nlinarith

private lemma sin_pi_mul_div_two_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < Real.sin (Real.pi * α / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma continuousOn_ml_quad_denom (α : ℝ) :
    ContinuousOn
      (fun t : ℝ ↦ 1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))
      (Set.Ioi 0) :=
  (continuousOn_const.add ((ContinuousOn.rpow_const continuousOn_id
    fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').const_mul 2 |>.mul continuousOn_const)).add
    (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')

private lemma ml_quad_denom_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {t : ℝ} (ht0 : 0 < t) :
    0 < 1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α) := by
  have hpow : t ^ (2 * α) = (t ^ α) ^ 2 := by
    rw [mul_comm, Real.rpow_mul ht0.le, Real.rpow_two]
  rw [hpow]
  linarith [ml_quad_denom_ge_sin_sq (α := α) (t ^ α),
    sq_pos_of_pos (sin_pi_mul_div_two_pos hα0 hα2)]

private lemma continuousOn_mittagLeffler_baseKernel {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ContinuousOn
      (fun t : ℝ ↦ t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)))
      (Set.Ioi 0) :=
  ContinuousOn.div
    (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')
    (continuousOn_ml_quad_denom α)
    (fun _ ht ↦ (ml_quad_denom_pos hα0 hα2 (mem_Ioi.mp ht)).ne')

private lemma integrableOn_mittagLeffler_baseKernel {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)))
      (Set.Ioi 0) := by
  have hsin : 0 < Real.sin (Real.pi * α / 2) := sin_pi_mul_div_two_pos hα0 hα2
  have hsin2 : 0 < Real.sin (Real.pi * α / 2) ^ 2 := sq_pos_of_pos hsin
  have hmeas_fun := continuousOn_mittagLeffler_baseKernel hα0 hα2
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)))
      (Set.Ioc 0 1) := by
    have hdom : IntegrableOn
        (fun t : ℝ ↦ (Real.sin (Real.pi * α / 2) ^ 2)⁻¹ * t ^ (α - 1)) (Set.Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1).const_mul _
    refine hdom.mono' (hmeas_fun.mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hpow : t ^ (2 * α) = (t ^ α) ^ 2 := by
      rw [mul_comm, Real.rpow_mul ht0.le, Real.rpow_two]
    have hden : Real.sin (Real.pi * α / 2) ^ 2 ≤
        1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α) := by
      rw [hpow]; exact ml_quad_denom_ge_sin_sq (t ^ α)
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_pos_of_pos ht0 _).le (by linarith)),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hsin2 hden) (Real.rpow_pos_of_pos ht0 _).le
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)))
      (Set.Ioi 1) := by
    have hdom : IntegrableOn
        (fun t : ℝ ↦ (Real.sin (Real.pi * α / 2) ^ 2)⁻¹ * t ^ (-α - 1)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hdom.mono'
      (hmeas_fun.mono (Ioi_subset_Ioi zero_le_one) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    have hpow : t ^ (2 * α) = (t ^ α) ^ 2 := by
      rw [mul_comm, Real.rpow_mul ht0.le, Real.rpow_two]
    have hden : (t ^ α) ^ 2 * Real.sin (Real.pi * α / 2) ^ 2 ≤
        1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α) := by
      rw [hpow]; exact ml_quad_denom_ge_mul_sin_sq (t ^ α)
    have hden_pos : 0 < (t ^ α) ^ 2 * Real.sin (Real.pi * α / 2) ^ 2 := by
      positivity [Real.rpow_pos_of_pos ht0 α]
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_pos_of_pos ht0 _).le (by linarith))]
    calc t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))
        ≤ t ^ (α - 1) / ((t ^ α) ^ 2 * Real.sin (Real.pi * α / 2) ^ 2) :=
          div_le_div_of_nonneg_left (Real.rpow_pos_of_pos ht0 _).le hden_pos hden
      _ = (Real.sin (Real.pi * α / 2) ^ 2)⁻¹ * t ^ (-α - 1) := by
          rw [← hpow, div_eq_mul_inv, mul_inv, mul_comm (t ^ (2 * α))⁻¹, ← mul_assoc, mul_comm,
            ← mul_assoc, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
          ring_nf
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hint1.union hint2

/-- Half-line integrability of the Mittag-Leffler cosine integral kernel for $0 < \alpha < 2$ and
every $x \in \mathbb{R}$. -/
theorem integrableOn_mittagLeffler_cosineKernel {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (x : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦
        t ^ (α - 1) * Real.cos (x * t) /
          (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)))
      (Set.Ioi 0) := by
  refine (integrableOn_mittagLeffler_baseKernel hα0 hα2).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ContinuousOn.div
      ((ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
        (by fun_prop))
      (continuousOn_ml_quad_denom α)
      (fun _ ht ↦ (ml_quad_denom_pos hα0 hα2 (mem_Ioi.mp ht)).ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hpow : t ^ (2 * α) = (t ^ α) ^ 2 := by
      rw [mul_comm, Real.rpow_mul ht0.le, Real.rpow_two]
    have hden_pos : 0 < 1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α) := by
      rw [hpow]
      linarith [ml_quad_denom_ge_sin_sq (α := α) (t ^ α),
        sq_pos_of_pos (sin_pi_mul_div_two_pos hα0 hα2)]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.rpow_pos_of_pos ht0 _).le (Real.abs_cos_le_one _)) hden_pos.le

/-! ### Value at Zero and Strip Residue Evaluation of the Kernel Laplace Transform -/

private lemma integral_mittagLeffler_cosineKernel_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (2 / Real.pi) * Real.sin (Real.pi * α / 2) *
      (∫ t in Set.Ioi (0 : ℝ),
        t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))) = 1 := by
  set θ : ℝ := Real.pi * α / 2
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθπ : θ < Real.pi := by dsimp [θ]; nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  let F : ℝ → ℝ := fun t ↦ (α * Real.sin θ)⁻¹ * Real.arctan ((t ^ α + Real.cos θ) / Real.sin θ)
  have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp ?_)
    exact (((Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα0.le).continuousAt.add
      continuousAt_const).div_const _)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos θ + t ^ (2 * α))) t := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hd1 : HasDerivAt (fun u : ℝ ↦ (u ^ α + Real.cos θ) / Real.sin θ)
        (α * t ^ (α - 1) / Real.sin θ) t := by
      simpa using ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).add_const (Real.cos θ)).div_const
        (Real.sin θ)
    have hd2 := (hd1.arctan).const_mul (α * Real.sin θ)⁻¹
    refine hd2.congr_deriv ?_
    have hpow : t ^ (2 * α) = (t ^ α) ^ 2 := by
      rw [mul_comm, Real.rpow_mul ht0.le, Real.rpow_two]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hden_eq : Real.sin θ ^ 2 + (t ^ α + Real.cos θ) ^ 2 =
        1 + 2 * t ^ α * Real.cos θ + t ^ (2 * α) := by
      rw [hpow]; linear_combination hsc
    have hden_ne : 1 + 2 * t ^ α * Real.cos θ + t ^ (2 * α) ≠ 0 := by
      rw [← hden_eq]; positivity
    have h1_add : 1 + ((t ^ α + Real.cos θ) / Real.sin θ) ^ 2 =
        (1 + 2 * t ^ α * Real.cos θ + t ^ (2 * α)) / Real.sin θ ^ 2 := by
      rw [← hden_eq]; field_simp [hsin.ne']
    rw [h1_add]
    field_simp [hα0.ne', hsin.ne', hden_ne]
  have hlim : Tendsto F atTop (𝓝 ((α * Real.sin θ)⁻¹ * (Real.pi / 2))) := by
    refine tendsto_const_nhds.mul
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_)
    exact (Filter.Tendsto.atTop_add (tendsto_rpow_atTop hα0) tendsto_const_nhds).atTop_mul_const
      (inv_pos.mpr hsin)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
    (integrableOn_mittagLeffler_baseKernel hα0 hα2) hlim
  have hF0 : F 0 = (α * Real.sin θ)⁻¹ * (Real.pi / 2 - θ) := by
    dsimp only [F]
    rw [Real.zero_rpow hα0.ne', zero_add]
    have hcot : Real.cos θ / Real.sin θ = Real.tan (Real.pi / 2 - θ) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    rw [hcot, Real.arctan_tan (by linarith) (by linarith)]
  rw [hF0] at hftc
  rw [hftc]
  calc (2 / Real.pi) * Real.sin θ *
          ((α * Real.sin θ)⁻¹ * (Real.pi / 2) - (α * Real.sin θ)⁻¹ * (Real.pi / 2 - θ))
      = ((2 * θ / Real.pi) * Real.sin θ) * (α * Real.sin θ)⁻¹ := by ring
    _ = (α * Real.sin θ) * (α * Real.sin θ)⁻¹ := by
          have hθ_eq : 2 * θ / Real.pi = α := by
            dsimp only [θ]
            calc 2 * (Real.pi * α / 2) / Real.pi = α * (Real.pi / Real.pi) := by ring
              _ = α := by rw [div_self Real.pi_ne_zero, mul_one]
          rw [hθ_eq]
    _ = 1 := mul_inv_cancel₀ (mul_ne_zero hα0.ne' hsin.ne')

private lemma integral_exp_neg_mul_cos_Ioi {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(s * x)) * Real.cos (x * t)) = s / (s ^ 2 + t ^ 2) := by
  have hden : s ^ 2 + t ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦
    Real.exp (-(s * x)) * (-s * Real.cos (x * t) + t * Real.sin (x * t)) / (s ^ 2 + t ^ 2)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (Real.exp (-(s * x)) * Real.cos (x * t)) x := by
    intro x _
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(s * u))) (-s * Real.exp (-(s * x))) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -(s * u)) (-s) x :=
        ((hasDerivAt_id x).const_mul s).neg.congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    have hd_arg : HasDerivAt (fun u : ℝ ↦ u * t) t x := by
      simpa using (hasDerivAt_id x).mul_const t
    have hd_trig : HasDerivAt (fun u : ℝ ↦ -s * Real.cos (u * t) + t * Real.sin (u * t))
        (-s * (-Real.sin (x * t) * t) + t * (Real.cos (x * t) * t)) x :=
      (hd_arg.cos.const_mul (-s)).add (hd_arg.sin.const_mul t)
    refine ((hd_exp.mul hd_trig).div_const (s ^ 2 + t ^ 2)).congr_deriv ?_
    field_simp [hden]
    ring
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * Real.cos (x * t)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hb : ∀ x : ℝ, |F x| ≤ ((s + |t|) / (s ^ 2 + t ^ 2)) * Real.exp (-s * x) := by
      intro x
      dsimp only [F]
      rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < s ^ 2 + t ^ 2), ← neg_mul]
      have htri : |-s * Real.cos (x * t) + t * Real.sin (x * t)| ≤ s + |t| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, abs_of_pos hs, abs_mul]
        nlinarith [Real.abs_cos_le_one (x * t), Real.abs_sin_le_one (x * t), abs_nonneg t]
      calc Real.exp (-s * x) * |-s * Real.cos (x * t) + t * Real.sin (x * t)| / (s ^ 2 + t ^ 2)
          ≤ Real.exp (-s * x) * (s + |t|) / (s ^ 2 + t ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le) (by positivity)
        _ = ((s + |t|) / (s ^ 2 + t ^ 2)) * Real.exp (-s * x) := by ring
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ ((s + |t|) / (s ^ 2 + t ^ 2)) * Real.exp (-s * x))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x) ?_
    have h0 := (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -s < 0) tendsto_id)).const_mul
      ((s + |t|) / (s ^ 2 + t ^ 2))
    rw [mul_zero] at h0
    exact h0.congr fun _ ↦ rfl
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (Continuous.continuousWithinAt (by dsimp [F]; fun_prop)) hderiv hint hlim
  dsimp only [F] at hftc
  simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero,
    add_zero, one_mul, zero_sub] at hftc
  rw [hftc]; ring

private lemma norm_exp_mul_add_one_ge_sin {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {w : ℂ} (hw : |w.im| ≤ Real.pi / 2) :
    Real.sin (Real.pi * α / 2) ≤ ‖Complex.exp ((α : ℂ) * w) + 1‖ := by
  have hsin : 0 < Real.sin (Real.pi * α / 2) := sin_pi_mul_div_two_pos hα0 hα2
  have hrew : Complex.exp ((α : ℂ) * w) =
      ((Real.exp (α * w.re) : ℝ) : ℂ) *
        (Real.cos (α * w.im) + Real.sin (α * w.im) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      show (α : ℂ) * ((w.im : ℂ) * Complex.I) = (((α * w.im : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hnsq : ‖Complex.exp ((α : ℂ) * w) + 1‖ ^ 2 =
      1 + 2 * Real.exp (α * w.re) * Real.cos (α * w.im) + Real.exp (α * w.re) ^ 2 := by
    rw [hrew, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.I_re, Complex.I_im, mul_one, Complex.one_re, Complex.add_im,
      Complex.mul_im, add_zero, Complex.one_im]
    have hsc := Real.sin_sq_add_cos_sq (α * w.im)
    nlinarith
  have hcos_ge : Real.cos (Real.pi * α / 2) ≤ Real.cos (α * w.im) := by
    rw [← Real.cos_abs (α * w.im), abs_mul, abs_of_pos hα0]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by nlinarith)
  have hsq : Real.sin (Real.pi * α / 2) ^ 2 ≤ ‖Complex.exp ((α : ℂ) * w) + 1‖ ^ 2 := by
    rw [hnsq]
    have h1 := ml_quad_denom_ge_sin_sq (α := α) (Real.exp (α * w.re))
    have hexp_pos : 0 < Real.exp (α * w.re) := Real.exp_pos _
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((α : ℂ) * w) + 1)]

private lemma integral_mittagLeffler_cosineKernel_laplace {α s : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hs : 0 < s) :
    (2 / Real.pi) * Real.sin (Real.pi * α / 2) *
      (∫ t in Set.Ioi (0 : ℝ),
        (t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))) *
          (s / (s ^ 2 + t ^ 2))) =
      s ^ (α - 1) / (s ^ α + 1) := by
  have hsin : 0 < Real.sin (Real.pi * α / 2) := sin_pi_mul_div_two_pos hα0 hα2
  let g : ℂ → ℂ := fun w ↦
    (s : ℂ) * Complex.exp ((α : ℂ) * w) / (Complex.exp ((α : ℂ) * w) + 1)
  let D : ℂ → ℂ := fun w ↦ (s : ℂ) ^ 2 - Complex.exp (2 * w)
  let H : ℂ → ℂ := fun w ↦ g w / D w
  let w₀ : ℂ := (Real.log s : ℂ)
  have hD_diff : Differentiable ℂ D := by dsimp [D]; fun_prop
  have hD_zero : D w₀ = 0 := by
    dsimp [D, w₀]
    rw [show (2 : ℂ) * (Real.log s : ℂ) = ((Real.log s * 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_mul, Real.exp_log hs, Real.rpow_two]
    push_cast; ring
  have hD_deriv : HasDerivAt D (-2 * (s : ℂ) ^ 2) w₀ := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 w₀ := by
      simpa using (hasDerivAt_id w₀).const_mul (2 : ℂ)
    have h2 := (hasDerivAt_const w₀ ((s : ℂ) ^ 2)).sub h1.cexp
    refine h2.congr_deriv ?_
    dsimp [w₀]
    rw [show (2 : ℂ) * (Real.log s : ℂ) = ((Real.log s * 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_mul, Real.exp_log hs, Real.rpow_two]
    push_cast; ring
  let Q : ℂ → ℂ := dslope D w₀
  have hQ_diff : Differentiable ℂ Q := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hD_diff.differentiableOn
  have hQ_w₀ : Q w₀ = -2 * (s : ℂ) ^ 2 := by
    dsimp [Q]; rw [dslope_same]; exact hD_deriv.deriv
  have hD_strip_ne : ∀ w : ℂ, |w.im| ≤ Real.pi / 2 → w ≠ w₀ → D w ≠ 0 := by
    intro w hw hne h0
    apply hne
    have heq : Complex.exp (2 * w) = (s : ℂ) ^ 2 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) heq
    rw [Complex.norm_exp, show (2 * w).re = 2 * w.re by simp, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hs.le, ← Real.exp_log hs, ← Real.rpow_two,
      ← Real.exp_mul, mul_comm (Real.log s) 2] at hnorm
    have hre : w.re = Real.log s := by linarith [Real.exp_injective hnorm]
    have hexp_im : Complex.exp (((2 * w.im : ℝ) : ℂ) * Complex.I) = 1 := by
      have hw_eq : 2 * w = ((Real.log s * 2 : ℝ) : ℂ) + ((2 * w.im : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im w, hre]
        push_cast; ring
      rw [hw_eq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_mul, Real.exp_log hs,
        Real.rpow_two] at heq
      have hs2_ne : ((s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      apply mul_left_cancel₀ hs2_ne
      simpa using heq
    have hcos1 : Real.cos (2 * w.im) = 1 := by
      have := congrArg Complex.re hexp_im
      rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re] at this
    have him : w.im = 0 := by
      by_contra him0
      have habs_pos : 0 < 2 * |w.im| := by positivity [abs_pos.mpr him0]
      have habs_le : 2 * |w.im| ≤ Real.pi := by linarith
      have hlt1 : Real.cos (2 * |w.im|) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨habs_pos.le, habs_le⟩ habs_pos
      have h2abs : 2 * |w.im| = |2 * w.im| := by
        rw [abs_mul, abs_of_pos (two_pos (α := ℝ))]
      rw [h2abs, Real.cos_abs, Real.cos_zero] at hlt1
      linarith
    exact Complex.ext (by simpa [w₀] using hre) (by simpa [w₀] using him)
  have hrect_eq : ∀ R : ℝ, |Real.log s| + 1 < R →
      (∫ u : ℝ in (-R)..R, H ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I)) -
        (∫ u : ℝ in (-R)..R, H ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-(Real.pi / 2))..(Real.pi / 2),
          H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        -(Real.pi : ℂ) * Complex.I * ((s ^ (α - 1) / (s ^ α + 1) : ℝ) : ℂ) := by
    intro R hR
    have ha : -R < Real.log s := by linarith [neg_le_abs (Real.log s)]
    have hb : Real.log s < R := by linarith [le_abs_self (Real.log s)]
    let F : ℂ → ℂ := fun w ↦ g w / Q w
    have hQ_ne : ∀ w ∈ (Icc (-R) R) ×ℂ (Icc (-(Real.pi / 2)) (Real.pi / 2)), Q w ≠ 0 := by
      intro w hw
      by_cases hww : w = w₀
      · rw [hww, hQ_w₀]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs.ne'))
      · dsimp [Q]
        rw [dslope_of_ne _ hww, slope_def_field, hD_zero, sub_zero]
        exact div_ne_zero (hD_strip_ne w (abs_le.mpr hw.2) hww) (sub_ne_zero.mpr hww)
    have hF_diff : ∀ w ∈ (Icc (-R) R) ×ℂ (Icc (-(Real.pi / 2)) (Real.pi / 2)),
        DifferentiableAt ℂ F w := by
      intro w hw
      have hden_ne : Complex.exp ((α : ℂ) * w) + 1 ≠ 0 := by
        intro h0
        have := norm_exp_mul_add_one_ge_sin hα0 hα2 (abs_le.mpr hw.2)
        rw [h0, norm_zero] at this
        linarith
      have hg_diff : DifferentiableAt ℂ g w :=
        ((Differentiable.differentiableAt (by fun_prop)).div
          (Differentiable.differentiableAt (by fun_prop)) hden_ne)
      exact hg_diff.div (hQ_diff w) (hQ_ne w hw)
    have hrew : ∀ w : ℂ, w ≠ w₀ → H w = (w - w₀)⁻¹ • F w := by
      intro w hne
      dsimp only [H, F, Q]
      rw [smul_eq_mul, dslope_of_ne _ hne, slope_def_field, hD_zero, sub_zero]
      have hsub : w - w₀ ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub]
    have hbot : ∀ u : ℝ, H ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) =
        (((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) - w₀)⁻¹ •
          F ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) :=
      fun u ↦ hrew _ fun h ↦ by
        have := congrArg Complex.im h; simp [w₀, Real.pi_ne_zero] at this
    have htop : ∀ u : ℝ, H ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        (((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) - w₀)⁻¹ •
          F ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) :=
      fun u ↦ hrew _ fun h ↦ by
        have := congrArg Complex.im h; simp [w₀, Real.pi_ne_zero] at this
    have hright : ∀ y : ℝ, H ((R : ℂ) + (y : ℂ) * Complex.I) =
        (((R : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ • F ((R : ℂ) + (y : ℂ) * Complex.I) :=
      fun y ↦ hrew _ fun h ↦ hb.ne' (by simpa [w₀] using congrArg Complex.re h)
    have hleft : ∀ y : ℝ, H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        ((((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ •
          F (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
      fun y ↦ hrew _ fun h ↦ ha.ne (by simpa [w₀] using congrArg Complex.re h)
    simp_rw [hbot, htop, hright, hleft]
    have hcif := Complex.integral_boundary_rect_sub_inv_smul (E := ℂ) (F := F) (s₀ := w₀)
      (ha := by dsimp [w₀]; exact ha) (hb := by dsimp [w₀]; exact hb)
      (hc := by dsimp [w₀]; linarith [Real.pi_pos])
      (hd := by dsimp [w₀]; linarith [Real.pi_pos])
      hF_diff
    simp only [smul_eq_mul] at hcif ⊢
    rw [hcif]
    dsimp only [F, g, w₀]
    rw [hQ_w₀, show (α : ℂ) * (Real.log s : ℂ) = ((α * Real.log s : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, mul_comm α (Real.log s), ← Real.rpow_def_of_pos hs]
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hden_s : ((s ^ α : ℝ) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by positivity [Real.rpow_pos_of_pos hs α] : s ^ α + 1 ≠ 0)
    have hpow_s : s ^ (α - 1) = s ^ α / s := by
      rw [Real.rpow_sub hs, Real.rpow_one]
    rw [hpow_s]
    push_cast
    field_simp [hs_ne, hden_s]
  -- Horizontal difference identity
  have hhoriz_pt : ∀ u : ℝ,
      H ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) -
        H ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        (-2 * Complex.I * (Real.sin (Real.pi * α / 2) : ℂ)) *
          (((Real.exp u * ((Real.exp u) ^ (α - 1) /
            (1 + 2 * (Real.exp u) ^ α * Real.cos (Real.pi * α / 2) + (Real.exp u) ^ (2 * α)) *
            (s / (s ^ 2 + (Real.exp u) ^ 2)))) : ℝ) : ℂ) := by
    intro u
    dsimp only [H, g, D]
    have he2_neg : Complex.exp (2 * ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I)) =
        -((Real.exp u ^ 2 : ℝ) : ℂ) := by
      rw [mul_add, Complex.exp_add, show (2 : ℂ) * (u : ℂ) = ((u * 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.exp_mul, Real.rpow_two,
        show (2 : ℂ) * ((-(Real.pi / 2) : ℝ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have he2_pos : Complex.exp (2 * ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
        -((Real.exp u ^ 2 : ℝ) : ℂ) := by
      rw [mul_add, Complex.exp_add, show (2 : ℂ) * (u : ℂ) = ((u * 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.exp_mul, Real.rpow_two,
        show (2 : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_pi_mul_I]
      norm_num
    rw [he2_neg, he2_pos, sub_neg_eq_add]
    set t : ℝ := Real.exp u
    have ht0 : 0 < t := Real.exp_pos u
    have htα : Real.exp (α * u) = t ^ α := by
      dsimp [t]; rw [← Real.exp_mul, mul_comm]
    let e_pos : ℂ := (Real.cos (Real.pi * α / 2) : ℂ) +
      (Real.sin (Real.pi * α / 2) : ℂ) * Complex.I
    let e_neg : ℂ := (Real.cos (Real.pi * α / 2) : ℂ) -
      (Real.sin (Real.pi * α / 2) : ℂ) * Complex.I
    have hexp_neg : Complex.exp ((α : ℂ) * ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I)) =
        ((t ^ α : ℝ) : ℂ) * e_neg := by
      rw [mul_add, Complex.exp_add,
        show (α : ℂ) * (u : ℂ) = ((α * u : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, htα,
        show (α : ℂ) * ((-(Real.pi / 2) : ℝ) * Complex.I) =
          -(((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hinv : e_pos⁻¹ = e_neg := by
        apply inv_eq_of_mul_eq_one_right
        dsimp [e_pos, e_neg]
        have hsc : (Real.cos (Real.pi * α / 2) : ℂ) ^ 2 +
            (Real.sin (Real.pi * α / 2) : ℂ) ^ 2 = 1 := by
          norm_cast; exact Real.cos_sq_add_sin_sq _
        linear_combination hsc - (Real.sin (Real.pi * α / 2) : ℂ) ^ 2 * Complex.I_sq
      exact congrArg (((t ^ α : ℝ) : ℂ) * ·) hinv
    have hexp_pos : Complex.exp ((α : ℂ) * ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
        ((t ^ α : ℝ) : ℂ) * e_pos := by
      rw [mul_add, Complex.exp_add,
        show (α : ℂ) * (u : ℂ) = ((α * u : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, htα,
        show (α : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          ((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp_neg, hexp_pos]
    have hprod_e : e_pos * e_neg = 1 := by
      dsimp [e_pos, e_neg]
      have hsc : (Real.cos (Real.pi * α / 2) : ℂ) ^ 2 +
          (Real.sin (Real.pi * α / 2) : ℂ) ^ 2 = 1 := by
        norm_cast; exact Real.cos_sq_add_sin_sq _
      linear_combination hsc - (Real.sin (Real.pi * α / 2) : ℂ) ^ 2 * Complex.I_sq
    have hsum_e : e_pos + e_neg = 2 * (Real.cos (Real.pi * α / 2) : ℂ) := by
      dsimp [e_pos, e_neg]; ring
    have hdiff_e : e_neg - e_pos = -2 * Complex.I * (Real.sin (Real.pi * α / 2) : ℂ) := by
      dsimp [e_pos, e_neg]; ring
    have ht2α : t ^ (2 * α) = (t ^ α) ^ 2 := by
      rw [mul_comm, Real.rpow_mul ht0.le, Real.rpow_two]
    have ht_pow : t * t ^ (α - 1) = t ^ α := by
      calc t * t ^ (α - 1)
          = t ^ (1 : ℝ) * t ^ (α - 1) := by rw [Real.rpow_one]
        _ = t ^ α := by rw [← Real.rpow_add ht0]; congr 1; ring
    have hden_prod : (((t ^ α : ℝ) : ℂ) * e_neg + 1) * (((t ^ α : ℝ) : ℂ) * e_pos + 1) =
        ((1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α) : ℝ) : ℂ) := by
      rw [ht2α]
      calc (((t ^ α : ℝ) : ℂ) * e_neg + 1) * (((t ^ α : ℝ) : ℂ) * e_pos + 1)
          = ((t ^ α : ℝ) : ℂ) ^ 2 * (e_pos * e_neg) + ((t ^ α : ℝ) : ℂ) * (e_pos + e_neg) + 1 := by
            ring
        _ = _ := by rw [hprod_e, hsum_e]; push_cast; ring
    have him_neg : |((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I).im| ≤ Real.pi / 2 := by
      rw [abs_le]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      constructor <;> linarith [Real.pi_pos]
    have him_pos : |((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I).im| ≤ Real.pi / 2 := by
      rw [abs_le]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      constructor <;> linarith [Real.pi_pos]
    have hne_neg : ((t ^ α : ℝ) : ℂ) * e_neg + 1 ≠ 0 := by
      rw [← hexp_neg]
      intro h0
      have := norm_exp_mul_add_one_ge_sin hα0 hα2 him_neg
      rw [h0, norm_zero] at this; linarith
    have hne_pos : ((t ^ α : ℝ) : ℂ) * e_pos + 1 ≠ 0 := by
      rw [← hexp_pos]
      intro h0
      have := norm_exp_mul_add_one_ge_sin hα0 hα2 him_pos
      rw [h0, norm_zero] at this; linarith
    have hne_s2 : (s : ℂ) ^ 2 + ((t ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : s ^ 2 + t ^ 2 ≠ 0)
    have hne_real_den :
        ((1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α) : ℝ) : ℂ) ≠ 0 := by
      rw [← hden_prod]; exact mul_ne_zero hne_neg hne_pos
    have hsub_frac :
        (s : ℂ) * (((t ^ α : ℝ) : ℂ) * e_neg) / (((t ^ α : ℝ) : ℂ) * e_neg + 1) -
          (s : ℂ) * (((t ^ α : ℝ) : ℂ) * e_pos) / (((t ^ α : ℝ) : ℂ) * e_pos + 1) =
        (s : ℂ) * ((t ^ α : ℝ) : ℂ) * (e_neg - e_pos) /
          (((1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α) : ℝ) : ℂ)) := by
      rw [← hden_prod]
      field_simp [hne_neg, hne_pos]
      ring
    rw [← sub_div, hsub_frac, hdiff_e]
    have hreal_rew : t * (t ^ (α - 1) /
        (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) *
        (s / (s ^ 2 + t ^ 2))) =
        s * t ^ α / ((1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) *
          (s ^ 2 + t ^ 2)) := by
      calc t * (t ^ (α - 1) /
              (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) *
              (s / (s ^ 2 + t ^ 2)))
          = s * (t * t ^ (α - 1)) /
              ((1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) * (s ^ 2 + t ^ 2)) := by
            rw [div_mul_div_comm, ← mul_div_assoc]; congr 1; ring
        _ = _ := by rw [ht_pow]
    have hrhs_cast : (((t * (t ^ (α - 1) /
        (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) *
        (s / (s ^ 2 + t ^ 2)))) : ℝ) : ℂ) =
        (s : ℂ) * ((t ^ α : ℝ) : ℂ) /
          (((1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α) : ℝ) : ℂ) *
            ((s : ℂ) ^ 2 + ((t ^ 2 : ℝ) : ℂ))) := by
      rw [hreal_rew, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_add (s ^ 2) (t ^ 2), Complex.ofReal_pow s 2]
    change _ = (-2 * Complex.I * (Real.sin (Real.pi * α / 2) : ℂ)) *
      (((t * (t ^ (α - 1) /
        (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) *
        (s / (s ^ 2 + t ^ 2)))) : ℝ) : ℂ)
    rw [hrhs_cast]
    field_simp [hne_s2, hne_real_den]
  -- Vertical edge decay as R → ∞
  have hvert_right : Tendsto (fun R : ℝ ↦
      ∫ y : ℝ in (-(Real.pi / 2))..(Real.pi / 2), H ((R : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun R : ℝ ↦ Real.pi * (2 * s / (Real.exp (2 * R) - s ^ 2)))
        atTop (𝓝 0) from ?_)
    · have hR_ev : ∀ᶠ R : ℝ in atTop,
          0 ≤ R ∧ Real.log 2 / α ≤ R ∧ s ^ 2 + 1 ≤ Real.exp (2 * R) := by
        refine (eventually_ge_atTop 0).and ((eventually_ge_atTop (Real.log 2 / α)).and ?_)
        exact ((Real.tendsto_exp_atTop.comp
          (Filter.Tendsto.const_mul_atTop two_pos tendsto_id)).eventually_ge_atTop (s ^ 2 + 1))
      filter_upwards [hR_ev] with R ⟨hR0, hR_α, hR_s⟩
      have hbd : ∀ y ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2),
          ‖H ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * s / (Real.exp (2 * R) - s ^ 2) := by
        intro y _
        dsimp only [H, g, D]
        rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
          Complex.norm_exp, show ((α : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)).re = α * R by simp]
        have hexp_ge2 : 2 ≤ Real.exp (α * R) := by
          have : Real.log 2 ≤ α * R := by linarith [(div_le_iff₀ hα0).mp hR_α]
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
            _ ≤ Real.exp (α * R) := Real.exp_le_exp.mpr this
        have hden1 : Real.exp (α * R) / 2 ≤
            ‖Complex.exp ((α : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)) + 1‖ := by
          have hrev := norm_sub_norm_le
            (Complex.exp ((α : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I))) (-1)
          rw [sub_neg_eq_add, norm_neg, norm_one, Complex.norm_exp,
            show ((α : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)).re = α * R by simp] at hrev
          linarith
        have hden2 : Real.exp (2 * R) - s ^ 2 ≤
            ‖(s : ℂ) ^ 2 - Complex.exp (2 * ((R : ℂ) + (y : ℂ) * Complex.I))‖ := by
          have hrev := norm_sub_norm_le
            (Complex.exp (2 * ((R : ℂ) + (y : ℂ) * Complex.I))) ((s : ℂ) ^ 2)
          rw [norm_sub_rev, Complex.norm_exp,
            show (2 * ((R : ℂ) + (y : ℂ) * Complex.I)).re = 2 * R by simp, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hs.le] at hrev
          linarith
        have hg_le : s * Real.exp (α * R) /
            ‖Complex.exp ((α : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)) + 1‖ ≤ 2 * s := by
          calc s * Real.exp (α * R) / _
              ≤ s * Real.exp (α * R) / (Real.exp (α * R) / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden1
            _ = 2 * s := by field_simp [(Real.exp_pos (α * R)).ne']
        exact div_le_div₀ (by positivity) hg_le (by linarith) hden2
      have hin := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |Real.pi / 2 - -(Real.pi / 2)| = Real.pi := by
        rw [sub_neg_eq_add, add_halves, abs_of_pos Real.pi_pos]
      rw [hlen, mul_comm] at hin
      exact hin
    · have hsub : Tendsto (fun R : ℝ ↦ Real.exp (2 * R) - s ^ 2) atTop atTop :=
        Filter.Tendsto.atTop_add
          (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop two_pos tendsto_id))
          tendsto_const_nhds
      simpa using (tendsto_const_nhds.div_atTop hsub).const_mul Real.pi
  have hvert_left : Tendsto (fun R : ℝ ↦
      ∫ y : ℝ in (-(Real.pi / 2))..(Real.pi / 2), H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun R : ℝ ↦ Real.pi * ((4 / s) * Real.exp (-(α * R)))) atTop (𝓝 0) from ?_)
    · have hR_ev : ∀ᶠ R : ℝ in atTop,
          Real.exp (-(α * R)) ≤ 1 / 2 ∧ Real.exp (-(2 * R)) ≤ s ^ 2 / 2 := by
        refine ((Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hα0 tendsto_id)))
          |>.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and ?_
        exact (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop two_pos tendsto_id)))
          |>.eventually (ge_mem_nhds (by positivity : 0 < s ^ 2 / 2))
      filter_upwards [hR_ev] with R ⟨hR1, hR2⟩
      have hbd : ∀ y ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2),
          ‖H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (4 / s) * Real.exp (-(α * R)) := by
        intro y _
        dsimp only [H, g, D]
        rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
          Complex.norm_exp,
          show ((α : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(α * R) by simp]
        have hden1 : (1 / 2 : ℝ) ≤
            ‖Complex.exp ((α : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) + 1‖ := by
          have hrev := norm_sub_norm_le (1 : ℂ)
            (-Complex.exp ((α : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
          rw [sub_neg_eq_add, norm_one, norm_neg, Complex.norm_exp,
            show ((α : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(α * R) by simp] at hrev
          rw [add_comm (Complex.exp _) 1]
          linarith
        have hden2 : s ^ 2 / 2 ≤
            ‖(s : ℂ) ^ 2 - Complex.exp (2 * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
          have hrev := norm_sub_norm_le ((s : ℂ) ^ 2)
            (Complex.exp (2 * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_exp,
            show (2 * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(2 * R) by simp] at hrev
          linarith
        have hg_le : s * Real.exp (-(α * R)) /
            ‖Complex.exp ((α : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) + 1‖ ≤
            2 * s * Real.exp (-(α * R)) := by
          calc s * Real.exp (-(α * R)) / _
              ≤ s * Real.exp (-(α * R)) / (1 / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) hden1
            _ = 2 * s * Real.exp (-(α * R)) := by ring
        calc _ ≤ (2 * s * Real.exp (-(α * R))) / (s ^ 2 / 2) :=
              div_le_div₀ (by positivity) hg_le (by positivity) hden2
          _ = (4 / s) * Real.exp (-(α * R)) := by field_simp [hs.ne']; ring
      have hin := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |Real.pi / 2 - -(Real.pi / 2)| = Real.pi := by
        rw [sub_neg_eq_add, add_halves, abs_of_pos Real.pi_pos]
      rw [hlen, mul_comm] at hin
      exact hin
    · simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hα0 tendsto_id))).const_mul
        (4 / s)).const_mul Real.pi
  -- Integrability and limit of horizontal difference
  let φ : ℝ → ℝ := fun t ↦
    (t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))) *
      (s / (s ^ 2 + t ^ 2))
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) :=
    (continuousOn_mittagLeffler_baseKernel hα0 hα2).mul
      (ContinuousOn.div continuousOn_const (by fun_prop) fun _ _ ↦ by positivity)
  have hφ_int : IntegrableOn φ (Set.Ioi 0) := by
    refine ((integrableOn_mittagLeffler_baseKernel hα0 hα2).const_mul (1 / s)).mono'
      (hφ_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden_pos : 0 < 1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α) :=
      ml_quad_denom_pos hα0 hα2 ht0
    dsimp only [φ]
    rw [Real.norm_of_nonneg (by positivity), mul_comm (1 / s)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith [sq_nonneg t]
  have hsub_exp : ∀ R : ℝ, 0 ≤ R →
      (∫ u : ℝ in (-R)..R, Real.exp u * φ (Real.exp u)) =
        ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (Real.exp (-R)) (Real.exp R)).indicator φ t := by
    intro R hR0
    have hle_R : -R ≤ R := by linarith
    have hexp_le : Real.exp (-R) ≤ Real.exp R := Real.exp_le_exp.mpr hle_R
    have hcov := intervalIntegral.integral_comp_mul_deriv'
      (f := Real.exp) (f' := Real.exp) (g := φ) (a := -R) (b := R)
      (fun u _ ↦ Real.hasDerivAt_exp u) continuousOn_exp
      (hφ_cont.mono fun t ht ↦ by
        rcases ht with ⟨u, _, rfl⟩
        exact mem_Ioi.mpr (Real.exp_pos u))
    have hcomm : (∫ u : ℝ in (-R)..R, Real.exp u * φ (Real.exp u)) =
        ∫ u : ℝ in (-R)..R, (φ ∘ Real.exp) u * Real.exp u :=
      intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
    rw [hcomm, hcov, intervalIntegral.integral_of_le hexp_le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have hnot : t ∉ Set.Ioc (Real.exp (-R)) (Real.exp R) := fun hmem ↦
      ht (mem_Ioi.mpr ((Real.exp_pos (-R)).trans hmem.1))
    exact Set.indicator_of_notMem hnot φ
  have hlim_real : Tendsto (fun R : ℝ ↦ ∫ u : ℝ in (-R)..R, Real.exp u * φ (Real.exp u))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), φ t)) := by
    have hlim_ind : Tendsto (fun R : ℝ ↦
        ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (Real.exp (-R)) (Real.exp R)).indicator φ t)
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), φ t)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ ‖φ t‖) ?_ ?_ hφ_int.norm ?_
      · exact Eventually.of_forall fun R ↦
          hφ_int.aestronglyMeasurable.indicator measurableSet_Ioc
      · exact Eventually.of_forall fun R ↦
          Eventually.of_forall fun t ↦ norm_indicator_le_norm_self φ t
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (max (-Real.log t) (Real.log t))] with R hR
        have h1 : Real.exp (-R) < t := by
          rw [← Real.exp_log ht0]
          exact Real.exp_lt_exp.mpr (by linarith [le_max_left (-Real.log t) (Real.log t)])
        have h2 : t ≤ Real.exp R := by
          rw [← Real.exp_log ht0]
          exact Real.exp_le_exp.mpr (by linarith [le_max_right (-Real.log t) (Real.log t)])
        have hmem : t ∈ Set.Ioc (Real.exp (-R)) (Real.exp R) := ⟨h1, h2⟩
        exact (Set.indicator_of_mem hmem φ).symm
    refine hlim_ind.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR0
    exact (hsub_exp R hR0).symm
  have hhoriz_int : ∀ R : ℝ, |Real.log s| + 1 < R →
      (∫ u : ℝ in (-R)..R, H ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I)) -
        (∫ u : ℝ in (-R)..R, H ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
        (-2 * Complex.I * (Real.sin (Real.pi * α / 2) : ℂ)) *
          ((∫ u : ℝ in (-R)..R, Real.exp u * φ (Real.exp u) : ℝ) : ℂ) := by
    intro R hR
    have him_neg_u : ∀ u : ℝ,
        |((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I).im| ≤ Real.pi / 2 := fun u ↦ by
      rw [abs_le]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      constructor <;> linarith [Real.pi_pos]
    have him_pos_u : ∀ u : ℝ,
        |((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I).im| ≤ Real.pi / 2 := fun u ↦ by
      rw [abs_le]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      constructor <;> linarith [Real.pi_pos]
    have hbot_cont : Continuous fun u : ℝ ↦
        H ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) := by
      dsimp only [H, g, D]
      refine Continuous.div ?_ ?_ ?_
      · refine Continuous.div (by fun_prop) (by fun_prop) fun u h0 ↦ ?_
        have := norm_exp_mul_add_one_ge_sin hα0 hα2 (him_neg_u u)
        rw [h0, norm_zero] at this; linarith
      · fun_prop
      · intro u
        exact hD_strip_ne _ (him_neg_u u) fun h ↦ by
          have := congrArg Complex.im h; simp [w₀, Real.pi_ne_zero] at this
    have htop_cont : Continuous fun u : ℝ ↦
        H ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [H, g, D]
      refine Continuous.div ?_ ?_ ?_
      · refine Continuous.div (by fun_prop) (by fun_prop) fun u h0 ↦ ?_
        have := norm_exp_mul_add_one_ge_sin hα0 hα2 (him_pos_u u)
        rw [h0, norm_zero] at this; linarith
      · fun_prop
      · intro u
        exact hD_strip_ne _ (him_pos_u u) fun h ↦ by
          have := congrArg Complex.im h; simp [w₀, Real.pi_ne_zero] at this
    rw [← intervalIntegral.integral_sub (hbot_cont.intervalIntegrable _ _)
      (htop_cont.intervalIntegrable _ _)]
    have hcongr : (∫ u : ℝ in (-R)..R,
        H ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) -
          H ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
        ∫ u : ℝ in (-R)..R,
          (-2 * Complex.I * (Real.sin (Real.pi * α / 2) : ℂ)) *
            (((Real.exp u * φ (Real.exp u)) : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun u _ ↦ hhoriz_pt u
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hlim_lhs : Tendsto (fun R : ℝ ↦
      (∫ u : ℝ in (-R)..R, H ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I)) -
        (∫ u : ℝ in (-R)..R, H ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-(Real.pi / 2))..(Real.pi / 2),
          H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 ((-2 * Complex.I * (Real.sin (Real.pi * α / 2) : ℂ)) *
        ((∫ t in Set.Ioi (0 : ℝ), φ t : ℝ) : ℂ))) := by
    have h1 : Tendsto (fun R : ℝ ↦
        (∫ u : ℝ in (-R)..R, H ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I)) -
          (∫ u : ℝ in (-R)..R, H ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)))
        atTop
        (𝓝 ((-2 * Complex.I * (Real.sin (Real.pi * α / 2) : ℂ)) *
          ((∫ t in Set.Ioi (0 : ℝ), φ t : ℝ) : ℂ))) := by
      refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real).const_mul _).congr'
        ?_
      filter_upwards [Filter.eventually_gt_atTop (|Real.log s| + 1)] with R hR
      exact (hhoriz_int R hR).symm
    simpa using (h1.add (hvert_right.const_mul Complex.I)).sub (hvert_left.const_mul Complex.I)
  have hlim_const : Tendsto (fun R : ℝ ↦
      (∫ u : ℝ in (-R)..R, H ((u : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I)) -
        (∫ u : ℝ in (-R)..R, H ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-(Real.pi / 2))..(Real.pi / 2),
          H (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 (-(Real.pi : ℂ) * Complex.I * ((s ^ (α - 1) / (s ^ α + 1) : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (|Real.log s| + 1)] with R hR
    exact (hrect_eq R hR).symm
  have heq_c := tendsto_nhds_unique hlim_lhs hlim_const
  have him_eq : -2 * Real.sin (Real.pi * α / 2) * ∫ t in Set.Ioi (0 : ℝ), φ t =
      -Real.pi * (s ^ (α - 1) / (s ^ α + 1)) := by
    have := congrArg Complex.im heq_c
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      Complex.re_ofNat, Complex.im_ofNat, neg_zero] at this
    linarith
  calc (2 / Real.pi) * Real.sin (Real.pi * α / 2) * ∫ t in Set.Ioi (0 : ℝ), φ t
      = (-1 / Real.pi) * (-2 * Real.sin (Real.pi * α / 2) * ∫ t in Set.Ioi (0 : ℝ), φ t) := by
          ring
    _ = (-1 / Real.pi) * (-Real.pi * (s ^ (α - 1) / (s ^ α + 1))) := by rw [him_eq]
    _ = s ^ (α - 1) / (s ^ α + 1) := by field_simp [Real.pi_ne_zero]

/-! ### Main Cosine Integral Representation and Decay -/

/-- **Cosine integral representation of $E_\alpha(-x^\alpha)$**: for $0 < \alpha < 2$ and
$x \ge 0$,
$$E_\alpha(-x^\alpha) = \frac{2}{\pi} \sin\!\left(\frac{\pi \alpha}{2}\right)
  \int_0^\infty \frac{t^{\alpha - 1} \cos(x t)}
    {1 + 2 t^\alpha \cos(\pi \alpha / 2) + t^{2\alpha}}\,\mathrm{d}t.$$ -/
theorem mittagLefflerOne_neg_rpow_eq_integral {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {x : ℝ} (hx : 0 ≤ x) :
    Real.mittagLefflerOne α (-(x ^ α)) =
      (2 / Real.pi) * Real.sin (Real.pi * α / 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (α - 1) * Real.cos (x * t) /
            (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow hα0.ne', neg_zero, Real.mittagLefflerOne_def, Real.mittagLeffler_zero,
      Real.Gamma_one, inv_one]
    have h0 : (∫ t in Set.Ioi (0 : ℝ),
        t ^ (α - 1) * Real.cos (0 * t) /
          (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))) =
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [zero_mul, Real.cos_zero, mul_one]
    rw [h0, integral_mittagLeffler_cosineKernel_zero hα0 hα2]
  · let K : ℝ → ℝ := fun t ↦
      t ^ (α - 1) / (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))
    have hK_int : IntegrableOn K (Set.Ioi 0) := integrableOn_mittagLeffler_baseKernel hα0 hα2
    have hK_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ K t := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hpow : t ^ (2 * α) = (t ^ α) ^ 2 := by
        rw [mul_comm, Real.rpow_mul ht0.le, Real.rpow_two]
      have hden_pos : 0 < 1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α) := by
        rw [hpow]
        linarith [ml_quad_denom_ge_sin_sq (α := α) (t ^ α),
          sq_pos_of_pos (sin_pi_mul_div_two_pos hα0 hα2)]
      exact div_nonneg (Real.rpow_pos_of_pos ht0 _).le hden_pos.le
    let f : ℝ → ℝ := fun y ↦ Real.mittagLefflerOne α (-(y ^ α))
    let g : ℝ → ℝ := fun y ↦
      (2 / Real.pi) * Real.sin (Real.pi * α / 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (α - 1) * Real.cos (y * t) /
            (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))
    have hf_cont : ContinuousOn f (Set.Ioi 0) := by
      refine ((contDiff_mittagLeffler hα0 1).continuous.comp ?_).continuousOn
      exact (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα0.le).neg
    have hg_cont : ContinuousOn g (Set.Ioi 0) := by
      refine (continuous_const.mul ?_).continuousOn
      refine MeasureTheory.continuous_of_dominated
        (bound := K)
        (fun y ↦ (integrableOn_mittagLeffler_cosineKernel hα0 hα2 y).aestronglyMeasurable)
        (fun y ↦ ?_) hK_int ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hnn := hK_nn t ht
        have hrew : t ^ (α - 1) * Real.cos (y * t) /
            (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) =
            K t * Real.cos (y * t) := by
          dsimp only [K]; ring
        rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        fun_prop
    have hs₀_pow : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα0
    have hf_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(2 * y)) * f y) (Set.Ioi 0) := by
      have h := Real.integrableOn_exp_neg_mul_mittagLefflerOne (α := α) (w := -1) (s := 2)
        hα0 two_pos (by simpa using hs₀_pow)
      refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      dsimp only [f]; ring_nf
    have hg_bdd : ∃ M : ℝ, ∀ y : ℝ, |g y| ≤ M := by
      refine ⟨(2 / Real.pi) * Real.sin (Real.pi * α / 2) * ∫ t in Set.Ioi (0 : ℝ), K t,
        fun y ↦ ?_⟩
      dsimp only [g]
      have hpos_c : 0 ≤ (2 / Real.pi) * Real.sin (Real.pi * α / 2) :=
        mul_nonneg (by positivity) (sin_pi_mul_div_two_pos hα0 hα2).le
      rw [abs_mul, abs_of_nonneg hpos_c, ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ hpos_c
      calc ‖∫ t in Set.Ioi (0 : ℝ),
              t ^ (α - 1) * Real.cos (y * t) /
                (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))‖
          ≤ ∫ t in Set.Ioi (0 : ℝ),
              ‖t ^ (α - 1) * Real.cos (y * t) /
                (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), K t := by
            refine setIntegral_mono_on
              (integrableOn_mittagLeffler_cosineKernel hα0 hα2 y).norm hK_int measurableSet_Ioi ?_
            intro t ht
            have hnn := hK_nn t ht
            have hrew : t ^ (α - 1) * Real.cos (y * t) /
                (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) =
                K t * Real.cos (y * t) := by dsimp only [K]; ring
            rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
    obtain ⟨Mg, hMg⟩ := hg_bdd
    have hg_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(2 * y)) * g y) (Set.Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul (|Mg| + 1)).mono'
        ((ContinuousOn.aestronglyMeasurable
          ((Continuous.continuousOn (by fun_prop)).mul hg_cont) measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul, mul_comm (|Mg| + 1)]
      exact mul_le_mul_of_nonneg_left
        ((hMg y).trans (by linarith [le_abs_self Mg])) (Real.exp_pos _).le
    have hlap : ∀ s ≥ (2 : ℝ),
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(s * y)) * f y) =
          ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(s * y)) * g y := by
      intro s hs2
      have hs0 : 0 < s := by linarith
      have hsw : |-1| < s ^ α := by
        rw [abs_neg, abs_one]
        exact hs₀_pow.trans_le (Real.rpow_le_rpow zero_le_two hs2 hα0.le)
      have hlhs : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(s * y)) * f y) =
          s ^ (α - 1) / (s ^ α + 1) := by
        have h := Real.integral_exp_neg_mul_mittagLefflerOne (α := α) (w := -1) (s := s)
          hα0 hs0 hsw
        rw [sub_neg_eq_add] at h
        refine Eq.trans ?_ h
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        dsimp only [f]; rw [neg_one_mul, neg_mul]
      let μ := volume.restrict (Set.Ioi (0 : ℝ))
      let Φ : ℝ → ℝ → ℝ := fun y t ↦ Real.exp (-(s * y)) * (K t * Real.cos (y * t))
      have hΦ_int : Integrable (Function.uncurry Φ) (μ.prod μ) := by
        have hexp_int : Integrable (fun y : ℝ ↦ Real.exp (-(s * y))) μ := by
          refine (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).congr_fun
            (fun y _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
        have hprod_dom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(s * p.1)) * K p.2)
            (μ.prod μ) := hexp_int.mul_prod hK_int
        have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (μ.prod μ) := by
          have heq_Φ : Function.uncurry Φ = fun p : ℝ × ℝ ↦
              (Real.exp (-(s * p.1)) * K p.2) * Real.cos (p.1 * p.2) := by
            ext p; dsimp only [Function.uncurry, Φ]; ring
          rw [heq_Φ]
          exact hprod_dom.aestronglyMeasurable.mul
            (Continuous.aestronglyMeasurable (by fun_prop))
        refine hprod_dom.mono' hΦ_meas ?_
        have hae_mem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) :=
          (Measure.ae_prod_mem_iff_ae_ae_mem
            (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi)).mpr
            (Eventually.of_forall fun _ ↦ by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact ⟨trivial, ht⟩)
        filter_upwards [hae_mem] with p hp
        have hnn := hK_nn p.2 hp.2
        dsimp only [Function.uncurry, Φ]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)) (Real.exp_pos _).le
      have hfub := MeasureTheory.integral_integral_swap hΦ_int
      have hrhs : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(s * y)) * g y) =
          (2 / Real.pi) * Real.sin (Real.pi * α / 2) *
            ∫ y, (∫ t, Φ y t ∂μ) ∂μ := by
        dsimp only [g, μ, Φ]
        have hcongr : (fun y : ℝ ↦ Real.exp (-(s * y)) *
            ((2 / Real.pi) * Real.sin (Real.pi * α / 2) *
              ∫ t in Set.Ioi (0 : ℝ),
                t ^ (α - 1) * Real.cos (y * t) /
                  (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)))) =
            fun y : ℝ ↦ ((2 / Real.pi) * Real.sin (Real.pi * α / 2)) *
              ∫ t in Set.Ioi (0 : ℝ),
                Real.exp (-(s * y)) * (K t * Real.cos (y * t)) := by
          ext y
          calc Real.exp (-(s * y)) *
                  ((2 / Real.pi) * Real.sin (Real.pi * α / 2) *
                    ∫ t in Set.Ioi (0 : ℝ),
                      t ^ (α - 1) * Real.cos (y * t) /
                        (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)))
              = ((2 / Real.pi) * Real.sin (Real.pi * α / 2)) *
                  (Real.exp (-(s * y)) *
                    ∫ t in Set.Ioi (0 : ℝ),
                      t ^ (α - 1) * Real.cos (y * t) /
                        (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))) := by ring
            _ = ((2 / Real.pi) * Real.sin (Real.pi * α / 2)) *
                  ∫ t in Set.Ioi (0 : ℝ),
                    Real.exp (-(s * y)) *
                      (t ^ (α - 1) * Real.cos (y * t) /
                        (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))) := by
                rw [← integral_const_mul]
            _ = _ := by
                refine congrArg (((2 / Real.pi) * Real.sin (Real.pi * α / 2)) * ·) ?_
                refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
                dsimp only [K]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ congrFun hcongr y,
          integral_const_mul]
      have hswap_eval : (∫ t, (∫ y, Φ y t ∂μ) ∂μ) =
          ∫ t in Set.Ioi (0 : ℝ), K t * (s / (s ^ 2 + t ^ 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only [Φ, μ]
        have hpull : (fun y : ℝ ↦ Real.exp (-(s * y)) * (K t * Real.cos (y * t))) =
            fun y : ℝ ↦ K t * (Real.exp (-(s * y)) * Real.cos (y * t)) := by
          ext y; ring
        rw [hpull, integral_const_mul, integral_exp_neg_mul_cos_Ioi hs0 t]
      rw [hlhs, hrhs, hfub, hswap_eval,
        integral_mittagLeffler_cosineKernel_laplace hα0 hα2 hs0]
    exact eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap hx_pos

/-- Even cosine integral representation for all $x \in \mathbb{R}$ when $0 < \alpha < 2$:
$$E_\alpha(-|x|^\alpha) = \frac{2}{\pi} \sin\!\left(\frac{\pi \alpha}{2}\right)
  \int_0^\infty \frac{t^{\alpha - 1} \cos(x t)}
    {1 + 2 t^\alpha \cos(\pi \alpha / 2) + t^{2\alpha}}\,\mathrm{d}t.$$ -/
theorem mittagLefflerOne_neg_abs_rpow_eq_integral {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (x : ℝ) :
    Real.mittagLefflerOne α (-(|x| ^ α)) =
      (2 / Real.pi) * Real.sin (Real.pi * α / 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (α - 1) * Real.cos (x * t) /
            (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) := by
  rw [mittagLefflerOne_neg_rpow_eq_integral hα0 hα2 (abs_nonneg x)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hcos : Real.cos (|x| * t) = Real.cos (x * t) := by
    rw [← abs_of_pos ht0, ← abs_mul, Real.cos_abs, abs_of_pos ht0]
  rw [hcos]

/-- Decay of $E_\alpha(-x^\alpha)$ to $0$ as $x \to +\infty$ for $0 < \alpha < 2$. -/
theorem tendsto_mittagLefflerOne_neg_rpow_atTop {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Tendsto (fun x : ℝ ↦ Real.mittagLefflerOne α (-(x ^ α))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hα0 hα2 1
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ C / (1 + x ^ α)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx0
    rw [Real.norm_eq_abs, Real.mittagLefflerOne_def]
    exact hbd (x ^ α) (Real.rpow_nonneg hx0 α)
  · refine tendsto_const_nhds.div_atTop ?_
    exact (Filter.Tendsto.atTop_add (tendsto_rpow_atTop hα0) tendsto_const_nhds).congr
      fun x ↦ add_comm _ _

/-! ### Uniform Bounds on $t^{\alpha - 1} |E_{\alpha, \alpha}(-t^\alpha)|$ for $0 < \alpha \le 2$ -/

/-- Uniform bound on $t^{\alpha - 1} |E_{\alpha, \alpha}(-t^\alpha)|$ on $[1, \infty)$ for
$0 < \alpha \le 2$. -/
theorem exists_bound_rpow_mul_abs_mittagLeffler_self_of_ge_one {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      t ^ (α - 1) * |Real.mittagLeffler α α (-(t ^ α))| ≤ C := by
  rcases lt_or_eq_of_le hα2 with hlt | rfl
  · obtain ⟨C, hC, hbd⟩ := exists_abs_mul_mittagLeffler_self_neg_le_uniform hα0 hlt
    refine ⟨C, hC, fun t ht1 ↦ ?_⟩
    have ht0 : 0 < t := by linarith
    have hrpow : t ^ (α - 1) ≤ t ^ α :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have htα_nn : 0 ≤ t ^ α := Real.rpow_nonneg ht0.le α
    have hspec := hbd 0 ⟨le_rfl, zero_le_one⟩ (t ^ α) htα_nn
    rw [sub_zero, Real.rpow_one] at hspec
    calc t ^ (α - 1) * |Real.mittagLeffler α α (-(t ^ α))|
        ≤ t ^ α * |Real.mittagLeffler α α (-(t ^ α))| :=
          mul_le_mul_of_nonneg_right hrpow (abs_nonneg _)
      _ ≤ C / (1 + t ^ α) := hspec
      _ ≤ C := div_le_self hC.le (by linarith)
  · refine ⟨1, zero_lt_one, fun t ht1 ↦ ?_⟩
    have ht0 : 0 < t := by linarith
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    have hm : t * |Real.mittagLeffler 2 2 (-t ^ 2)| = |t * Real.mittagLeffler 2 2 (-t ^ 2)| := by
      rw [abs_mul, abs_of_pos ht0]
    rw [hm, Real.mul_mittagLeffler_two_two_neg_sq]
    exact Real.abs_sin_le_one t

/-- Uniform bound on $t^{\alpha - 1} |E_{\alpha, \alpha}(-t^\alpha)|$ on $[0, \infty)$ for
$1 \le \alpha \le 2$. -/
theorem exists_bound_rpow_mul_abs_mittagLeffler_self {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      t ^ (α - 1) * |Real.mittagLeffler α α (-(t ^ α))| ≤ C := by
  have hα0 : 0 < α := by linarith
  rcases lt_or_eq_of_le hα2 with hlt | rfl
  · obtain ⟨C, hC, hbd⟩ := exists_abs_mul_mittagLeffler_self_neg_le_uniform hα0 hlt
    refine ⟨C, hC, fun t ht0 ↦ ?_⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rcases eq_or_lt_of_le hα1 with rfl | hα1_gt
      · simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, neg_zero]
        have h0 := hbd 1 ⟨zero_le_one, le_rfl⟩ 0 le_rfl
        simpa using h0
      · rw [Real.zero_rpow (by linarith), zero_mul]
        exact hC.le
    · have hθ : 1 / α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ hα1 hα0.le⟩
      have htα_nn : 0 ≤ t ^ α := Real.rpow_nonneg ht_pos.le α
      have hspec := hbd (1 / α) hθ (t ^ α) htα_nn
      have hpow : (t ^ α) ^ (1 - 1 / α) = t ^ (α - 1) := by
        rw [← Real.rpow_mul ht_pos.le]
        congr 1
        field_simp [hα0.ne']
      rw [hpow] at hspec
      exact hspec.trans (div_le_self hC.le (by linarith))
  · refine ⟨1, zero_lt_one, fun t ht0 ↦ ?_⟩
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    have hm : t * |Real.mittagLeffler 2 2 (-t ^ 2)| = |t * Real.mittagLeffler 2 2 (-t ^ 2)| := by
      rw [abs_mul, abs_of_nonneg ht0]
    rw [hm, Real.mul_mittagLeffler_two_two_neg_sq]
    exact Real.abs_sin_le_one t

end Real
