module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Analysis.MeanInequalities.RealClamp
import PaperLib.Probability.CharacteristicFunction.ContinuousMap
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildLaw
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildUniqueness
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MomentVolterra
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeBounds
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeExistence
import PaperLib.Probability.SingularSPDE.WholeLineSHE.PathLaw
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Path-Law Uniqueness for Narrow-Wedge Mild SHE Solutions

Establishes (under standard Lean axioms) law uniqueness `narrowWedgeMildShe_law_unique` for
narrow-wedge mild
Itô–Walsh solutions of the multiplicative stochastic heat equation on the whole line: any two
`IsNarrowWedgeMildSheSolution` instances on possibly different Walsh probability spaces have the
exact same path law on $C((0, T], C(\mathbb{R}))$.

The proof runs the explicit finite-grid clamped time-stepping scheme from `PathLaw.lean` starting
from a small cutoff time $\delta_0 = T / (J_t + 1) > 0$ and contracts the weighted $L^2$ error
under the wider Gaussian envelope $G_{2\alpha}(t, x)^2$.
-/

@[expose] public section

open MeasureTheory Set Filter Real PaperLib.Real PaperLib.ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

section NarrowWedgeLawHelpers

private lemma sq_sub_clampR_three_nw {R : ℝ} (hR : 0 < R) (u v w : ℝ) :
    (u - clampR R w) ^ 2 ≤ 3 * (u - v) ^ 2 + 3 * (v ^ 14 / R ^ 12) + 3 * (v - w) ^ 2 := by
  have hb : (v - clampR R v) ^ 2 ≤ v ^ 14 / R ^ 12 :=
    sq_sub_clampR_le_pow_div_of_even hR (by decide : Even 12) v
  have hc : (clampR R v - clampR R w) ^ 2 ≤ (v - w) ^ 2 := by
    rw [← sq_abs (clampR R v - clampR R w), ← sq_abs (v - w)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampR_sub_le R v w) 2
  nlinarith [sq_nonneg ((u - v) - (v - clampR R v)),
    sq_nonneg ((v - clampR R v) - (clampR R v - clampR R w)),
    sq_nonneg ((clampR R v - clampR R w) - (u - v))]

private lemma lineHeatKernel_two_alpha_sq_eq {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    lineHeatKernel (2 * α) t x ^ 2 =
      (4 * Real.pi * α * t)⁻¹ * Real.exp (-(x ^ 2) / (2 * α * t)) := by
  rw [lineHeatKernel_of_pos (by linarith : 0 < 2 * α) ht]
  have h1 : 0 < 2 * Real.pi * (2 * α) * t := by positivity
  have hc : ((2 * Real.pi * (2 * α) * t) ^ (-(1 / 2 : ℝ))) ^ 2 = (4 * Real.pi * α * t)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    congr 1; ring
  rw [mul_pow, hc, ← exp_natCast_mul]
  congr 2
  have hne : α * t ≠ 0 := by positivity
  push_cast; field_simp [hne]

private lemma lineHeatKernel_sq_eq_two_mul_exp_mul_two_alpha_sq {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) (x : ℝ) :
    lineHeatKernel α t x ^ 2 =
      2 * Real.exp (-(x ^ 2) / (2 * α * t)) * lineHeatKernel (2 * α) t x ^ 2 := by
  rw [lineHeatKernel_two_alpha_sq_eq hα ht, lineHeatKernel_of_pos hα ht]
  have h1 : 0 < 2 * Real.pi * α * t := by positivity
  have hc : ((2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ))) ^ 2 = (2 * Real.pi * α * t)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  rw [mul_pow, hc, ← exp_natCast_mul]
  have hcoef : (2 * Real.pi * α * t)⁻¹ = 2 * (4 * Real.pi * α * t)⁻¹ := by
    have hne : Real.pi * α * t ≠ 0 := by positivity
    field_simp [hne]; ring
  have hexp : Real.exp ((2 : ℕ) * (-(x ^ 2) / (2 * α * t))) =
      Real.exp (-(x ^ 2) / (2 * α * t)) * Real.exp (-(x ^ 2) / (2 * α * t)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hcoef, hexp]; ring

private lemma lineHeatKernel_sq_le_two_mul_two_alpha_sq {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) (x : ℝ) :
    lineHeatKernel α t x ^ 2 ≤ 2 * lineHeatKernel (2 * α) t x ^ 2 := by
  rw [lineHeatKernel_sq_eq_two_mul_exp_mul_two_alpha_sq hα ht x]
  have he : Real.exp (-(x ^ 2) / (2 * α * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
  have hnn : 0 ≤ lineHeatKernel (2 * α) t x ^ 2 := sq_nonneg _
  nlinarith

private lemma lineHeatKernel_sq_le_tail_two_alpha_sq {α t T L : ℝ} (hα : 0 < α)
    (ht : 0 < t) (htT : t ≤ T) (hL : 0 ≤ L) {x : ℝ} (hx : L ≤ |x|) :
    lineHeatKernel α t x ^ 2 ≤
      2 * Real.exp (-(L ^ 2) / (2 * α * T)) * lineHeatKernel (2 * α) t x ^ 2 := by
  rw [lineHeatKernel_sq_eq_two_mul_exp_mul_two_alpha_sq hα ht x]
  have hT : 0 < T := ht.trans_le htT
  have hxsq : L ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ hL hx 2
  have hexp : Real.exp (-(x ^ 2) / (2 * α * t)) ≤ Real.exp (-(L ^ 2) / (2 * α * T)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : L ^ 2 / (2 * α * T) ≤ x ^ 2 / (2 * α * T) :=
      div_le_div_of_nonneg_right hxsq (by positivity)
    have h2 : x ^ 2 / (2 * α * T) ≤ x ^ 2 / (2 * α * t) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by nlinarith)
    have hneg : -(x ^ 2 / (2 * α * t)) ≤ -(L ^ 2 / (2 * α * T)) := by linarith
    simpa only [neg_div] using hneg
  have hnn : 0 ≤ 2 * lineHeatKernel (2 * α) t x ^ 2 := by positivity
  nlinarith

private lemma lineHeatKernel_half_alpha_eq {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (u : ℝ) :
    lineHeatKernel (α / 2) r u = lineHeatKernel α (r / 2) u := by
  rw [lineHeatKernel_of_pos (half_pos hα) hr, lineHeatKernel_of_pos hα (half_pos hr)]
  congr 2 <;> ring

private lemma integrable_lineHeatKernel_sq_mul_two_alpha_sq {α s t : ℝ} (hα : 0 < α)
    (hs : 0 < s) (hst : s < t) (x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α (t - s) (x - y) ^ 2 *
      lineHeatKernel (2 * α) s y ^ 2) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hbd : ∀ y : ℝ, lineHeatKernel (2 * α) s y ^ 2 ≤ (4 * Real.pi * α * s)⁻¹ := fun y ↦ by
    rw [lineHeatKernel_two_alpha_sq_eq hα hs y]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
  refine ((integrable_lineHeatKernel_sq hα hts x).mul_const (4 * Real.pi * α * s)⁻¹).mono' ?_
    (.of_forall fun y ↦ ?_)
  · exact ((((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).pow_const 2).mul
        (((measurable_lineHeatKernel (2 * α)).comp
          (measurable_const.prodMk measurable_id)).pow_const 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hbd y) (sq_nonneg _)

private lemma integral_lineHeatKernel_sq_mul_two_alpha_sq_le {α s t : ℝ} (hα : 0 < α)
    (hs : 0 < s) (hst : s < t) (x : ℝ) :
    (∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel (2 * α) s y ^ 2) ≤
      (√t / (√(2 * Real.pi * α) * √((t - s) * s))) * lineHeatKernel (2 * α) t x ^ 2 := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have ht : 0 < t := hs.trans hst
  have h2α : 0 < 2 * α := by linarith
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α (t - s) (x - y) ^ 2 *
        lineHeatKernel (2 * α) s y ^ 2) =
      fun y ↦ ((2 * √(Real.pi * α * (t - s)))⁻¹ * (2 * √(Real.pi * (2 * α) * s))⁻¹) *
        (lineHeatKernel α ((t - s) / 2) (x - y) * lineHeatKernel α s y) := by
    ext y
    rw [lineHeatKernel_sq_eq hα hts, lineHeatKernel_half_alpha_eq hα hts,
      lineHeatKernel_sq_eq h2α hs, show (2 * α) / 2 = α by ring]
    ring
  rw [hcongr, MeasureTheory.integral_const_mul,
    lineHeatKernel_convolution hα (half_pos hts) hs x,
    show (t - s) / 2 + s = (t + s) / 2 by ring]
  have hmid_le : lineHeatKernel α ((t + s) / 2) x ≤ √2 * lineHeatKernel α t x := by
    have hmid_pos : 0 < (t + s) / 2 := by linarith
    rw [lineHeatKernel_of_pos hα hmid_pos, lineHeatKernel_of_pos hα ht]
    have hc : (2 * Real.pi * α * ((t + s) / 2)) ^ (-(1 / 2 : ℝ)) ≤
        √2 * (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) := by
      have h1 : 0 < 2 * Real.pi * α * ((t + s) / 2) := by positivity
      have h2 : 0 < Real.pi * α * t := by positivity
      have h3 : 0 < 2 * Real.pi * α * t := by positivity
      rw [Real.rpow_neg h1.le, Real.rpow_neg h3.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hle : Real.pi * α * t ≤ 2 * Real.pi * α * ((t + s) / 2) := by
        have : 0 ≤ Real.pi * α := by positivity
        nlinarith
      have hinv : (√(2 * Real.pi * α * ((t + s) / 2)))⁻¹ ≤ (√(Real.pi * α * t))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr h2) (Real.sqrt_le_sqrt hle)
      refine hinv.trans_eq ?_
      rw [show 2 * Real.pi * α * t = 2 * (Real.pi * α * t) by ring,
        Real.sqrt_mul zero_le_two, mul_inv]
      have hne : √2 ≠ 0 := by positivity
      field_simp [hne]
    have he : Real.exp (-(x ^ 2) / (2 * α * ((t + s) / 2))) ≤
        Real.exp (-(x ^ 2) / (2 * α * t)) := by
      refine Real.exp_le_exp.mpr ?_
      have hle : x ^ 2 / (2 * α * t) ≤ x ^ 2 / (2 * α * ((t + s) / 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by nlinarith)
      simpa only [neg_div] using neg_le_neg hle
    calc (2 * Real.pi * α * ((t + s) / 2)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(x ^ 2) / (2 * α * ((t + s) / 2)))
        ≤ (√2 * (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ))) * Real.exp (-(x ^ 2) / (2 * α * t)) :=
          mul_le_mul hc he (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hGt_eq : lineHeatKernel α t x =
      (2 * √(Real.pi * (2 * α) * t)) * lineHeatKernel (2 * α) t x ^ 2 := by
    have hsq := lineHeatKernel_sq_eq h2α ht x
    rw [show (2 * α) / 2 = α by ring] at hsq
    have hne : 2 * √(Real.pi * (2 * α) * t) ≠ 0 := by positivity
    rw [hsq, mul_inv_cancel_left₀ hne]
  have hpre_nn : 0 ≤ (2 * √(Real.pi * α * (t - s)))⁻¹ * (2 * √(Real.pi * (2 * α) * s))⁻¹ := by
    positivity
  refine (mul_le_mul_of_nonneg_left hmid_le hpre_nn).trans ?_
  rw [hGt_eq]
  refine le_of_eq ?_
  have h1 : √(Real.pi * α * (t - s)) = √(Real.pi * α) * √(t - s) :=
    Real.sqrt_mul (by positivity) _
  have h2 : √(Real.pi * (2 * α) * s) = √2 * √(Real.pi * α) * √s := by
    rw [show Real.pi * (2 * α) * s = (2 * (Real.pi * α)) * s by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
  have h3 : √(Real.pi * (2 * α) * t) = √2 * √(Real.pi * α) * √t := by
    rw [show Real.pi * (2 * α) * t = (2 * (Real.pi * α)) * t by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
  have h4 : √(2 * Real.pi * α) = √2 * √(Real.pi * α) := by
    rw [show 2 * Real.pi * α = 2 * (Real.pi * α) by ring, Real.sqrt_mul zero_le_two]
  have h5 : √((t - s) * s) = √(t - s) * √s := Real.sqrt_mul hts.le _
  rw [h1, h2, h3, h4, h5]
  have hne2 : √2 ≠ 0 := by positivity
  have hnepa : √(Real.pi * α) ≠ 0 := by positivity
  have hnets : √(t - s) ≠ 0 := by positivity
  have hnes : √s ≠ 0 := by positivity
  field_simp [hne2, hnepa, hnets, hnes]; exact Real.sq_sqrt zero_le_two

private lemma lineHeatKernel_two_alpha_sq_cell_ratio {α δ₀ tm s yl y L dx : ℝ}
    (hα : 0 < α) (hδ₀ : 0 < δ₀) (htm : δ₀ ≤ tm) (hts : tm < s) (hs_le : s ≤ tm + δ₀)
    (hyl : |yl| ≤ L) (hy : |y| ≤ L) (hdy : |y - yl| ≤ dx) (hLdx : L * dx ≤ α * δ₀) :
    lineHeatKernel (2 * α) tm yl ^ 2 ≤ 2 * Real.exp 1 * lineHeatKernel (2 * α) s y ^ 2 := by
  have htm_pos : 0 < tm := hδ₀.trans_le htm
  have hs_pos : 0 < s := htm_pos.trans hts
  rw [lineHeatKernel_two_alpha_sq_eq hα htm_pos yl, lineHeatKernel_two_alpha_sq_eq hα hs_pos y]
  have hc : (4 * Real.pi * α * tm)⁻¹ ≤ 2 * (4 * Real.pi * α * s)⁻¹ := by
    have h2 : s ≤ 2 * tm := by linarith
    rw [← one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < 4 * Real.pi * α := by positivity
    nlinarith
  have he : Real.exp (-(yl ^ 2) / (2 * α * tm)) ≤
      Real.exp 1 * Real.exp (-(y ^ 2) / (2 * α * s)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hys : y ^ 2 / (2 * α * s) ≤ y ^ 2 / (2 * α * tm) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by nlinarith)
    have hdiff : y ^ 2 - yl ^ 2 ≤ 2 * α * tm := by
      have h1 : y ^ 2 - yl ^ 2 = (y + yl) * (y - yl) := by ring
      have h2 : (y + yl) * (y - yl) ≤ |y + yl| * |y - yl| := by
        rw [← abs_mul]; exact le_abs_self _
      have h3 : |y + yl| ≤ 2 * L := (abs_add_le y yl).trans (by linarith)
      have h4 : |y + yl| * |y - yl| ≤ (2 * L) * dx :=
        mul_le_mul h3 hdy (abs_nonneg _) (by linarith [abs_nonneg y])
      have h5 : (2 * L) * dx ≤ 2 * α * δ₀ := by linarith
      have h6 : 2 * α * δ₀ ≤ 2 * α * tm := by nlinarith
      linarith
    have hdiv : (y ^ 2 - yl ^ 2) / (2 * α * tm) ≤ 1 :=
      (div_le_one (by positivity : 0 < 2 * α * tm)).mpr hdiff
    have hsub : y ^ 2 / (2 * α * tm) - yl ^ 2 / (2 * α * tm) ≤ 1 := by
      rwa [← sub_div]
    have hfinal : -(yl ^ 2 / (2 * α * tm)) ≤ 1 + -(y ^ 2 / (2 * α * s)) := by linarith
    simpa only [neg_div] using hfinal
  calc (4 * Real.pi * α * tm)⁻¹ * Real.exp (-(yl ^ 2) / (2 * α * tm))
      ≤ (2 * (4 * Real.pi * α * s)⁻¹) * (Real.exp 1 * Real.exp (-(y ^ 2) / (2 * α * s))) :=
        mul_le_mul hc he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

private lemma lineHeatKernel_two_alpha_sq_ge_box {α δ₀ s T L : ℝ} (hα : 0 < α) (hδ₀ : 0 < δ₀)
    (hs₁ : δ₀ ≤ s) (hs₂ : s ≤ T) {y : ℝ} (hy : |y| ≤ L) :
    (4 * Real.pi * α * T)⁻¹ * Real.exp (-(L ^ 2) / (2 * α * δ₀)) ≤
      lineHeatKernel (2 * α) s y ^ 2 := by
  have hs_pos : 0 < s := hδ₀.trans_le hs₁
  rw [lineHeatKernel_two_alpha_sq_eq hα hs_pos y]
  have hc : (4 * Real.pi * α * T)⁻¹ ≤ (4 * Real.pi * α * s)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hs₂ (by positivity))
  have he : Real.exp (-(L ^ 2) / (2 * α * δ₀)) ≤ Real.exp (-(y ^ 2) / (2 * α * s)) := by
    refine Real.exp_le_exp.mpr ?_
    have hysq : y ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    have h1 : y ^ 2 / (2 * α * s) ≤ y ^ 2 / (2 * α * δ₀) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by nlinarith)
    have h2 : y ^ 2 / (2 * α * δ₀) ≤ L ^ 2 / (2 * α * δ₀) :=
      div_le_div_of_nonneg_right hysq (by positivity)
    simpa only [neg_div] using neg_le_neg (h1.trans h2)
  exact mul_le_mul hc he (Real.exp_pos _).le (by positivity)

private lemma integral_Ioo_inv_sqrt_eq {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ s in Ioo (0 : ℝ) δ, (√s)⁻¹) = 2 * √δ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ]
  have hcongr : ∫ s in (0 : ℝ)..δ, (√s)⁻¹ = ∫ s in (0 : ℝ)..δ, s ^ (-(1 : ℝ) / 2) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le hδ] at hs
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]
  rw [hcongr, integral_rpow (Or.inl (by norm_num)),
    show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_zero]
  ring

private lemma sqrt_mul_integral_Ioo_le_of_le {δ₀ t : ℝ} (hδ₀ : 0 < δ₀) (hle : δ₀ ≤ t) :
    √t * ∫ s in Ioo (0 : ℝ) δ₀, (√((t - s) * s))⁻¹ ≤ Real.pi * √2 * √δ₀ := by
  have ht : 0 < t := hδ₀.trans_le hle
  have hbase : IntegrableOn (fun s : ℝ ↦ (√((t - s) * s))⁻¹) (Ioo 0 t) := by
    simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt ht
  have hsub : Ioo (0 : ℝ) δ₀ ⊆ Ioo (0 : ℝ) t := Ioo_subset_Ioo_right hle
  by_cases hcase : t ≤ 2 * δ₀
  · have hsq : √t ≤ √2 * √δ₀ := by
      rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hcase
    have hint : ∫ s in Ioo (0 : ℝ) δ₀, (√((t - s) * s))⁻¹ ≤ Real.pi := by
      calc ∫ s in Ioo (0 : ℝ) δ₀, (√((t - s) * s))⁻¹
          ≤ ∫ s in Ioo (0 : ℝ) t, (√((t - s) * s))⁻¹ :=
            setIntegral_mono_set hbase (.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall hsub)
        _ = Real.pi := by simpa only [sub_zero] using integral_Ioo_inv_sqrt_mul_sqrt ht
    calc √t * ∫ s in Ioo (0 : ℝ) δ₀, (√((t - s) * s))⁻¹
        ≤ (√2 * √δ₀) * Real.pi :=
          mul_le_mul hsq hint (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
            (by positivity)
      _ = Real.pi * √2 * √δ₀ := by ring
  · have hgt : 2 * δ₀ < t := lt_of_not_ge hcase
    have hint_s : IntegrableOn (fun s : ℝ ↦ (√2 / √t) * (√s)⁻¹) (Ioo 0 δ₀) :=
      (integrableOn_inv_sqrt hδ₀.le).const_mul (√2 / √t)
    have hmono : ∫ s in Ioo (0 : ℝ) δ₀, (√((t - s) * s))⁻¹ ≤
        ∫ s in Ioo (0 : ℝ) δ₀, (√2 / √t) * (√s)⁻¹ := by
      refine setIntegral_mono_on (hbase.mono_set hsub) hint_s measurableSet_Ioo fun s hs ↦ ?_
      have hts_gt : t / 2 < t - s := by linarith [hs.2]
      have hts_pos : 0 < t - s := by linarith
      rw [Real.sqrt_mul hts_pos.le, mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 : (√(t - s))⁻¹ ≤ (√(t / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (half_pos ht)) (Real.sqrt_le_sqrt hts_gt.le)
      refine h1.trans_eq ?_
      rw [Real.sqrt_div ht.le, inv_div]
    rw [MeasureTheory.integral_const_mul, integral_Ioo_inv_sqrt_eq hδ₀.le] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg t)
    have hcancel : √t * ((√2 / √t) * (2 * √δ₀)) = 2 * √2 * √δ₀ := by
      have hne : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      field_simp [hne]
    rw [hcancel] at hmul
    have h2pi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hnn : 0 ≤ √2 * √δ₀ := by positivity
    nlinarith

private lemma exists_harmonic_interval {T : ℝ} :
    ∀ n : ℕ, 1 ≤ n → ∀ u ∈ Icc (T / ((n : ℝ) + 1)) T,
      ∃ j : ℕ, j < n ∧ u ∈ Icc (T / ((j : ℝ) + 2)) (T / ((j : ℝ) + 1)) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _ u hu
    rcases k with _ | m
    · refine ⟨0, Nat.zero_lt_one, ?_⟩
      refine ⟨?_, ?_⟩
      · rw [show ((0 : ℕ) : ℝ) + 2 = ((0 + 1 : ℕ) : ℝ) + 1 by norm_num]; exact hu.1
      · rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num, div_one]; exact hu.2
    · by_cases hle : u ≤ T / ((m + 1 : ℕ) + 1 : ℝ)
      · refine ⟨m + 1, Nat.lt_succ_self _, ?_, hle⟩
        have heq : T / (((m + 1 : ℕ) : ℝ) + 2) = T / (((m + 1 + 1 : ℕ) : ℝ) + 1) := by
          push_cast; ring
        rw [heq]; exact hu.1
      · have hgt : T / (((m + 1 : ℕ) : ℝ) + 1) ≤ u := (lt_of_not_ge hle).le
        obtain ⟨j, hj, hju⟩ := ih (Nat.succ_pos m) u ⟨hgt, hu.2⟩
        exact ⟨j, hj.trans (Nat.lt_succ_self _), hju⟩

private lemma narrowWedge_time_cover_step {T dt t₁ t₂ : ℝ} (hT : 0 < T) {J_t : ℕ} (hJt : 1 ≤ J_t)
    (hdt : dt ≤ T / ((J_t : ℝ) * ((J_t : ℝ) + 1)))
    (ht₂_lo : T / ((J_t : ℝ) + 1) ≤ t₂) (h12 : t₂ < t₁) (hdiff : t₁ ≤ t₂ + dt) (ht₁_hi : t₁ ≤ T) :
    ∃ j₁ < J_t, ∃ j₂ < J_t, ∃ t_mid ∈ Icc t₂ t₁,
      t₁ ∈ Icc (T / ((j₂ : ℝ) + 2)) (T / ((j₂ : ℝ) + 1)) ∧
      t_mid ∈ Icc (T / ((j₂ : ℝ) + 2)) (T / ((j₂ : ℝ) + 1)) ∧
      t_mid ∈ Icc (T / ((j₁ : ℝ) + 2)) (T / ((j₁ : ℝ) + 1)) ∧
      t₂ ∈ Icc (T / ((j₁ : ℝ) + 2)) (T / ((j₁ : ℝ) + 1)) := by
  obtain ⟨j₁, hj₁, ht₂_mem⟩ := exists_harmonic_interval J_t hJt t₂ ⟨ht₂_lo, h12.le.trans ht₁_hi⟩
  obtain ⟨j₂, hj₂, ht₁_mem⟩ := exists_harmonic_interval J_t hJt t₁ ⟨ht₂_lo.trans h12.le, ht₁_hi⟩
  by_cases heq : j₁ = j₂
  · subst heq
    exact ⟨j₁, hj₁, j₁, hj₁, t₁, ⟨h12.le, le_rfl⟩, ht₁_mem, ht₁_mem, ht₁_mem, ht₂_mem⟩
  · have hj₂_lt : j₂ < j₁ := by
      by_contra hnot
      have hlt : j₁ < j₂ := lt_of_le_of_ne (not_lt.mp hnot) heq
      have hge : ((j₁ : ℝ) + 2) ≤ ((j₂ : ℝ) + 1) := by exact_mod_cast (by omega : j₁ + 2 ≤ j₂ + 1)
      have hdiv : T / ((j₂ : ℝ) + 1) ≤ T / ((j₁ : ℝ) + 2) :=
        div_le_div_of_nonneg_left hT.le (by positivity) hge
      linarith [ht₁_mem.2, ht₂_mem.1]
    by_cases hadj : j₂ + 1 = j₁
    · let t_mid : ℝ := T / ((j₁ : ℝ) + 1)
      have hmid_eq : t_mid = T / ((j₂ : ℝ) + 2) := by
        dsimp only [t_mid]; rw [← hadj]; push_cast; ring
      have hmid_mem2 : t_mid ∈ Icc (T / ((j₂ : ℝ) + 2)) (T / ((j₂ : ℝ) + 1)) := by
        rw [hmid_eq]
        exact ⟨le_rfl, div_le_div_of_nonneg_left hT.le (by positivity) (by linarith)⟩
      have hmid_mem1 : t_mid ∈ Icc (T / ((j₁ : ℝ) + 2)) (T / ((j₁ : ℝ) + 1)) :=
        ⟨div_le_div_of_nonneg_left hT.le (by positivity) (by linarith), le_rfl⟩
      have hmid_in : t_mid ∈ Icc t₂ t₁ := ⟨ht₂_mem.2, hmid_eq ▸ ht₁_mem.1⟩
      exact ⟨j₁, hj₁, j₂, hj₂, t_mid, hmid_in, ht₁_mem, hmid_mem2, hmid_mem1, ht₂_mem⟩
    · exfalso
      have hgap : j₂ + 2 ≤ j₁ := by omega
      have hgap_r : ((j₂ : ℝ) + 2) ≤ (j₁ : ℝ) := by exact_mod_cast hgap
      have hj₁_pos : (0 : ℝ) < (j₁ : ℝ) := by
        have : 0 < j₁ := by omega
        exact_mod_cast this
      have ht₁_ge : T / (j₁ : ℝ) ≤ t₁ :=
        (div_le_div_of_nonneg_left hT.le (by positivity) hgap_r).trans ht₁_mem.1
      have hsub : T / (j₁ : ℝ) - T / ((j₁ : ℝ) + 1) = T / ((j₁ : ℝ) * ((j₁ : ℝ) + 1)) := by
        have h1 : (j₁ : ℝ) ≠ 0 := hj₁_pos.ne'
        have h2 : (j₁ : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      have hprod_lt : (j₁ : ℝ) * ((j₁ : ℝ) + 1) < (J_t : ℝ) * ((J_t : ℝ) + 1) := by
        have hlt_r : (j₁ : ℝ) < (J_t : ℝ) := by exact_mod_cast hj₁
        nlinarith
      have hdiv_gt : T / ((J_t : ℝ) * ((J_t : ℝ) + 1)) < T / ((j₁ : ℝ) * ((j₁ : ℝ) + 1)) :=
        div_lt_div_of_pos_left hT (by positivity) hprod_lt
      linarith [ht₂_mem.2]

end NarrowWedgeLawHelpers

section NarrowWedgeMildLaw

private lemma narrowWedgeMildShe_memLp_pow14 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z) :
    ∃ B ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B * lineHeatKernel α t.val x ^ (2 * 7) := by
  obtain ⟨Z', hZ', B, hB, hmom⟩ := exists_narrowWedgeMildShe_on (lam := lam) hα hT hJ
  have hae : Z =ᵐ[μ] Z' := narrowWedgeMildShe_pathwise_unique hα hT hJ hZ hZ'
  refine ⟨B, hB, fun t x ↦ ?_⟩
  have hpt : (fun om ↦ Z om t x) =ᵐ[μ] fun om ↦ Z' om t x :=
    hae.mono fun om hom ↦ by dsimp only; rw [hom]
  refine ⟨(hmom t x).1.ae_eq hpt.symm, ?_⟩
  have hcongr : ∫ om, (Z om t x) ^ (2 * 7) ∂μ = ∫ om, (Z' om t x) ^ (2 * 7) ∂μ :=
    integral_congr_ae (hpt.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
  rw [hcongr]
  exact (hmom t x).2

private lemma narrowWedge_sq_le_of_pow14 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (h14 : MemLp f ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧ ∫ om, f om ^ (2 * 7) ∂μ ≤ B * G ^ (2 * 7)) :
    MemLp f 2 μ ∧ ∫ om, f om ^ 2 ∂μ ≤ (2 * B ^ ((1 : ℝ) / 7)) * G ^ 2 := by
  refine ⟨memLp_two_of_memLp_even (by norm_num) h14.1, ?_⟩
  have h2 := integral_sq_le_two_mul_rpow_pow_even (by norm_num) h14.1
  have hpow : (∫ om, f om ^ (2 * 7) ∂μ) ^ ((1 : ℝ) / 7) ≤ B ^ ((1 : ℝ) / 7) * G ^ 2 := by
    have hnn : 0 ≤ ∫ om, f om ^ (2 * 7) ∂μ :=
      integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _
    have hGpow : (G ^ (2 * 7)) ^ ((1 : ℝ) / 7) = G ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG]
      norm_num
    calc (∫ om, f om ^ (2 * 7) ∂μ) ^ ((1 : ℝ) / 7)
        ≤ (B * G ^ (2 * 7)) ^ ((1 : ℝ) / 7) := Real.rpow_le_rpow hnn h14.2 (by norm_num)
      _ = B ^ ((1 : ℝ) / 7) * (G ^ (2 * 7)) ^ ((1 : ℝ) / 7) :=
          Real.mul_rpow hB (pow_nonneg hG _)
      _ = B ^ ((1 : ℝ) / 7) * G ^ 2 := by rw [hGpow]
  calc ∫ om, f om ^ 2 ∂μ
      ≤ 2 * (B ^ ((1 : ℝ) / 7) * G ^ 2) := h2.trans (mul_le_mul_of_nonneg_left hpow zero_le_two)
    _ = 2 * B ^ ((1 : ℝ) / 7) * G ^ 2 := by ring

private lemma narrowWedge_cell_inc_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    {B : ℝ} (hB : 0 ≤ B)
    (hZ14 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B * lineHeatKernel α t.val x ^ (2 * 7))
    {J_t : ℕ} (hJt : 1 ≤ J_t) {A_max L_ker : ℝ} (hAmax : 0 ≤ A_max) (hLker : 0 ≤ L_ker)
    (hJ_inc : ∀ (j : ℕ), j < J_t → ∀ (k : ℤ) (t₁ t₂ : Ioc (0 : ℝ) T) (x₁ x₂ : ℝ),
      t₁.val ∈ Icc (T / ((j : ℝ) + 2)) (T / ((j : ℝ) + 1)) →
      t₂.val ∈ Icc (T / ((j : ℝ) + 2)) (T / ((j : ℝ) + 1)) →
      x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t₁ x₁) om -
          J (lineNarrowWedgeMildIntegrand α lam Z t₂ x₂) om) ^ (2 * 7) ∂μ ≤
        A_max * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ (3 : ℝ))
    (hG_lip : ∀ r₁ r₂ u₁ u₂ : ℝ, T / ((J_t : ℝ) + 1) ≤ r₁ → T / ((J_t : ℝ) + 1) ≤ r₂ →
      |lineHeatKernel α r₁ u₁ - lineHeatKernel α r₂ u₂| ≤ L_ker * (|r₁ - r₂| + |u₁ - u₂|))
    (g : ClampGrid) (hga₀ : g.a₀ = T / ((J_t : ℝ) + 1))
    (hgdt : g.dt ≤ T / ((J_t : ℝ) * ((J_t : ℝ) + 1)))
    (m : Fin g.K) (l : Fin g.nX) {s y : ℝ} (hz : (s, y) ∈ g.cell m l)
    (hs : s ∈ Ioc (0 : ℝ) T) (htm : g.tGrid m.val ∈ Ioc (0 : ℝ) T) :
    ∫ om, (Z om ⟨s, hs⟩ y - Z om ⟨g.tGrid m.val, htm⟩ (g.yGrid l.val)) ^ 2 ∂μ ≤
      2 * (L_ker * (g.dt + g.dx)) ^ 2 +
        16 * (A_max * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let t₁ : Ioc (0 : ℝ) T := ⟨s, hs⟩
  let t₂ : Ioc (0 : ℝ) T := ⟨g.tGrid m.val, htm⟩
  obtain ⟨hp1, heq1⟩ := hZ.mild_eq t₁ y
  obtain ⟨hp2, heq2⟩ := hZ.mild_eq t₂ (g.yGrid l.val)
  have hdiff_ae : (fun om ↦ Z om t₁ y - Z om t₂ (g.yGrid l.val)) =ᵐ[μ]
      fun om ↦ (lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val)) +
        (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
          J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) := by
    filter_upwards [heq1, heq2] with om h1 h2
    rw [h1, h2]; ring
  have hJ1_lp : MemLp (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y)) 2 μ := (hJ.isometry _ hp1).1
  have hJ2_lp : MemLp (J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val))) 2 μ :=
    (hJ.isometry _ hp2).1
  have hJdiff_lp : MemLp (fun om ↦ J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
      J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) 2 μ := hJ1_lp.sub hJ2_lp
  have hZdiff_lp : MemLp (fun om ↦ Z om t₁ y - Z om t₂ (g.yGrid l.val)) 2 μ :=
    (memLp_two_of_memLp_even (by norm_num) (hZ14 t₁ y).1).sub
      (memLp_two_of_memLp_even (by norm_num) (hZ14 t₂ (g.yGrid l.val)).1)
  have hcongr : ∫ om, (Z om t₁ y - Z om t₂ (g.yGrid l.val)) ^ 2 ∂μ =
      ∫ om, ((lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val)) +
        (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
          J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om)) ^ 2 ∂μ :=
    integral_congr_ae (hdiff_ae.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
  rw [hcongr]
  have hsplit : ∫ om, ((lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val)) +
        (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
          J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om)) ^ 2 ∂μ ≤
      2 * (lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val)) ^ 2 +
        2 * ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
          J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ^ 2 ∂μ := by
    have hpt : ∀ om, ((lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val)) +
          (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
            J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om)) ^ 2 ≤
        2 * (lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val)) ^ 2 +
          2 * (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
            J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ^ 2 := fun om ↦ by
      nlinarith [sq_nonneg ((lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val)) -
        (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
          J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om))]
    have hintL : Integrable (fun om ↦
          ((lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val)) +
          (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
            J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om)) ^ 2) μ :=
      hZdiff_lp.integrable_sq.congr (hdiff_ae.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
    have hintR : Integrable (fun om ↦
          2 * (lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val)) ^ 2 +
          2 * (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
            J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ^ 2) μ :=
      (integrable_const _).add (hJdiff_lp.integrable_sq.const_mul 2)
    have hmono := integral_mono hintL hintR hpt
    rw [integral_add (integrable_const _) (hJdiff_lp.integrable_sq.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
    exact hmono
  have ht₂_lo : T / ((J_t : ℝ) + 1) ≤ t₂.val := by
    rw [← hga₀, ← g.tGrid_zero]; exact g.tGrid_strictMono.monotone (Nat.zero_le _)
  have h12 : t₂.val < t₁.val := hz.1.1
  have hdiff_t : t₁.val ≤ t₂.val + g.dt := by linarith [hz.1.2, g.tGrid_succ_sub m.val]
  have hdt_abs : |t₁.val - t₂.val| ≤ g.dt := by
    rw [abs_of_nonneg (sub_nonneg.mpr h12.le)]; linarith
  have hdx_abs : |y - g.yGrid l.val| ≤ g.dx := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2.1.le)]
    linarith [hz.2.2, g.yGrid_succ_sub l.val]
  have hG_sq : (lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val)) ^ 2 ≤
      (L_ker * (g.dt + g.dx)) ^ 2 := by
    rw [← sq_abs (lineHeatKernel α t₁.val y - lineHeatKernel α t₂.val (g.yGrid l.val))]
    have h1 := hG_lip t₁.val t₂.val y (g.yGrid l.val) (ht₂_lo.trans h12.le) ht₂_lo
    have h2 : L_ker * (|t₁.val - t₂.val| + |y - g.yGrid l.val|) ≤ L_ker * (g.dt + g.dx) :=
      mul_le_mul_of_nonneg_left (add_le_add hdt_abs hdx_abs) hLker
    exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
  obtain ⟨k_int, -, hyl_k, hyl1_k⟩ := g.cell_y_mem_intBox l
  have hy_k : y ∈ Icc (k_int : ℝ) ((k_int : ℝ) + 1) :=
    ⟨hyl_k.1.trans hz.2.1.le, hz.2.2.trans hyl1_k.2⟩
  obtain ⟨j₁, hj₁, j₂, hj₂, t_mid, hmid_in, ht₁_j₂, hmid_j₂, hmid_j₁, ht₂_j₁⟩ :=
    narrowWedge_time_cover_step hT hJt hgdt ht₂_lo h12 hdiff_t hs.2
  have hmid_ioc : t_mid ∈ Ioc (0 : ℝ) T := ⟨htm.1.trans_le hmid_in.1, hmid_in.2.trans hs.2⟩
  let tₘ : Ioc (0 : ℝ) T := ⟨t_mid, hmid_ioc⟩
  have hZ_mom0 : ∀ (u : Ioc (0 : ℝ) T) (w : ℝ),
      MemLp (fun om ↦ Z om u w) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om u w) ^ (2 * 7) ∂μ ≤
          B * Real.exp (0 * u.val) * lineHeatKernel α u.val w ^ (2 * 7) := fun u w ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hZ14 u w
  have hJ14 : ∀ (u : Ioc (0 : ℝ) T) (w : ℝ),
      MemLp (J (lineNarrowWedgeMildIntegrand α lam Z u w)) ((2 * 7 : ℕ) : ℝ≥0∞) μ := fun u w ↦
    (walsh_narrowWedgeMild_moment_le (lam := lam) hα hT hJ (m := 7) (by norm_num)
      hZ.measurable hZ.adapted hB le_rfl hZ_mom0 u w).2.1
  let f₁ : Ω → ℝ := fun om ↦ J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
    J (lineNarrowWedgeMildIntegrand α lam Z tₘ y) om
  let f₂ : Ω → ℝ := fun om ↦ J (lineNarrowWedgeMildIntegrand α lam Z tₘ y) om -
    J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om
  have hf1_14 : MemLp f₁ ((2 * 7 : ℕ) : ℝ≥0∞) μ := (hJ14 t₁ y).sub (hJ14 tₘ y)
  have hf2_14 : MemLp f₂ ((2 * 7 : ℕ) : ℝ≥0∞) μ := (hJ14 tₘ y).sub (hJ14 t₂ (g.yGrid l.val))
  have hJ_split : ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
        J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ^ 2 ∂μ ≤
      2 * ∫ om, f₁ om ^ 2 ∂μ + 2 * ∫ om, f₂ om ^ 2 ∂μ := by
    have hpt : ∀ om, (J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
          J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ^ 2 ≤
        2 * f₁ om ^ 2 + 2 * f₂ om ^ 2 := fun om ↦ by
      dsimp only [f₁, f₂]
      nlinarith [sq_nonneg ((J (lineNarrowWedgeMildIntegrand α lam Z t₁ y) om -
        J (lineNarrowWedgeMildIntegrand α lam Z tₘ y) om) -
        (J (lineNarrowWedgeMildIntegrand α lam Z tₘ y) om -
        J (lineNarrowWedgeMildIntegrand α lam Z t₂ (g.yGrid l.val)) om))]
    have hi1 : Integrable (fun om ↦ 2 * f₁ om ^ 2) μ :=
      (memLp_two_of_memLp_even (by norm_num) hf1_14).integrable_sq.const_mul 2
    have hi2 : Integrable (fun om ↦ 2 * f₂ om ^ 2) μ :=
      (memLp_two_of_memLp_even (by norm_num) hf2_14).integrable_sq.const_mul 2
    have hmono := integral_mono hJdiff_lp.integrable_sq (hi1.add hi2) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hf1_bd : ∫ om, f₁ om ^ 2 ∂μ ≤
      2 * (A_max * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7) := by
    have h14 := hJ_inc j₂ hj₂ k_int t₁ tₘ y y ht₁_j₂ hmid_j₂ hy_k hy_k
    have hd : |t₁.val - tₘ.val| + |y - y| ≤ g.dt + g.dx := by
      rw [sub_self, abs_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr hmid_in.2)]
      linarith [hmid_in.1, g.dx_pos]
    have h14' : ∫ om, f₁ om ^ (2 * 7) ∂μ ≤ A_max * (g.dt + g.dx) ^ (3 : ℝ) :=
      h14.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _)) hd (by norm_num)) hAmax)
    exact (integral_sq_le_two_mul_rpow_pow_even (by norm_num) hf1_14).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _) h14' (by norm_num)) zero_le_two)
  have hf2_bd : ∫ om, f₂ om ^ 2 ∂μ ≤
      2 * (A_max * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7) := by
    have h14 := hJ_inc j₁ hj₁ k_int tₘ t₂ y (g.yGrid l.val) hmid_j₁ ht₂_j₁ hy_k hyl_k
    have hd : |tₘ.val - t₂.val| + |y - g.yGrid l.val| ≤ g.dt + g.dx := by
      rw [abs_of_nonneg (sub_nonneg.mpr hmid_in.1)]
      linarith [hmid_in.2]
    have h14' : ∫ om, f₂ om ^ (2 * 7) ∂μ ≤ A_max * (g.dt + g.dx) ^ (3 : ℝ) :=
      h14.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _)) hd (by norm_num)) hAmax)
    exact (integral_sq_le_two_mul_rpow_pow_even (by norm_num) hf2_14).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _) h14' (by norm_num)) zero_le_two)
  linarith

private lemma narrowWedge_gs_integral_le {α lam T γ a₀ B₂ C_main M t x : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ t) (ht : t ∈ Ioc (0 : ℝ) T)
    (hB₂_nn : 0 ≤ B₂) (hCmain_nn : 0 ≤ C_main) (hM_nn : 0 ≤ M)
    (hγ_contr : (6 * Real.exp 1 * lam ^ 2 / √(2 * Real.pi * α)) *
      (√t * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹) ≤ 1 / 2) :
    ∫ s in Ioo (0 : ℝ) t,
      (lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t x ^ 2 *
        (√t * (√((t - s) * s))⁻¹) *
        (C_main + 6 * Real.exp 1 * M * Real.exp (γ * s) + if s ≤ a₀ then 2 * B₂ else 0) ≤
      ((lam ^ 2 * Real.pi * √T / √(2 * Real.pi * α)) * C_main +
        (2 * B₂ * lam ^ 2 * Real.pi * √2 / √(2 * Real.pi * α)) * √a₀ + (1 / 2) * M) *
        Real.exp (γ * t) * lineHeatKernel (2 * α) t x ^ 2 := by
  have hbase : IntegrableOn (fun s : ℝ ↦ (√((t - s) * s))⁻¹) (Ioo 0 t) := by
    simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt ht.1
  let A₁ : ℝ := (lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t x ^ 2 * √t * C_main
  let A₂ : ℝ := (6 * Real.exp 1 * lam ^ 2 / √(2 * Real.pi * α)) * M * Real.exp (γ * t) *
    lineHeatKernel (2 * α) t x ^ 2 * √t
  let A₃ : ℝ := (2 * B₂ * lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t x ^ 2 * √t
  have hdec : ∀ s : ℝ,
      (lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t x ^ 2 *
          (√t * (√((t - s) * s))⁻¹) *
          (C_main + 6 * Real.exp 1 * M * Real.exp (γ * s) + if s ≤ a₀ then 2 * B₂ else 0) =
        A₁ * (√((t - s) * s))⁻¹ +
          A₂ * (Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹) +
          A₃ * ((Iic a₀).indicator (fun s ↦ (√((t - s) * s))⁻¹) s) := fun s ↦ by
    have hexp_id : Real.exp (γ * t) * Real.exp (-(γ * (t - s))) = Real.exp (γ * s) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [A₁, A₂, A₃]
    by_cases hs0 : s ≤ a₀
    · rw [ite_eq_left hs0, indicator_of_mem hs0]
      linear_combination ((lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t x ^ 2 *
        (√t * (√((t - s) * s))⁻¹) * (6 * Real.exp 1 * M)) * hexp_id.symm
    · rw [ite_eq_right hs0, indicator_of_notMem hs0]
      linear_combination ((lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t x ^ 2 *
        (√t * (√((t - s) * s))⁻¹) * (6 * Real.exp 1 * M)) * hexp_id.symm
  have hi1 : IntegrableOn (fun s ↦ A₁ * (√((t - s) * s))⁻¹) (Ioo 0 t) := hbase.const_mul A₁
  have hi_exp : IntegrableOn (fun s ↦ Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹)
      (Ioo 0 t) := by
    refine hbase.mono' ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub measurable_id)).neg).mul
      (((measurable_const.sub measurable_id).mul measurable_id).sqrt.inv)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ (sub_nonneg.mpr hs.2.le))))
  have hi2 : IntegrableOn (fun s ↦ A₂ * (Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹))
      (Ioo 0 t) := hi_exp.const_mul A₂
  have hi3 : IntegrableOn (fun s ↦ A₃ * ((Iic a₀).indicator (fun s ↦ (√((t - s) * s))⁻¹) s))
      (Ioo 0 t) := (hbase.indicator measurableSet_Iic).const_mul A₃
  have hi12 : IntegrableOn (fun s ↦ A₁ * (√((t - s) * s))⁻¹ +
      A₂ * (Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹)) (Ioo 0 t) := hi1.add hi2
  rw [funext hdec, integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    show (∫ s in Ioo (0 : ℝ) t, (√((t - s) * s))⁻¹) = Real.pi by
      simpa only [sub_zero] using integral_Ioo_inv_sqrt_mul_sqrt ht.1,
    setIntegral_indicator measurableSet_Iic]
  have hst_int : ∫ s in Ioo (0 : ℝ) t ∩ Iic a₀, (√((t - s) * s))⁻¹ =
      ∫ s in Ioo (0 : ℝ) a₀, (√((t - s) * s))⁻¹ := by
    by_cases heq : a₀ = t
    · rw [show Ioo (0 : ℝ) t ∩ Iic a₀ = Ioo (0 : ℝ) a₀ by
        ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iic, heq]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.le⟩⟩]
    · have hlt : a₀ < t := lt_of_le_of_ne ha₀_le heq
      rw [show Ioo (0 : ℝ) t ∩ Iic a₀ = Ioc (0 : ℝ) a₀ by
        ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_lt hlt⟩, h.2⟩⟩,
        integral_Ioc_eq_integral_Ioo]
  rw [hst_int]
  have hexp_ge1 : 1 ≤ Real.exp (γ * t) := Real.one_le_exp (mul_nonneg hγ ht.1.le)
  have hb1 : A₁ * Real.pi ≤ (lam ^ 2 * Real.pi * √T / √(2 * Real.pi * α)) * C_main *
      Real.exp (γ * t) * lineHeatKernel (2 * α) t x ^ 2 := by
    have h1 : √t ≤ √T := Real.sqrt_le_sqrt ht.2
    have h2 : A₁ * Real.pi ≤ (lam ^ 2 * Real.pi * √T / √(2 * Real.pi * α)) * C_main *
        lineHeatKernel (2 * α) t x ^ 2 := by
      have heq : (lam ^ 2 * Real.pi * √T / √(2 * Real.pi * α)) * C_main *
            lineHeatKernel (2 * α) t x ^ 2 =
          (lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t x ^ 2 *
            √T * C_main * Real.pi := by ring
      rw [heq]; dsimp only [A₁]; gcongr
    exact h2.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hexp_ge1) (sq_nonneg _))
  have hb2 : A₂ * ∫ s in Ioo 0 t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹ ≤
      (1 / 2) * M * Real.exp (γ * t) * lineHeatKernel (2 * α) t x ^ 2 := by
    have heq : A₂ * ∫ s in Ioo 0 t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹ =
        M * Real.exp (γ * t) * lineHeatKernel (2 * α) t x ^ 2 *
          ((6 * Real.exp 1 * lam ^ 2 / √(2 * Real.pi * α)) *
            (√t * ∫ s in Ioo 0 t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹)) := by
      dsimp only [A₂]; ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hγ_contr (by positivity :
      0 ≤ M * Real.exp (γ * t) * lineHeatKernel (2 * α) t x ^ 2)
    linarith
  have hb3 : A₃ * ∫ s in Ioo 0 a₀, (√((t - s) * s))⁻¹ ≤
      (2 * B₂ * lam ^ 2 * Real.pi * √2 / √(2 * Real.pi * α)) * √a₀ *
        Real.exp (γ * t) * lineHeatKernel (2 * α) t x ^ 2 := by
    have hst := sqrt_mul_integral_Ioo_le_of_le ha₀_pos ha₀_le
    have h1 : A₃ * ∫ s in Ioo 0 a₀, (√((t - s) * s))⁻¹ ≤
        (2 * B₂ * lam ^ 2 * Real.pi * √2 / √(2 * Real.pi * α)) * √a₀ *
          lineHeatKernel (2 * α) t x ^ 2 := by
      have heq1 : A₃ * ∫ s in Ioo 0 a₀, (√((t - s) * s))⁻¹ =
          (2 * B₂ * lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t x ^ 2 *
            (√t * ∫ s in Ioo 0 a₀, (√((t - s) * s))⁻¹) := by dsimp only [A₃]; ring
      rw [heq1]; refine (mul_le_mul_of_nonneg_left hst (by positivity)).trans_eq ?_; ring
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hexp_ge1) (sq_nonneg _))
  exact (add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by ring)

private lemma narrowWedge_clampGrid_query_error {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    {B γ : ℝ} (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hZ14 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B * lineHeatKernel α t.val x ^ (2 * 7))
    (hγ_contr : ∀ t ∈ Ioc (0 : ℝ) T,
      (6 * Real.exp 1 * lam ^ 2 / √(2 * Real.pi * α)) *
        (√t * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹) ≤ 1 / 2)
    (g : ClampGrid) (hgα : g.α = α) (hglam : g.lam = lam) (hgT : g.T = T)
    (hga₀_pos : 0 < g.a₀) (hgdt_le : g.dt ≤ g.a₀)
    (hgLdx : (g.lNat : ℝ) * g.dx ≤ α * g.a₀)
    (htq_ge : ∀ q : Fin g.r, g.a₀ ≤ g.tq q)
    {V_grid : Fin g.K → Fin g.nX → Ω → ℝ} {V_query : Fin g.r → Ω → ℝ}
    (hReal : ClampGrid.IsClampGridRealization μ ℱ J g
      (fun t x ↦ lineHeatKernel α t x) V_grid V_query)
    {η_cell : ℝ} (hη_cell : 0 ≤ η_cell)
    (hcell : ∀ (m : Fin g.K) (l : Fin g.nX) (s y : ℝ) (hs : s ∈ Ioc (0 : ℝ) T)
      (htm : g.tGrid m.val ∈ Ioc (0 : ℝ) T), (s, y) ∈ g.cell m l →
      ∫ om, (Z om ⟨s, hs⟩ y - Z om ⟨g.tGrid m.val, htm⟩ (g.yGrid l.val)) ^ 2 ∂μ ≤ η_cell) :
    let B₂ : ℝ := 2 * B ^ ((1 : ℝ) / 7)
    let c_G : ℝ := (4 * Real.pi * α * T)⁻¹ * Real.exp (-((g.lNat : ℝ) ^ 2) / (2 * α * g.a₀))
    let C_main : ℝ := 2 * B₂ * Real.exp (-((g.lNat : ℝ) ^ 2) / (2 * α * T)) +
      12 * Real.exp 1 * B * (2 * Real.pi * α * g.a₀)⁻¹ ^ 6 / g.R ^ 12 + 3 * η_cell / c_G
    let E_err : ℝ := (lam ^ 2 * Real.pi * √T / √(2 * Real.pi * α)) * C_main +
      (2 * B₂ * lam ^ 2 * Real.pi * √2 / √(2 * Real.pi * α)) * √g.a₀
    ∀ q : Fin g.r,
      ∫ om, (Z om ⟨g.tq q, ⟨hga₀_pos.trans_le (htq_ge q), hgT ▸ (g.htq q).2⟩⟩ (g.xq q) -
          V_query q om) ^ 2 ∂μ ≤
        2 * E_err * Real.exp (γ * g.tq q) * lineHeatKernel (2 * α) (g.tq q) (g.xq q) ^ 2 := by
  intro B₂ c_G C_main E_err
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hcG_pos : 0 < c_G := by dsimp only [c_G]; positivity
  have hCmain_nn : 0 ≤ C_main := by dsimp only [C_main]; have := g.hR; positivity
  have hE_nn : 0 ≤ E_err := by dsimp only [E_err]; positivity
  have hne_grid : (Finset.univ : Finset (Fin g.K × Fin g.nX)).Nonempty :=
    ⟨(⟨0, g.hK⟩, ⟨0, g.nX_pos⟩), Finset.mem_univ _⟩
  have htGrid_ge : ∀ m : Fin g.K, g.a₀ ≤ g.tGrid m.val := fun m ↦ by
    rw [← g.tGrid_zero]; exact g.tGrid_strictMono.monotone (Nat.zero_le _)
  have htGrid_mem : ∀ m : Fin g.K, g.tGrid m.val ∈ Ioc (0 : ℝ) T := fun m ↦
    ⟨hga₀_pos.trans_le (htGrid_ge m), hgT ▸ g.tGrid_le_T m.isLt.le⟩
  let wGrid : Fin g.K × Fin g.nX → ℝ := fun p ↦
    Real.exp (-(γ * g.tGrid p.1.val)) *
      (lineHeatKernel (2 * α) (g.tGrid p.1.val) (g.yGrid p.2.val) ^ 2)⁻¹ *
      ∫ om, (Z om ⟨g.tGrid p.1.val, htGrid_mem p.1⟩ (g.yGrid p.2.val) - V_grid p.1 p.2 om) ^ 2 ∂μ
  let M : ℝ := Finset.univ.sup' hne_grid wGrid
  have hM_nn : 0 ≤ M := by
    have h0 := Finset.le_sup' wGrid (Finset.mem_univ (⟨0, g.hK⟩, ⟨0, g.nX_pos⟩))
    have hw0 : 0 ≤ wGrid (⟨0, g.hK⟩, ⟨0, g.nX_pos⟩) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    exact hw0.trans h0
  have hM_bound : ∀ (m : Fin g.K) (l : Fin g.nX),
      ∫ om, (Z om ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val) - V_grid m l om) ^ 2 ∂μ ≤
        M * Real.exp (γ * g.tGrid m.val) *
          lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2 := fun m l ↦ by
    have hle := Finset.le_sup' wGrid (Finset.mem_univ (m, l))
    dsimp only [wGrid] at hle
    have hGpos : 0 < lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2 :=
      pow_pos (lineHeatKernel_pos (by linarith) (htGrid_mem m).1 _) 2
    have hmul := mul_le_mul_of_nonneg_right hle
      (mul_nonneg (Real.exp_pos (γ * g.tGrid m.val)).le hGpos.le)
    have hcancel : Real.exp (-(γ * g.tGrid m.val)) *
          (lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2)⁻¹ *
          (∫ om, (Z om ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val) - V_grid m l om) ^ 2 ∂μ) *
          (Real.exp (γ * g.tGrid m.val) *
            lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2) =
        ∫ om, (Z om ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val) - V_grid m l om) ^ 2 ∂μ := by
      have h1 : Real.exp (-(γ * g.tGrid m.val)) * Real.exp (γ * g.tGrid m.val) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : (lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2)⁻¹ *
          lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2 = 1 :=
        inv_mul_cancel₀ hGpos.ne'
      linear_combination (∫ om, (Z om ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val) -
        V_grid m l om) ^ 2 ∂μ) *
        ((lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2)⁻¹ *
          lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2 * h1 + h2)
    rw [hcancel] at hmul
    linarith
  have hstep : ∀ (t : Ioc (0 : ℝ) T) (_ : g.a₀ ≤ t.val) (x : ℝ) (V_pt : Ω → ℝ),
      V_pt =ᵐ[μ] (fun om ↦ lineHeatKernel α t.val x + J (g.schemeIntegrand V_grid t.val x) om) →
      ∫ om, (Z om t x - V_pt om) ^ 2 ∂μ ≤
        (E_err + (1 / 2) * M) * Real.exp (γ * t.val) * lineHeatKernel (2 * α) t.val x ^ 2 := by
    intro t ht_ge x V_pt hV_pt
    obtain ⟨hpZ, hZ_eq⟩ := hZ.mild_eq t x
    have hpS : IsLinePredictableWalshIntegrand μ ℱ T (g.schemeIntegrand V_grid t.val x) :=
      hgT ▸ hReal.scheme_pred t.val x
    have hdiff_ae : (fun om ↦ Z om t x - V_pt om) =ᵐ[μ]
        J (lineNarrowWedgeMildIntegrand α lam Z t x - g.schemeIntegrand V_grid t.val x) := by
      filter_upwards [hZ_eq, hV_pt, hJ.map_sub hpZ hpS] with om h1 h2 hsub
      rw [h1, h2, hsub, Pi.sub_apply]; ring
    have hcongr : ∫ om, (Z om t x - V_pt om) ^ 2 ∂μ =
        ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t x -
          g.schemeIntegrand V_grid t.val x) om) ^ 2 ∂μ :=
      integral_congr_ae (hdiff_ae.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
    rw [hcongr]
    rw [(hJ.isometry _ (hpZ.sub hpS)).2.2]
    let D_fun : ℝ × ℝ → Ω → ℝ := fun z om ↦
      lineNarrowWedgeMildIntegrand α lam Z t x z om - g.schemeIntegrand V_grid t.val x z om
    have hD_int : Integrable (fun p : (ℝ × ℝ) × Ω ↦ (D_fun p.1 p.2) ^ 2)
        (posHalfLineSpaceTimeMeasure.prod μ) := (hpZ.sub hpS).1.integrable_sq
    rw [show (fun zom : (ℝ × ℝ) × Ω ↦
          ((lineNarrowWedgeMildIntegrand α lam Z t x -
            g.schemeIntegrand V_grid t.val x) zom.1 zom.2) ^ 2) =
        fun p ↦ (D_fun p.1 p.2) ^ 2 from rfl,
      integral_prod _ hD_int]
    let Dom : ℝ × ℝ → ℝ := fun z ↦
      if 0 < z.1 ∧ z.1 < t.val then
        lam ^ 2 * lineHeatKernel α (t.val - z.1) (x - z.2) ^ 2 *
          lineHeatKernel (2 * α) z.1 z.2 ^ 2 *
          (C_main + 6 * Real.exp 1 * M * Real.exp (γ * z.1) +
            if z.1 ≤ g.a₀ then 2 * B₂ else 0)
      else 0
    have hDom_meas : Measurable Dom := by
      have hm1 : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < t.val} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)
      have hm2 : MeasurableSet {z : ℝ × ℝ | z.1 ≤ g.a₀} :=
        measurableSet_le measurable_fst measurable_const
      refine (((((measurable_const.mul (((measurable_lineHeatKernel α).comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd))).pow_const 2)).mul
        (((measurable_lineHeatKernel (2 * α)).comp measurable_id).pow_const 2)).mul
        ((measurable_const.add (measurable_const.mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)))).add
          (measurable_const.ite hm2 measurable_const))).ite hm1 measurable_const))
    have hinner_le : ∀ z : ℝ × ℝ, ∫ om, (D_fun z om) ^ 2 ∂μ ≤ Dom z := fun z ↦ by
      by_cases hzt : 0 < z.1 ∧ z.1 < t.val
      · dsimp only [Dom]; rw [ite_eq_left hzt]
        have hs_mem : z.1 ∈ Ioc (0 : ℝ) T := ⟨hzt.1, hzt.2.le.trans t.property.2⟩
        have hHZ : ∀ om, lineNarrowWedgeMildIntegrand α lam Z t x z om =
            lam * lineHeatKernel α (t.val - z.1) (x - z.2) * Z om ⟨z.1, hs_mem⟩ z.2 := fun om ↦ by
          rw [lineNarrowWedgeMildIntegrand_def, dite_eq_left hzt]
        by_cases hbox : z.1 ∈ Ioc g.a₀ g.T ∧ z.2 ∈ Ioc (-(g.lNat : ℝ)) (g.lNat : ℝ)
        · obtain ⟨m, l, hz_cell⟩ := (g.exists_cell_mem_iff z).mpr hbox
          have hHS : ∀ om, g.schemeIntegrand V_grid t.val x z om =
              lam * lineHeatKernel α (t.val - z.1) (x - z.2) * clampR g.R (V_grid m l om) :=
            fun om ↦ by
              rw [g.schemeIntegrand_of_mem_cell V_grid t.val x hz_cell hzt om, hgα, hglam]
          have hfact : ∀ om, (D_fun z om) ^ 2 =
              lam ^ 2 * lineHeatKernel α (t.val - z.1) (x - z.2) ^ 2 *
                (Z om ⟨z.1, hs_mem⟩ z.2 - clampR g.R (V_grid m l om)) ^ 2 := fun om ↦ by
            dsimp only [D_fun]; rw [hHZ om, hHS om]; ring
          simp_rw [hfact, integral_const_mul]
          rw [mul_assoc (lam ^ 2 * lineHeatKernel α (t.val - z.1) (x - z.2) ^ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let u : Ω → ℝ := fun om ↦ Z om ⟨z.1, hs_mem⟩ z.2
          let v : Ω → ℝ := fun om ↦ Z om ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val)
          let w : Ω → ℝ := V_grid m l
          have hu2 : MemLp u 2 μ := memLp_two_of_memLp_even (by norm_num) (hZ14 ⟨z.1, hs_mem⟩ z.2).1
          have hv14 : MemLp v ((2 * 7 : ℕ) : ℝ≥0∞) μ := (hZ14 ⟨g.tGrid m.val, htGrid_mem m⟩ _).1
          have hv2 : MemLp v 2 μ := memLp_two_of_memLp_even (by norm_num) hv14
          have hw2 : MemLp w 2 μ := hReal.grid_memLp m l
          have hcw_lp : MemLp (fun om ↦ clampR g.R (w om)) 2 μ :=
            (memLp_top_of_bound ((measurable_clampR g.R).comp
              ((hReal.grid_meas m l).mono (ℱ.le _) le_rfl)).aestronglyMeasurable g.R
              (.of_forall fun om ↦ by
                rw [Real.norm_eq_abs]; exact abs_clampR_le g.hR.le _)).mono_exponent le_top
          have h1_int : Integrable (fun om ↦ 3 * (u om - v om) ^ 2) μ :=
            (hu2.sub hv2).integrable_sq.const_mul 3
          have h2_int : Integrable (fun om ↦ 3 * (v om ^ 14 / g.R ^ 12)) μ :=
            ((integrable_pow_even_of_memLp (by norm_num) hv14).div_const _).const_mul 3
          have h3_int : Integrable (fun om ↦ 3 * (v om - w om) ^ 2) μ :=
            (hv2.sub hw2).integrable_sq.const_mul 3
          have h12_int : Integrable (fun om ↦ 3 * (u om - v om) ^ 2 +
              3 * (v om ^ 14 / g.R ^ 12)) μ := h1_int.add h2_int
          have hmono := integral_mono (hu2.sub hcw_lp).integrable_sq
            (h12_int.add h3_int)
            (fun om ↦ sq_sub_clampR_three_nw g.hR (u om) (v om) (w om))
          dsimp only [Pi.add_apply] at hmono
          rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_div] at hmono
          have hy_box : |z.2| ≤ (g.lNat : ℝ) := abs_le.mpr ⟨hbox.2.1.le, hbox.2.2⟩
          have hyl_box : |g.yGrid l.val| ≤ (g.lNat : ℝ) := by
            have h0 : -(g.lNat : ℝ) ≤ g.yGrid l.val := by
              rw [← g.yGrid_zero]; exact g.yGrid_strictMono.monotone (Nat.zero_le _)
            have hN : g.yGrid l.val ≤ (g.lNat : ℝ) := by
              rw [← g.yGrid_nX]; exact g.yGrid_strictMono.monotone l.isLt.le
            exact abs_le.mpr ⟨h0, hN⟩
          have hdy : |z.2 - g.yGrid l.val| ≤ g.dx := by
            rw [abs_of_nonneg (sub_nonneg.mpr hz_cell.2.1.le)]
            linarith [hz_cell.2.2, g.yGrid_succ_sub l.val]
          have hs_le : z.1 ≤ g.tGrid m.val + g.a₀ := by
            linarith [hz_cell.1.2, g.tGrid_succ_sub m.val]
          have hratio : lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2 ≤
              2 * Real.exp 1 * lineHeatKernel (2 * α) z.1 z.2 ^ 2 :=
            lineHeatKernel_two_alpha_sq_cell_ratio hα hga₀_pos (htGrid_ge m) hz_cell.1.1 hs_le
              hyl_box hy_box hdy hgLdx
          have hcG_le : c_G ≤ lineHeatKernel (2 * α) z.1 z.2 ^ 2 :=
            lineHeatKernel_two_alpha_sq_ge_box hα hga₀_pos hbox.1.1.le hs_mem.2 hy_box
          have hb1 : 3 * ∫ om, (u om - v om) ^ 2 ∂μ ≤
              (3 * η_cell / c_G) * lineHeatKernel (2 * α) z.1 z.2 ^ 2 := by
            have hc1 : ∫ om, (u om - v om) ^ 2 ∂μ ≤ η_cell :=
              hcell m l z.1 z.2 hs_mem (htGrid_mem m) hz_cell
            calc 3 * ∫ om, (u om - v om) ^ 2 ∂μ
                ≤ 3 * η_cell := by linarith
              _ = (3 * η_cell / c_G) * c_G := (div_mul_cancel₀ _ hcG_pos.ne').symm
              _ ≤ (3 * η_cell / c_G) * lineHeatKernel (2 * α) z.1 z.2 ^ 2 :=
                  mul_le_mul_of_nonneg_left hcG_le (by positivity)
          have hb2 : 3 * ((∫ om, v om ^ 14 ∂μ) / g.R ^ 12) ≤
              (12 * Real.exp 1 * B * (2 * Real.pi * α * g.a₀)⁻¹ ^ 6 / g.R ^ 12) *
                lineHeatKernel (2 * α) z.1 z.2 ^ 2 := by
            have h14 := (hZ14 ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val)).2
            have hGsq_le : lineHeatKernel α (g.tGrid m.val) (g.yGrid l.val) ^ 2 ≤
                (2 * Real.pi * α * g.a₀)⁻¹ := by
              have h1 := pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _)
                (lineHeatKernel_le hα (htGrid_mem m).1 (g.yGrid l.val)) 2
              have hpos : 0 < 2 * Real.pi * α * g.tGrid m.val := by
                have := (htGrid_mem m).1; positivity
              have hrp : ((2 * Real.pi * α * g.tGrid m.val) ^ (-(1 / 2 : ℝ))) ^ 2 =
                  (2 * Real.pi * α * g.tGrid m.val)⁻¹ := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
                  show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
              rw [hrp] at h1
              exact h1.trans (inv_anti₀ (by positivity) (by
                have : 0 ≤ 2 * Real.pi * α := by positivity
                nlinarith [htGrid_ge m]))
            have hG14 : lineHeatKernel α (g.tGrid m.val) (g.yGrid l.val) ^ 14 ≤
                (2 * Real.pi * α * g.a₀)⁻¹ ^ 6 *
                  (4 * Real.exp 1 * lineHeatKernel (2 * α) z.1 z.2 ^ 2) := by
              have hsplit : lineHeatKernel α (g.tGrid m.val) (g.yGrid l.val) ^ 14 =
                  (lineHeatKernel α (g.tGrid m.val) (g.yGrid l.val) ^ 2) ^ 6 *
                    lineHeatKernel α (g.tGrid m.val) (g.yGrid l.val) ^ 2 := by ring
              rw [hsplit]
              have h6 : (lineHeatKernel α (g.tGrid m.val) (g.yGrid l.val) ^ 2) ^ 6 ≤
                  (2 * Real.pi * α * g.a₀)⁻¹ ^ 6 :=
                pow_le_pow_left₀ (sq_nonneg _) hGsq_le 6
              have h2 : lineHeatKernel α (g.tGrid m.val) (g.yGrid l.val) ^ 2 ≤
                  4 * Real.exp 1 * lineHeatKernel (2 * α) z.1 z.2 ^ 2 :=
                (lineHeatKernel_sq_le_two_mul_two_alpha_sq hα (htGrid_mem m).1 _).trans
                  (by linarith)
              exact mul_le_mul h6 h2 (sq_nonneg _) (by positivity)
            have hnum : ∫ om, v om ^ 14 ∂μ ≤
                4 * Real.exp 1 * B * (2 * Real.pi * α * g.a₀)⁻¹ ^ 6 *
                  lineHeatKernel (2 * α) z.1 z.2 ^ 2 := by
              calc ∫ om, v om ^ 14 ∂μ
                  ≤ B * lineHeatKernel α (g.tGrid m.val) (g.yGrid l.val) ^ 14 := h14
                _ ≤ B * ((2 * Real.pi * α * g.a₀)⁻¹ ^ 6 *
                      (4 * Real.exp 1 * lineHeatKernel (2 * α) z.1 z.2 ^ 2)) :=
                    mul_le_mul_of_nonneg_left hG14 hB
                _ = _ := by ring
            have hdiv := div_le_div_of_nonneg_right hnum
              (by have := g.hR; positivity : 0 ≤ g.R ^ 12)
            have hmul3 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 3)
            refine hmul3.trans_eq ?_; ring
          have hb3 : 3 * ∫ om, (v om - w om) ^ 2 ∂μ ≤
              (6 * Real.exp 1 * M * Real.exp (γ * z.1)) * lineHeatKernel (2 * α) z.1 z.2 ^ 2 := by
            have hexp_t : Real.exp (γ * g.tGrid m.val) ≤ Real.exp (γ * z.1) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_cell.1.1.le hγ)
            have h1 := hM_bound m l
            have h2 : M * Real.exp (γ * g.tGrid m.val) *
                  lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2 ≤
                M * Real.exp (γ * z.1) *
                  (2 * Real.exp 1 * lineHeatKernel (2 * α) z.1 z.2 ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_t hM_nn) hratio (sq_nonneg _)
                (by positivity)
            linarith
          have htail_nn : 0 ≤ 2 * B₂ * Real.exp (-((g.lNat : ℝ) ^ 2) / (2 * α * T)) *
              lineHeatKernel (2 * α) z.1 z.2 ^ 2 := by positivity
          have hst_nn : 0 ≤ (if z.1 ≤ g.a₀ then 2 * B₂ else 0) *
              lineHeatKernel (2 * α) z.1 z.2 ^ 2 := by split_ifs <;> positivity
          dsimp only [Pi.sub_apply] at hmono
          change ∫ om, (u om - clampR g.R (w om)) ^ 2 ∂μ ≤ _
          dsimp only [C_main]
          rw [mul_comm (lineHeatKernel (2 * α) z.1 z.2 ^ 2)]
          simp only [add_mul]; linarith
        · have hHS : ∀ om, g.schemeIntegrand V_grid t.val x z om = 0 := fun om ↦
            g.schemeIntegrand_of_not_mem V_grid t.val x om (Or.inl hbox)
          have hfact : ∀ om, (D_fun z om) ^ 2 =
              lam ^ 2 * lineHeatKernel α (t.val - z.1) (x - z.2) ^ 2 *
                (Z om ⟨z.1, hs_mem⟩ z.2) ^ 2 := fun om ↦ by
            dsimp only [D_fun]; rw [hHZ om, hHS om, sub_zero]; ring
          simp_rw [hfact, integral_const_mul]
          rw [mul_assoc (lam ^ 2 * lineHeatKernel α (t.val - z.1) (x - z.2) ^ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hZ2 := (narrowWedge_sq_le_of_pow14 hB (lineHeatKernel_nonneg _ _ _)
            (hZ14 ⟨z.1, hs_mem⟩ z.2)).2
          by_cases hst : z.1 ≤ g.a₀
          · rw [ite_eq_left hst]
            have hG2 := lineHeatKernel_sq_le_two_mul_two_alpha_sq hα hzt.1 z.2
            have h1 : ∫ om, (Z om ⟨z.1, hs_mem⟩ z.2) ^ 2 ∂μ ≤
                2 * B₂ * lineHeatKernel (2 * α) z.1 z.2 ^ 2 := by
              calc ∫ om, (Z om ⟨z.1, hs_mem⟩ z.2) ^ 2 ∂μ
                  ≤ B₂ * lineHeatKernel α z.1 z.2 ^ 2 := hZ2
                _ ≤ B₂ * (2 * lineHeatKernel (2 * α) z.1 z.2 ^ 2) :=
                    mul_le_mul_of_nonneg_left hG2 hB₂_nn
                _ = _ := by ring
            have hnn : 0 ≤ lineHeatKernel (2 * α) z.1 z.2 ^ 2 *
                (C_main + 6 * Real.exp 1 * M * Real.exp (γ * z.1)) := by positivity
            rw [mul_add]
            linarith [mul_comm (lineHeatKernel (2 * α) z.1 z.2 ^ 2) (2 * B₂)]
          · rw [ite_eq_right hst, add_zero]
            have hz1_in : z.1 ∈ Ioc g.a₀ g.T := ⟨lt_of_not_ge hst, hgT.symm ▸ hs_mem.2⟩
            have hz2_out : z.2 ∉ Ioc (-(g.lNat : ℝ)) (g.lNat : ℝ) := fun h ↦ hbox ⟨hz1_in, h⟩
            have hL_le : (g.lNat : ℝ) ≤ |z.2| := by
              by_contra hlt
              have habs := abs_lt.mp (lt_of_not_ge hlt)
              exact hz2_out ⟨habs.1, habs.2.le⟩
            have hGtail := lineHeatKernel_sq_le_tail_two_alpha_sq hα hzt.1 hs_mem.2
              (Nat.cast_nonneg g.lNat) hL_le
            have h1 : ∫ om, (Z om ⟨z.1, hs_mem⟩ z.2) ^ 2 ∂μ ≤
                (2 * B₂ * Real.exp (-((g.lNat : ℝ) ^ 2) / (2 * α * T))) *
                  lineHeatKernel (2 * α) z.1 z.2 ^ 2 := by
              calc ∫ om, (Z om ⟨z.1, hs_mem⟩ z.2) ^ 2 ∂μ
                  ≤ B₂ * lineHeatKernel α z.1 z.2 ^ 2 := hZ2
                _ ≤ B₂ * (2 * Real.exp (-((g.lNat : ℝ) ^ 2) / (2 * α * T)) *
                      lineHeatKernel (2 * α) z.1 z.2 ^ 2) :=
                    mul_le_mul_of_nonneg_left hGtail hB₂_nn
                _ = _ := by ring
            have hnn : 0 ≤ (12 * Real.exp 1 * B * (2 * Real.pi * α * g.a₀)⁻¹ ^ 6 / g.R ^ 12 +
                3 * η_cell / c_G + 6 * Real.exp 1 * M * Real.exp (γ * z.1)) *
                lineHeatKernel (2 * α) z.1 z.2 ^ 2 := by
              have := g.hR; positivity
            dsimp only [C_main]
            rw [mul_comm (lineHeatKernel (2 * α) z.1 z.2 ^ 2)]
            simp only [add_mul] at hnn ⊢; linarith
      · dsimp only [Dom]; rw [ite_eq_right hzt]
        have hzero : ∀ om, D_fun z om = 0 := fun om ↦ by
          dsimp only [D_fun]
          rw [g.schemeIntegrand_of_not_mem V_grid t.val x om (Or.inr hzt), sub_zero,
            lineNarrowWedgeMildIntegrand_def]
          exact dite_eq_right hzt
        simp [hzero]
    let g_s : ℝ → ℝ := fun s ↦
      (lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t.val x ^ 2 *
        (√t.val * (√((t.val - s) * s))⁻¹) *
        (C_main + 6 * Real.exp 1 * M * Real.exp (γ * s) +
          if s ≤ g.a₀ then 2 * B₂ else 0)
    have hinner_Dom : ∀ s : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (Dom (s, y)) ≤
        (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal (g_s s)) s := fun s ↦ by
      by_cases hs : 0 < s ∧ s < t.val
      · rw [indicator_of_mem hs]
        let coef : ℝ := lam ^ 2 * (C_main + 6 * Real.exp 1 * M * Real.exp (γ * s) +
          if s ≤ g.a₀ then 2 * B₂ else 0)
        have hcoef_nn : 0 ≤ coef := by dsimp only [coef]; split_ifs <;> positivity
        have hDom_eq : (fun y : ℝ ↦ Dom (s, y)) = fun y ↦
            coef * (lineHeatKernel α (t.val - s) (x - y) ^ 2 * lineHeatKernel (2 * α) s y ^ 2) := by
          ext y; dsimp only [Dom, coef]; rw [ite_eq_left hs]; ring
        have hint_y : Integrable (fun y : ℝ ↦ Dom (s, y)) := by
          rw [hDom_eq]
          exact (integrable_lineHeatKernel_sq_mul_two_alpha_sq hα hs.1 hs.2 x).const_mul coef
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun y ↦ by
          rw [hDom_eq]; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hDom_eq, MeasureTheory.integral_const_mul]
        refine (mul_le_mul_of_nonneg_left
          (integral_lineHeatKernel_sq_mul_two_alpha_sq_le hα hs.1 hs.2 x) hcoef_nn).trans_eq ?_
        dsimp only [coef, g_s]; ring
      · rw [indicator_of_notMem hs]
        have h0 : ∀ y : ℝ, Dom (s, y) = 0 := fun y ↦ by dsimp only [Dom]; exact ite_eq_right hs
        simp [h0]
    have hbase : IntegrableOn (fun s : ℝ ↦ (√((t.val - s) * s))⁻¹) (Ioo 0 t.val) := by
      simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt t.property.1
    have hgs_int : IntegrableOn g_s (Ioo 0 t.val) := by
      let C_ub : ℝ := (lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t.val x ^ 2 *
        √t.val * (C_main + 6 * Real.exp 1 * M * Real.exp (γ * t.val) + 2 * B₂)
      refine (hbase.const_mul C_ub).mono' ?_ ?_
      · have hm2 : MeasurableSet {s : ℝ | s ≤ g.a₀} :=
          measurableSet_le measurable_id measurable_const
        have hgs_m : Measurable g_s :=
          ((measurable_const.mul (measurable_const.mul
            (((measurable_const.sub measurable_id).mul measurable_id).sqrt.inv))).mul
            ((measurable_const.add (measurable_const.mul
              (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))).add
              (measurable_const.ite hm2 measurable_const)))
        exact hgs_m.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (by dsimp only [g_s]; split_ifs <;> positivity)]
        have hexp : Real.exp (γ * s) ≤ Real.exp (γ * t.val) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hγ)
        have hst_le : (if s ≤ g.a₀ then 2 * B₂ else 0) ≤ 2 * B₂ := by
          split_ifs <;> linarith
        have hsum : C_main + 6 * Real.exp 1 * M * Real.exp (γ * s) +
              (if s ≤ g.a₀ then 2 * B₂ else 0) ≤
            C_main + 6 * Real.exp 1 * M * Real.exp (γ * t.val) + 2 * B₂ := by
          have hme := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 6 * Real.exp 1 * M)
          linarith
        dsimp only [g_s, C_ub]
        have hpre : 0 ≤ (lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t.val x ^ 2 *
            (√t.val * (√((t.val - s) * s))⁻¹) := by positivity
        calc (lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t.val x ^ 2 *
              (√t.val * (√((t.val - s) * s))⁻¹) *
              (C_main + 6 * Real.exp 1 * M * Real.exp (γ * s) +
                if s ≤ g.a₀ then 2 * B₂ else 0)
            ≤ (lam ^ 2 / √(2 * Real.pi * α)) * lineHeatKernel (2 * α) t.val x ^ 2 *
              (√t.val * (√((t.val - s) * s))⁻¹) *
              (C_main + 6 * Real.exp 1 * M * Real.exp (γ * t.val) + 2 * B₂) :=
              mul_le_mul_of_nonneg_left hsum hpre
          _ = _ := by ring
    have hDom_nn : ∀ z, 0 ≤ Dom z := fun z ↦ by
      dsimp only [Dom]
      by_cases hzt : 0 < z.1 ∧ z.1 < t.val
      · rw [ite_eq_left hzt]
        exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          (add_nonneg (add_nonneg hCmain_nn (mul_nonneg (mul_nonneg (mul_nonneg
            (by norm_num) (Real.exp_pos 1).le) hM_nn) (Real.exp_pos _).le))
            (by split_ifs <;> linarith [hB₂_nn]))
      · rw [ite_eq_right hzt]
    have hgs_nn : ∀ s, 0 ≤ g_s s := fun s ↦ by
      dsimp only [g_s]
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
        (sq_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))))
        (add_nonneg (add_nonneg hCmain_nn (mul_nonneg (mul_nonneg (mul_nonneg
          (by norm_num) (Real.exp_pos 1).le) hM_nn) (Real.exp_pos _).le))
          (by split_ifs <;> linarith [hB₂_nn]))
    have hDom_lint : ∫⁻ z, ENNReal.ofReal (Dom z) ∂posHalfLineSpaceTimeMeasure ≤
        ENNReal.ofReal (∫ s in Ioo 0 t.val, g_s s) := by
      rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hDom_meas.ennreal_ofReal.aemeasurable]
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal (Dom (s, y))
          ≤ ∫⁻ s in Ioi (0 : ℝ), (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal (g_s s)) s :=
            lintegral_mono hinner_Dom
        _ = ∫⁻ s in Ioo 0 t.val, ENNReal.ofReal (g_s s) := by
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        _ = ENNReal.ofReal (∫ s in Ioo 0 t.val, g_s s) :=
            (ofReal_integral_eq_lintegral_ofReal hgs_int (.of_forall hgs_nn)).symm
    have hDom_int : Integrable Dom posHalfLineSpaceTimeMeasure := by
      refine ⟨hDom_meas.aestronglyMeasurable, ?_⟩
      change ∫⁻ z, ‖Dom z‖ₑ ∂posHalfLineSpaceTimeMeasure < ⊤
      simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hDom_nn _)]
      exact hDom_lint.trans_lt ENNReal.ofReal_lt_top
    have hDom_le : ∫ z, Dom z ∂posHalfLineSpaceTimeMeasure ≤ ∫ s in Ioo 0 t.val, g_s s := by
      rw [← ofReal_integral_eq_lintegral_ofReal hDom_int (.of_forall hDom_nn)] at hDom_lint
      exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo
        fun s _ ↦ hgs_nn s)).mp hDom_lint
    have hgs_le : ∫ s in Ioo 0 t.val, g_s s ≤
        (E_err + (1 / 2) * M) * Real.exp (γ * t.val) * lineHeatKernel (2 * α) t.val x ^ 2 := by
      simpa only [g_s, E_err, add_assoc] using narrowWedge_gs_integral_le hα hγ hga₀_pos ht_ge
          t.property
        hB₂_nn hCmain_nn hM_nn (hγ_contr t.val t.property) (x := x)
    have hD_prod_int : Integrable (fun z ↦ ∫ om, (D_fun z om) ^ 2 ∂μ)
        posHalfLineSpaceTimeMeasure := hD_int.integral_prod_left
    exact (integral_mono hD_prod_int hDom_int hinner_le).trans (hDom_le.trans hgs_le)
  have hM_le : M ≤ E_err + (1 / 2) * M := by
    refine Finset.sup'_le hne_grid _ fun p _ ↦ ?_
    rcases p with ⟨m, l⟩
    have h1 := hstep ⟨g.tGrid m.val, htGrid_mem m⟩ (htGrid_ge m) (g.yGrid l.val)
      (V_grid m l) (hReal.grid_eq m l)
    dsimp only [wGrid]
    have hGpos : 0 < lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2 :=
      pow_pos (lineHeatKernel_pos (by linarith) (htGrid_mem m).1 _) 2
    have hmul := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.exp_pos (-(γ * g.tGrid m.val))).le (inv_nonneg.mpr hGpos.le))
    have hcancel : Real.exp (-(γ * g.tGrid m.val)) *
          (lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2)⁻¹ *
          ((E_err + (1 / 2) * M) * Real.exp (γ * g.tGrid m.val) *
            lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2) =
        E_err + (1 / 2) * M := by
      have h1e : Real.exp (-(γ * g.tGrid m.val)) * Real.exp (γ * g.tGrid m.val) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2e : (lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2)⁻¹ *
          lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2 = 1 :=
        inv_mul_cancel₀ hGpos.ne'
      linear_combination (E_err + (1 / 2) * M) *
        ((lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2)⁻¹ *
          lineHeatKernel (2 * α) (g.tGrid m.val) (g.yGrid l.val) ^ 2 * h1e + h2e)
    linarith
  have hM_2E : M ≤ 2 * E_err := by linarith
  intro q
  have hq := hstep ⟨g.tq q, ⟨hga₀_pos.trans_le (htq_ge q), hgT ▸ (g.htq q).2⟩⟩
    (htq_ge q) (g.xq q) (V_query q) (hReal.query_eq q)
  calc ∫ om, (Z om ⟨g.tq q, ⟨hga₀_pos.trans_le (htq_ge q), hgT ▸ (g.htq q).2⟩⟩ (g.xq q) -
        V_query q om) ^ 2 ∂μ
      ≤ (E_err + (1 / 2) * M) * Real.exp (γ * g.tq q) *
          lineHeatKernel (2 * α) (g.tq q) (g.xq q) ^ 2 := hq
    _ ≤ (2 * E_err) * Real.exp (γ * g.tq q) *
          lineHeatKernel (2 * α) (g.tq q) (g.xq q) ^ 2 := by
        have : E_err + (1 / 2) * M ≤ 2 * E_err := by linarith
        gcongr

/-- **Path-law uniqueness for narrow-wedge mild SHE solutions** on $(0, T]$: any two narrow-wedge
mild Itô–Walsh solutions on possibly different Walsh spaces have the exact same law on
$C((0, T], C(\mathbb{R}))$. -/
theorem narrowWedgeMildShe_law_unique {Ω₁ Ω₂ : Type*}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {ℱ₁ : Filtration ℝ mΩ₁}
    {W₁ : (ℝ × ℝ → ℝ) → Ω₁ → ℝ} {J₁ : (ℝ × ℝ → Ω₁ → ℝ) → Ω₁ → ℝ}
    {μ₂ : Measure Ω₂} {ℱ₂ : Filtration ℝ mΩ₂}
    {W₂ : (ℝ × ℝ → ℝ) → Ω₂ → ℝ} {J₂ : (ℝ × ℝ → Ω₂ → ℝ) → Ω₂ → ℝ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hJ₁ : IsLineWalshIntegralFor μ₁ ℱ₁ T W₁ J₁)
    (hJ₂ : IsLineWalshIntegralFor μ₂ ℱ₂ T W₂ J₂)
    {Z₁ : Ω₁ → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} {Z₂ : Ω₂ → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsNarrowWedgeMildSheSolution μ₁ ℱ₁ T J₁ α lam Z₁)
    (hZ₂ : IsNarrowWedgeMildSheSolution μ₂ ℱ₂ T J₂ α lam Z₂) :
    μ₁.map Z₁ = μ₂.map Z₂ := by
  have : IsProbabilityMeasure μ₁ := hJ₁.whiteNoise.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hJ₂.whiteNoise.isProbabilityMeasure
  obtain ⟨B₁, hB₁, hZ14₁⟩ := narrowWedgeMildShe_memLp_pow14 hα hT hJ₁ hZ₁
  obtain ⟨B₂', hB₂', hZ14₂⟩ := narrowWedgeMildShe_memLp_pow14 hα hT hJ₂ hZ₂
  let B : ℝ := max B₁ B₂'
  have hB : 0 ≤ B := le_trans hB₁ (le_max_left _ _)
  have hZ14_1 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z₁ om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ₁ ∧
        ∫ om, (Z₁ om t x) ^ (2 * 7) ∂μ₁ ≤ B * lineHeatKernel α t.val x ^ (2 * 7) := fun t x ↦
    ⟨(hZ14₁ t x).1, (hZ14₁ t x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (lineHeatKernel_nonneg _ _ _) _))⟩
  have hZ14_2 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z₂ om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ₂ ∧
        ∫ om, (Z₂ om t x) ^ (2 * 7) ∂μ₂ ≤ B * lineHeatKernel α t.val x ^ (2 * 7) := fun t x ↦
    ⟨(hZ14₂ t x).1, (hZ14₂ t x).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (lineHeatKernel_nonneg _ _ _) _))⟩
  obtain ⟨A₁, hA₁_nn, hA₁⟩ := walsh_narrowWedgeMild_increment_exists (lam := lam) hα hT hB hJ₁
  obtain ⟨A₂, hA₂_nn, hA₂⟩ := walsh_narrowWedgeMild_increment_exists (lam := lam) hα hT hB hJ₂
  let A_inc : ℕ → ℝ := fun j ↦ max (A₁ j) (A₂ j)
  have hAinc_nn : ∀ j, 0 ≤ A_inc j := fun j ↦ (hA₁_nn j).trans (le_max_left _ _)
  have : LocallyCompactSpace (Ioc (0 : ℝ) T) :=
    (isOpen_Ioi.isLocallyClosed.inter isClosed_Iic.isLocallyClosed).locallyCompactSpace
  refine measure_eq_of_charFun_eval_curry fun r tq xq ξ ↦ ?_
  have hcont_ev : Continuous (fun F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
      Complex.exp (↑(∑ q : Fin r, ξ q * F (tq q) (xq q)) * Complex.I)) := by
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin r)))
      (by simpa using continuous_const) fun a s ha ih ↦ ?_
    rw [show (fun F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ ∑ q ∈ insert a s, ξ q * F (tq q) (xq q)) =
      fun F ↦ ξ a * F (tq a) (xq a) + ∑ q ∈ s, ξ q * F (tq q) (xq q) from
      funext fun F ↦ Finset.sum_insert ha]
    exact (continuous_const.mul ((continuous_eval_const (xq a)).comp
      (continuous_eval_const (tq a)))).add ih
  rw [integral_map hZ₁.measurable.aemeasurable hcont_ev.aestronglyMeasurable,
    integral_map hZ₂.measurable.aemeasurable hcont_ev.aestronglyMeasurable]
  by_cases hr : r = 0
  · subst hr; simp
  have hne_r : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hr⟩, Finset.mem_univ _⟩
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Complex.dist_eq]
  let B₂ : ℝ := 2 * B ^ ((1 : ℝ) / 7)
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  let K_diff : ℝ := 6 * Real.exp 1 * lam ^ 2 / √(2 * Real.pi * α)
  have hc_pos : 0 < (2 * (K_diff + 1))⁻¹ := by positivity
  obtain ⟨γ, hγ, hγ_bd⟩ := exists_exp_weight_inv_sqrt_mul_sqrt_le hT hc_pos
  have hγ_contr : ∀ t ∈ Ioc (0 : ℝ) T,
      K_diff * (√t * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹) ≤
        1 / 2 := fun t ht ↦ by
    calc K_diff * (√t * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹)
        ≤ K_diff * (2 * (K_diff + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (hγ_bd t ht) (by positivity)
      _ ≤ (K_diff + 1) * (2 * (K_diff + 1))⁻¹ := by gcongr; linarith
      _ = 1 / 2 := by
          have hne : K_diff + 1 ≠ 0 := by positivity
          field_simp [hne]
  let W_q : ℝ := (r : ℝ) * ∑ q : Fin r, ξ q ^ 2 *
    (Real.exp (γ * (tq q).val) * lineHeatKernel (2 * α) (tq q).val (xq q) ^ 2)
  have hWq_nn : 0 ≤ W_q :=
    mul_nonneg (Nat.cast_nonneg r) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let η : ℝ := (ε / 2) ^ 2 / (2 * (W_q + 1))
  have hη_pos : 0 < η := by positivity
  -- Step 1: choose cutoff δ₀ = T / (J_t + 1) below min_q tq q and making small-time error ≤ η/4
  let t_min : ℝ := Finset.univ.inf' hne_r fun q ↦ (tq q).val
  have htmin_pos : 0 < t_min :=
    (Finset.lt_inf'_iff hne_r).mpr fun q _ ↦ (tq q).property.1
  let C_st : ℝ := 2 * B₂ * lam ^ 2 * Real.pi * √2 / √(2 * Real.pi * α)
  let δ_target : ℝ := min t_min (((η / 4) / (C_st + 1)) ^ 2)
  have hδt_pos : 0 < δ_target := lt_min htmin_pos (by positivity)
  obtain ⟨J_t, hJt, hJt_div⟩ := exists_nat_ge_div (a := T) hδt_pos
  let δ₀ : ℝ := T / ((J_t : ℝ) + 1)
  have hδ₀_pos : 0 < δ₀ := div_pos hT (by positivity)
  have hδ₀_lt_T : δ₀ < T := by
    dsimp only [δ₀]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ (J_t : ℝ) := by exact_mod_cast hJt
    nlinarith
  have hδ₀_le_target : δ₀ ≤ δ_target := by
    have h1 : δ₀ ≤ T / (J_t : ℝ) :=
      div_le_div_of_nonneg_left hT.le (by positivity) (by linarith)
    exact h1.trans hJt_div
  have hst_bd : C_st * √δ₀ ≤ η / 4 := by
    have hsq : √δ₀ ≤ (η / 4) / (C_st + 1) := by
      calc √δ₀ ≤ √(((η / 4) / (C_st + 1)) ^ 2) :=
            Real.sqrt_le_sqrt (hδ₀_le_target.trans (min_le_right _ _))
        _ = (η / 4) / (C_st + 1) := Real.sqrt_sq (by positivity)
    calc C_st * √δ₀ ≤ (C_st + 1) * ((η / 4) / (C_st + 1)) :=
          mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by positivity)
      _ = η / 4 := mul_div_cancel₀ _ (by positivity)
  have htq_ge : ∀ q : Fin r, δ₀ ≤ (tq q).val := fun q ↦
    (hδ₀_le_target.trans (min_le_left _ _)).trans (Finset.inf'_le _ (Finset.mem_univ q))
  -- Step 2: choose spatial cutoff lNat making spatial tail ≤ η/4
  let C_pre : ℝ := lam ^ 2 * Real.pi * √T / √(2 * Real.pi * α)
  obtain ⟨L₀, hL₀, hL₀_bd⟩ :=
    exists_nat_exp_neg_le (C_pre * (2 * B₂)) (show 0 < η / 4 by positivity)
  let lNat : ℕ := max 1 (⌈2 * α * T * (L₀ : ℝ)⌉₊ + 1)
  have hL : 1 ≤ lNat := le_max_left _ _
  have hL_bd : C_pre * (2 * B₂ * Real.exp (-((lNat : ℝ) ^ 2) / (2 * α * T))) ≤ η / 4 := by
    have hL_ge1 : (1 : ℝ) ≤ (lNat : ℝ) := by exact_mod_cast hL
    have hL_ge : 2 * α * T * (L₀ : ℝ) ≤ (lNat : ℝ) := by
      have h1 : 2 * α * T * (L₀ : ℝ) ≤ (⌈2 * α * T * (L₀ : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈2 * α * T * (L₀ : ℝ)⌉₊ : ℝ) ≤ (lNat : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right 1 _)
      exact h1.trans h2
    have hsq : (L₀ : ℝ) ≤ (lNat : ℝ) ^ 2 / (2 * α * T) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hexp : Real.exp (-((lNat : ℝ) ^ 2) / (2 * α * T)) ≤ Real.exp (-(L₀ : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      simpa only [neg_div] using neg_le_neg hsq
    calc C_pre * (2 * B₂ * Real.exp (-((lNat : ℝ) ^ 2) / (2 * α * T)))
        = (C_pre * (2 * B₂)) * Real.exp (-((lNat : ℝ) ^ 2) / (2 * α * T)) := by ring
      _ ≤ (C_pre * (2 * B₂)) * Real.exp (-(L₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ η / 4 := hL₀_bd
  -- Step 3: choose clamp height R making truncation error ≤ η/4
  let C_trunc : ℝ := C_pre * (12 * Real.exp 1 * B * (2 * Real.pi * α * δ₀)⁻¹ ^ 6)
  obtain ⟨R, hR, hR_bd⟩ := exists_pos_div_pow12_le C_trunc (show 0 < η / 4 by positivity)
  -- Step 4: choose discretization target η_cell and grid sizes K, mX
  let c_G : ℝ := (4 * Real.pi * α * T)⁻¹ * Real.exp (-((lNat : ℝ) ^ 2) / (2 * α * δ₀))
  have hcG_pos : 0 < c_G := by dsimp only [c_G]; positivity
  let C_disc : ℝ := C_pre * (3 / c_G)
  let η_cell : ℝ := (η / 4) / (C_disc + 1)
  have hη_cell_pos : 0 < η_cell := by positivity
  obtain ⟨L_ker, hLker, hG_lip⟩ := abs_lineHeatKernel_sub_le_of_ge hα hδ₀_pos
  have hne_Jt : (Finset.range J_t).Nonempty := ⟨0, Finset.mem_range.mpr hJt⟩
  let A_max : ℝ := (Finset.range J_t).sup' hne_Jt A_inc
  have hAmax_nn : 0 ≤ A_max :=
    (hAinc_nn 0).trans (Finset.le_sup' A_inc (Finset.mem_range.mpr hJt))
  let δ_G : ℝ := √(η_cell / 4) / (L_ker + 1) / 2
  let δ_J : ℝ := min 1 (((η_cell / 32) ^ 7) / (A_max + 1)) / 2
  let δ_box : ℝ := min δ₀ (min (T / ((J_t : ℝ) * ((J_t : ℝ) + 1))) (α * δ₀ / (lNat : ℝ)))
  let δ_mesh : ℝ := min δ_box (min δ_G δ_J)
  have hδm_pos : 0 < δ_mesh := by
    dsimp only [δ_mesh, δ_box, δ_G, δ_J]
    refine lt_min (lt_min hδ₀_pos (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) (by positivity))
  obtain ⟨K, hK, hK_dt⟩ := exists_nat_ge_div (a := T - δ₀) hδm_pos
  obtain ⟨mX, hMx, hMx_dx⟩ := exists_nat_ge_div (a := 1) hδm_pos
  let g : ClampGrid :=
    { α := α, lam := lam, T := T, a₀ := δ₀, K := K, lNat := lNat, mX := mX, R := R,
      r := r, tq := fun q ↦ (tq q).val, xq := xq,
      hα := hα, ha₀ := hδ₀_pos.le, ha₀T := hδ₀_lt_T, hK := hK, hL := hL,
      hMx := hMx, hR := hR, htq := fun q ↦ ⟨(tq q).property.1.le, (tq q).property.2⟩ }
  have hg_dt_le : g.dt ≤ δ_mesh := hK_dt
  have hg_dx_le : g.dx ≤ δ_mesh := hMx_dx
  have hgdt_a₀ : g.dt ≤ g.a₀ := hg_dt_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hgdt_harm : g.dt ≤ T / ((J_t : ℝ) * ((J_t : ℝ) + 1)) :=
    hg_dt_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hgLdx : (g.lNat : ℝ) * g.dx ≤ α * g.a₀ := by
    have hdx1 : g.dx ≤ α * δ₀ / (lNat : ℝ) :=
      hg_dx_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hLpos : (0 : ℝ) < (lNat : ℝ) := by exact_mod_cast hL
    calc (lNat : ℝ) * g.dx ≤ (lNat : ℝ) * (α * δ₀ / (lNat : ℝ)) :=
          mul_le_mul_of_nonneg_left hdx1 hLpos.le
      _ = α * δ₀ := mul_div_cancel₀ _ hLpos.ne'
  have hinc_total : 2 * (L_ker * (g.dt + g.dx)) ^ 2 +
      16 * (A_max * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7) ≤ η_cell := by
    have hdt_G : g.dt ≤ δ_G := hg_dt_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdx_G : g.dx ≤ δ_G := hg_dx_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : 2 * (L_ker * (g.dt + g.dx)) ^ 2 ≤ η_cell / 2 := by
      have hsum : g.dt + g.dx ≤ √(η_cell / 4) / (L_ker + 1) := by
        dsimp only [δ_G] at hdt_G hdx_G; linarith
      have hmul : L_ker * (g.dt + g.dx) ≤ √(η_cell / 4) := by
        calc L_ker * (g.dt + g.dx)
            ≤ (L_ker + 1) * (√(η_cell / 4) / (L_ker + 1)) :=
              mul_le_mul (by linarith) hsum (add_nonneg g.dt_pos.le g.dx_pos.le) (by positivity)
          _ = √(η_cell / 4) := mul_div_cancel₀ _ (by positivity)
      have hsq : (L_ker * (g.dt + g.dx)) ^ 2 ≤ η_cell / 4 := by
        calc (L_ker * (g.dt + g.dx)) ^ 2
            ≤ (√(η_cell / 4)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hLker (add_nonneg g.dt_pos.le g.dx_pos.le)) hmul 2
          _ = η_cell / 4 := Real.sq_sqrt (by positivity)
      linarith
    have hdt_J : g.dt ≤ δ_J := hg_dt_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hdx_J : g.dx ≤ δ_J := hg_dx_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsum_le1 : g.dt + g.dx ≤ 1 := by
      have : δ_J ≤ 1 / 2 := by
        dsimp only [δ_J]; linarith [min_le_left (1 : ℝ) (((η_cell / 32) ^ 7) / (A_max + 1))]
      linarith
    have hsum_le : g.dt + g.dx ≤ ((η_cell / 32) ^ 7) / (A_max + 1) := by
      have : δ_J ≤ (((η_cell / 32) ^ 7) / (A_max + 1)) / 2 := by
        dsimp only [δ_J]; exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      linarith
    have hpow3 : (g.dt + g.dx) ^ (3 : ℝ) ≤ g.dt + g.dx := by
      have hnn : 0 ≤ g.dt + g.dx := add_nonneg g.dt_pos.le g.dx_pos.le
      calc (g.dt + g.dx) ^ (3 : ℝ) = (g.dt + g.dx) ^ (3 : ℕ) := by norm_cast
        _ = (g.dt + g.dx) * (g.dt + g.dx) ^ 2 := by ring
        _ ≤ (g.dt + g.dx) * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hnn
        _ = g.dt + g.dx := mul_one _
    have hAmul : A_max * (g.dt + g.dx) ^ (3 : ℝ) ≤ (η_cell / 32) ^ 7 := by
      calc A_max * (g.dt + g.dx) ^ (3 : ℝ)
          ≤ A_max * (g.dt + g.dx) := mul_le_mul_of_nonneg_left hpow3 hAmax_nn
        _ ≤ (A_max + 1) * (((η_cell / 32) ^ 7) / (A_max + 1)) :=
            mul_le_mul (by linarith) hsum_le (add_nonneg g.dt_pos.le g.dx_pos.le) (by positivity)
        _ = (η_cell / 32) ^ 7 := mul_div_cancel₀ _ (by positivity)
    have h2 : 16 * (A_max * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7) ≤ η_cell / 2 := by
      have hroot : (A_max * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7) ≤ η_cell / 32 := by
        calc (A_max * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7)
            ≤ ((η_cell / 32) ^ 7) ^ ((1 : ℝ) / 7) :=
              Real.rpow_le_rpow (mul_nonneg hAmax_nn (Real.rpow_nonneg
                (add_nonneg g.dt_pos.le g.dx_pos.le) _)) hAmul (by norm_num)
          _ = η_cell / 32 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    linarith
  obtain ⟨V₁_g, V₁_q, V₂_g, V₂_q, hR₁, hR₂, hV_cf⟩ :=
    ClampGrid.exists_clampGrid_pair g hJ₁ hJ₂ (fun t x ↦ lineHeatKernel α t x)
  have hE_le : C_pre * (2 * B₂ * Real.exp (-((g.lNat : ℝ) ^ 2) / (2 * α * T)) +
      12 * Real.exp 1 * B * (2 * Real.pi * α * g.a₀)⁻¹ ^ 6 / g.R ^ 12 +
      3 * η_cell / c_G) + C_st * √g.a₀ ≤ η := by
    have h2 : C_pre * (12 * Real.exp 1 * B * (2 * Real.pi * α * δ₀)⁻¹ ^ 6 / R ^ 12) ≤ η / 4 := by
      rw [← mul_div_assoc]; exact hR_bd
    have h3 : C_pre * (3 * η_cell / c_G) ≤ η / 4 := by
      have heq : C_pre * (3 * η_cell / c_G) = C_disc * η_cell := by dsimp only [C_disc]; ring
      rw [heq]; dsimp only [η_cell]
      calc C_disc * ((η / 4) / (C_disc + 1))
          ≤ (C_disc + 1) * ((η / 4) / (C_disc + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 4 := mul_div_cancel₀ _ (by positivity)
    linarith
  have hW_eta : (2 * η) * W_q ≤ (ε / 2) ^ 2 := by
    calc (2 * η) * W_q ≤ (2 * η) * (W_q + 1) := by gcongr; linarith
      _ = (ε / 2) ^ 2 := by dsimp only [η]; field_simp [show (W_q + 1) ≠ 0 by positivity]
  have hJ1_inc : ∀ (j : ℕ), j < J_t → ∀ (k : ℤ) (t₁ t₂ : Ioc (0 : ℝ) T) (x₁ x₂ : ℝ),
      t₁.val ∈ Icc (T / ((j : ℝ) + 2)) (T / ((j : ℝ) + 1)) →
      t₂.val ∈ Icc (T / ((j : ℝ) + 2)) (T / ((j : ℝ) + 1)) →
      x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      ∫ om, (J₁ (lineNarrowWedgeMildIntegrand α lam Z₁ t₁ x₁) om -
          J₁ (lineNarrowWedgeMildIntegrand α lam Z₁ t₂ x₂) om) ^ (2 * 7) ∂μ₁ ≤
        A_max * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ (3 : ℝ) := by
    intro j hj k t₁ t₂ x₁ x₂ ht₁ ht₂ hx₁ hx₂
    have h1 := hA₁ hZ₁.measurable hZ₁.adapted hZ14_1 j k t₁ t₂ x₁ x₂ ht₁ ht₂ hx₁ hx₂
    have hA : A₁ j ≤ A_max :=
      (le_max_left (A₁ j) (A₂ j)).trans (Finset.le_sup' A_inc (Finset.mem_range.mpr hj))
    exact h1.trans (mul_le_mul_of_nonneg_right hA
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _))
  have hJ2_inc : ∀ (j : ℕ), j < J_t → ∀ (k : ℤ) (t₁ t₂ : Ioc (0 : ℝ) T) (x₁ x₂ : ℝ),
      t₁.val ∈ Icc (T / ((j : ℝ) + 2)) (T / ((j : ℝ) + 1)) →
      t₂.val ∈ Icc (T / ((j : ℝ) + 2)) (T / ((j : ℝ) + 1)) →
      x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      ∫ om, (J₂ (lineNarrowWedgeMildIntegrand α lam Z₂ t₁ x₁) om -
          J₂ (lineNarrowWedgeMildIntegrand α lam Z₂ t₂ x₂) om) ^ (2 * 7) ∂μ₂ ≤
        A_max * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ (3 : ℝ) := by
    intro j hj k t₁ t₂ x₁ x₂ ht₁ ht₂ hx₁ hx₂
    have h2 := hA₂ hZ₂.measurable hZ₂.adapted hZ14_2 j k t₁ t₂ x₁ x₂ ht₁ ht₂ hx₁ hx₂
    have hA : A₂ j ≤ A_max :=
      (le_max_right (A₁ j) (A₂ j)).trans (Finset.le_sup' A_inc (Finset.mem_range.mpr hj))
    exact h2.trans (mul_le_mul_of_nonneg_right hA
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _))
  have hq₁ := narrowWedge_clampGrid_query_error hα hT hJ₁ hZ₁ hB hγ hZ14_1 hγ_contr
    g rfl rfl rfl hδ₀_pos hgdt_a₀ hgLdx htq_ge hR₁ hη_cell_pos.le (fun m l s y hs htm hzc ↦
      (narrowWedge_cell_inc_le hα hT hJ₁ hZ₁ hB hZ14_1 hJt hAmax_nn hLker hJ1_inc hG_lip
        g rfl hgdt_harm m l hzc hs htm).trans hinc_total)
  have hq₂ := narrowWedge_clampGrid_query_error hα hT hJ₂ hZ₂ hB hγ hZ14_2 hγ_contr
    g rfl rfl rfl hδ₀_pos hgdt_a₀ hgLdx htq_ge hR₂ hη_cell_pos.le (fun m l s y hs htm hzc ↦
      (narrowWedge_cell_inc_le hα hT hJ₂ hZ₂ hB hZ14_2 hJt hAmax_nn hLker hJ2_inc hG_lip
        g rfl hgdt_harm m l hzc hs htm).trans hinc_total)
  have hEq_le : ∀ q : Fin r,
      2 * (C_pre * (2 * B₂ * Real.exp (-((g.lNat : ℝ) ^ 2) / (2 * α * T)) +
          12 * Real.exp 1 * B * (2 * Real.pi * α * g.a₀)⁻¹ ^ 6 / g.R ^ 12 +
          3 * η_cell / c_G) + C_st * √g.a₀) *
          Real.exp (γ * (tq q).val) * lineHeatKernel (2 * α) (tq q).val (xq q) ^ 2 ≤
        (2 * η) * (Real.exp (γ * (tq q).val) * lineHeatKernel (2 * α) (tq q).val (xq q) ^ 2) :=
    fun q ↦ by rw [← mul_assoc (2 * η)]; gcongr
  have hbound₁ : ‖∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₁ om (tq q) (xq q)) * Complex.I) ∂μ₁ -
      ∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * V₁_q q om) * Complex.I) ∂μ₁‖ ≤ ε / 2 :=
    norm_integral_cexp_lincomb_sub_le
      (fun q ↦ memLp_two_of_memLp_even (by norm_num) (hZ14_1 (tq q) (xq q)).1)
      hR₁.query_memLp ξ
      (fun q ↦ Real.exp (γ * (tq q).val) * lineHeatKernel (2 * α) (tq q).val (xq q) ^ 2)
      (by positivity) (fun q ↦ (hq₁ q).trans (hEq_le q)) hW_eta
  have hbound₂ : ‖∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₂ om (tq q) (xq q)) * Complex.I) ∂μ₂ -
      ∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * V₂_q q om) * Complex.I) ∂μ₂‖ ≤ ε / 2 :=
    norm_integral_cexp_lincomb_sub_le
      (fun q ↦ memLp_two_of_memLp_even (by norm_num) (hZ14_2 (tq q) (xq q)).1)
      hR₂.query_memLp ξ
      (fun q ↦ Real.exp (γ * (tq q).val) * lineHeatKernel (2 * α) (tq q).val (xq q) ^ 2)
      (by positivity) (fun q ↦ (hq₂ q).trans (hEq_le q)) hW_eta
  have htri : ‖(∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₁ om (tq q) (xq q)) * Complex.I) ∂μ₁) -
        (∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₂ om (tq q) (xq q)) * Complex.I) ∂μ₂)‖ ≤
      ‖(∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₁ om (tq q) (xq q)) * Complex.I) ∂μ₁) -
        (∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * V₁_q q om) * Complex.I) ∂μ₁)‖ +
      ‖(∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₂ om (tq q) (xq q)) * Complex.I) ∂μ₂) -
        (∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * V₂_q q om) * Complex.I) ∂μ₂)‖ := by
    calc ‖_ - _‖ = ‖(_ - _) - (_ - _)‖ := by rw [hV_cf ξ]; congr 1; ring
      _ ≤ _ + _ := norm_sub_le _ _
  linarith

end NarrowWedgeMildLaw

end ProbabilityTheory
