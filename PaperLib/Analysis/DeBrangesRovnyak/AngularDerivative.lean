/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DeBrangesRovnyak.ExtremeSymbol

import PaperLib.Analysis.Complex.AngularDerivative
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Angular Derivatives of Schur Functions and Rational Boundary Points

Nontangential Stolz angles on `Circle` (reusing `PaperLib.Complex.stolzAngle` from
`PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Frostman`), angular differentiability
for bounded holomorphic functions in `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`, radial
Carathéodory difference-quotient asymptotics with Julia–Carathéodory strict positivity in the
non-extreme regime, boundary-value characterization for rational Schur functions, and invariance of
angular derivative sets under equality of the Poincaré (hyperbolic) derivative.

## Main declarations

- Stolz angles & angular derivative: `Complex.stolzAngle_subset_ball`, `Complex.mul_mem_stolzAngle`,
  `Complex.stolzAngle_nhdsWithin_neBot`, `Complex.HasAngularDerivativeAt`,
  `Complex.hasAngularDerivativeAt_def`, `Complex.hasAngularDerivativeAt_iff`.
- Radial asymptotics & Julia–Carathéodory positivity:
  `Complex.HasAngularDerivativeAt.tendsto_radial`,
  `Complex.HasAngularDerivativeAt.tendsto_caratheodoryQuotient`,
  `Complex.HasAngularDerivativeAt.pos_re_of_not_mem_extremePoints`.
- Rational Schur functions: `Complex.IsRationalHInfty.hasAngularDerivativeAt_iff`,
  `Complex.IsRationalHInfty.exists_coprime_hasAngularDerivativeAt_iff`,
  `Complex.IsRationalHInfty.angularDerivativePoints_eq_of_hyperbolicDeriv_eq`.

## References

* Emmanuel Fricain, Jaydeb Sarkar, *The Cowen-Douglas class and de Branges-Rovnyak spaces*,
  arXiv:2504.04068 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate Polynomial

namespace Complex

open PaperLib.Complex

/-! ### Stolz angles and angular differentiability -/

/-- Every Stolz angle `stolzAngle (ζ : ℂ) α` is contained in `Metric.ball (0 : ℂ) 1`. -/
theorem stolzAngle_subset_ball (ζ : Circle) (α : ℝ) :
    stolzAngle (ζ : ℂ) α ⊆ Metric.ball (0 : ℂ) 1 := fun _ hz ↦ hz.1

private theorem stolzAngle_eq_stolzRegion (ζ : Circle) (α : ℝ) :
    stolzAngle (ζ : ℂ) α = stolzRegion (ζ : ℂ) α := by
  ext z; rw [mem_stolzAngle_iff, mem_stolzRegion_iff, norm_sub_rev]

/-- For `1 < α` and `0 ≤ r < 1`, the radial point `(r : ℂ) * (ζ : ℂ)` lies in
`stolzAngle (ζ : ℂ) α`. -/
theorem mul_mem_stolzAngle (ζ : Circle) {α : ℝ} (hα : 1 < α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (r : ℂ) * (ζ : ℂ) ∈ stolzAngle (ζ : ℂ) α := by
  rw [stolzAngle_eq_stolzRegion]
  exact mul_mem_stolzRegion (Circle.norm_coe ζ) hα hr0 hr1

/-- For `1 < α`, the within-Stolz-angle neighborhood filter at `(ζ : ℂ)` is nontrivial. -/
theorem stolzAngle_nhdsWithin_neBot (ζ : Circle) {α : ℝ} (hα : 1 < α) :
    (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)).NeBot := by
  rw [stolzAngle_eq_stolzRegion]
  exact stolzRegion_nhdsWithin_neBot (Circle.norm_coe ζ) hα

/-- A bounded holomorphic function `b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` has an **angular
derivative** at `ζ : Circle` if there exist `w, L : ℂ` with `‖w‖ = 1` such that `evalHInftyDisc b`
tends to `w` and `deriv (evalHInftyDisc b)` tends to `L` along every Stolz angle
`stolzAngle (ζ : ℂ) α` (`1 < α`). -/
def HasAngularDerivativeAt (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (ζ : Circle) : Prop :=
  ∃ w L : ℂ, ‖w‖ = 1 ∧
    (∀ α : ℝ, 1 < α →
      Filter.Tendsto (evalHInftyDisc b) (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)) (nhds w)) ∧
    (∀ α : ℝ, 1 < α →
      Filter.Tendsto (deriv (evalHInftyDisc b))
        (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)) (nhds L))

/-- Defining formula for `Complex.HasAngularDerivativeAt`. -/
theorem hasAngularDerivativeAt_def (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (ζ : Circle) :
    HasAngularDerivativeAt b ζ =
      (∃ w L : ℂ, ‖w‖ = 1 ∧
        (∀ α : ℝ, 1 < α →
          Filter.Tendsto (evalHInftyDisc b) (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)) (nhds w)) ∧
        (∀ α : ℝ, 1 < α →
          Filter.Tendsto (deriv (evalHInftyDisc b))
            (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)) (nhds L))) := by rfl

/-- Characterization of `Complex.HasAngularDerivativeAt`. -/
@[simp, grind =]
theorem hasAngularDerivativeAt_iff {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {ζ : Circle} :
    HasAngularDerivativeAt b ζ ↔
      ∃ w L : ℂ, ‖w‖ = 1 ∧
        (∀ α : ℝ, 1 < α →
          Filter.Tendsto (evalHInftyDisc b) (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)) (nhds w)) ∧
        (∀ α : ℝ, 1 < α →
          Filter.Tendsto (deriv (evalHInftyDisc b))
            (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)) (nhds L)) := Iff.rfl

/-- Positive witness for `Complex.HasAngularDerivativeAt`: the coordinate function `z` has an
angular derivative at every point of `Circle` (with boundary value `ζ` and derivative `1`). -/
theorem hasAngularDerivativeAt_hInftyCoord (ζ : Circle) :
    HasAngularDerivativeAt hInftyCoord ζ := by
  refine ⟨(ζ : ℂ), 1, Circle.norm_coe ζ, fun α _ ↦ ?_, fun α _ ↦ ?_⟩
  · exact ((continuous_id.tendsto (ζ : ℂ)).mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin] with z hz
          exact (evalHInftyDisc_hInftyCoord_of_mem hz.1).symm)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have heq : evalHInftyDisc hInftyCoord =ᶠ[nhds z] id :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz.1)
        fun w hw ↦ evalHInftyDisc_hInftyCoord_of_mem hw
    rw [heq.deriv_eq, deriv_id]

/-- Negative witness for `Complex.HasAngularDerivativeAt`: the zero function has no angular
derivative at any point of `Circle`. -/
theorem not_hasAngularDerivativeAt_zero (ζ : Circle) :
    ¬ HasAngularDerivativeAt (0 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) ζ := by
  rintro ⟨w, _, hw, hlim, _⟩
  have := stolzAngle_nhdsWithin_neBot ζ one_lt_two
  have h0 : w = 0 := tendsto_nhds_unique (hlim 2 one_lt_two)
    (tendsto_const_nhds.congr fun z ↦ (evalHInftyDisc_zero z).symm)
  rw [h0, norm_zero] at hw
  exact zero_ne_one hw

/-! ### Radial asymptotics and Julia–Carathéodory positivity -/

private lemma hasNontangentialLimit_of_stolzAngle {f : ℂ → ℂ} {ζ : Circle} {L : ℂ}
    (h : ∀ α : ℝ, 1 < α → Tendsto f (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)) (nhds L)) :
    HasNontangentialLimit f (ζ : ℂ) L := by
  rw [hasNontangentialLimit_iff]
  intro α hα
  rw [← stolzAngle_eq_stolzRegion]
  exact h α hα

private lemma tendsto_radial_of_stolzAngle {f : ℂ → ℂ} {ζ : Circle} {L : ℂ}
    (h : ∀ α : ℝ, 1 < α → Tendsto f (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)) (nhds L)) :
    Tendsto (fun r : ℝ ↦ f ((r : ℂ) * (ζ : ℂ))) (nhdsWithin 1 (Set.Iio 1)) (nhds L) :=
  (hasNontangentialLimit_of_stolzAngle h).tendsto_radial (Circle.norm_coe ζ)

private lemma exists_hasAngularDerivAt_of_mapsTo
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {ζ : Circle}
    (hmaps : MapsTo (evalHInftyDisc b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {w L : ℂ} (hw : ‖w‖ = 1)
    (hw_nt : HasNontangentialLimit (evalHInftyDisc b) (ζ : ℂ) w)
    (hL_nt : HasNontangentialLimit (deriv (evalHInftyDisc b)) (ζ : ℂ) L) :
    HasAngularDerivAt (evalHInftyDisc b) (ζ : ℂ) w L := by
  have hζ : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have h43 := (julia_caratheodory_tfae (differentiableOn_evalHInftyDisc b) hmaps hζ).out 4 3
  obtain ⟨η, c, hang⟩ := h43.mp ⟨⟨L, hL_nt⟩, ⟨w, hw, hw_nt⟩⟩
  obtain rfl : η = w := hang.hasNontangentialLimit.unique hζ hw_nt
  obtain ⟨_, _, _, hc_nt⟩ := hang.eq_mul_lowerDilationLim (differentiableOn_evalHInftyDisc b) hmaps
  obtain rfl : c = L := hc_nt.unique hζ hL_nt
  exact hang

private lemma radial_diffQuot_tendsto
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {ζ : Circle}
    (hb : b ∈ Metric.closedBall 0 1) {w L : ℂ} (hw : ‖w‖ = 1)
    (hw_nt : HasNontangentialLimit (evalHInftyDisc b) (ζ : ℂ) w)
    (hL_nt : HasNontangentialLimit (deriv (evalHInftyDisc b)) (ζ : ℂ) L) :
    Tendsto (fun r : ℝ ↦ (w - evalHInftyDisc b ((r : ℂ) * (ζ : ℂ))) / ((1 - r : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((ζ : ℂ) * L)) := by
  have hζ : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have hb_norm : ‖b‖ ≤ 1 := mem_closedBall_zero_iff.mp hb
  by_cases hstrict : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖evalHInftyDisc b z‖ < 1
  · have hmaps : MapsTo (evalHInftyDisc b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
      fun z hz ↦ mem_ball_zero_iff.mpr (hstrict z hz)
    have hang := exists_hasAngularDerivAt_of_mapsTo hmaps hw hw_nt hL_nt
    refine (hang.tendsto_radial_div.const_mul (ζ : ℂ)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
    have h1r : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hr1).ne'
    have hsub : (ζ : ℂ) - (r : ℂ) * (ζ : ℂ) = ((1 - r : ℝ) : ℂ) * (ζ : ℂ) := by push_cast; ring
    rw [hsub, div_mul_eq_div_div_swap]
    field_simp [Circle.coe_ne_zero ζ, h1r]
  · push Not at hstrict
    obtain ⟨z₀, hz₀, hge1⟩ := hstrict
    have heq1 : ‖evalHInftyDisc b z₀‖ = 1 :=
      le_antisymm ((norm_evalHInftyDisc_le b z₀).trans hb_norm) hge1
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (differentiableOn_evalHInftyDisc b) hz₀
      fun z _ ↦ (norm_evalHInftyDisc_le b z).trans (hb_norm.trans_eq heq1.symm)
    have hw_eq : w = evalHInftyDisc b z₀ := by
      refine hw_nt.unique hζ ?_
      rw [hasNontangentialLimit_iff]
      intro α _
      rw [← stolzAngle_eq_stolzRegion]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hconst (stolzAngle_subset_ball ζ α hz)).symm
    have hL_eq : L = 0 := by
      refine hL_nt.unique hζ ?_
      rw [hasNontangentialLimit_iff]
      intro α _
      rw [← stolzAngle_eq_stolzRegion]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hev : evalHInftyDisc b =ᶠ[nhds z] fun _ ↦ evalHInftyDisc b z₀ :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (stolzAngle_subset_ball ζ α hz)) hconst
      rw [hev.deriv_eq, deriv_const']
    rw [hL_eq, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hr_ball : (r : ℂ) * (ζ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg hr0.le]
      exact hr1
    have hval_r : evalHInftyDisc b ((r : ℂ) * (ζ : ℂ)) = evalHInftyDisc b z₀ := hconst hr_ball
    rw [hval_r, ← hw_eq, sub_self, zero_div]

private lemma caratheodoryQuotient_eq_of_diffQuot {w e : ℂ} {r : ℝ} (hw : ‖w‖ = 1) (hr1 : r < 1) :
    (1 - ‖w - ((1 - r : ℝ) : ℂ) * e‖ ^ 2) / (1 - r ^ 2) =
      (2 * (e * starRingEnd ℂ w).re - (1 - r) * ‖e‖ ^ 2) / (1 + r) := by
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have h1r2 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  have hw2 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have he2 : Complex.normSq e = ‖e‖ ^ 2 := Complex.normSq_eq_norm_sq e
  have hconj : (w * starRingEnd ℂ (((1 - r : ℝ) : ℂ) * e)).re =
      (1 - r) * (e * starRingEnd ℂ w).re := by
    have hre : (w * starRingEnd ℂ e).re = (e * starRingEnd ℂ w).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm w, mul_assoc,
      Complex.re_ofReal_mul, hre]
  have hnorm_sq : ‖w - ((1 - r : ℝ) : ℂ) * e‖ ^ 2 =
      1 - 2 * (1 - r) * (e * starRingEnd ℂ w).re + (1 - r) ^ 2 * ‖e‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, hw2, Complex.normSq_mul,
      Complex.normSq_ofReal, he2, hconj]
    ring
  rw [hnorm_sq, h1r2]
  have hnum : 1 - (1 - 2 * (1 - r) * (e * starRingEnd ℂ w).re + (1 - r) ^ 2 * ‖e‖ ^ 2) =
      (1 - r) * (2 * (e * starRingEnd ℂ w).re - (1 - r) * ‖e‖ ^ 2) := by ring
  rw [hnum, mul_div_mul_left _ _ h1r]

/-- Radial limits along `r ↦ (r : ℂ) * (ζ : ℂ)` as `r → 1⁻` for a function possessing an angular
derivative at `ζ : Circle`. -/
theorem HasAngularDerivativeAt.tendsto_radial
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {ζ : Circle}
    (h : HasAngularDerivativeAt b ζ) :
    ∃ w L : ℂ, ‖w‖ = 1 ∧
      Filter.Tendsto (fun r : ℝ ↦ evalHInftyDisc b ((r : ℂ) * (ζ : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds w) ∧
      Filter.Tendsto (fun r : ℝ ↦ deriv (evalHInftyDisc b) ((r : ℂ) * (ζ : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
  obtain ⟨w, L, hw, hw_lim, hL_lim⟩ := h
  exact ⟨w, L, hw, tendsto_radial_of_stolzAngle hw_lim, tendsto_radial_of_stolzAngle hL_lim⟩

/-- **Radial Carathéodory Quotient Asymptotic and Julia–Carathéodory Positivity.**
If `b ∈ Metric.closedBall 0 1` has an angular derivative at `ζ : Circle` with nontangential limits
`w` and `L`, then the radial Carathéodory difference quotient
`(1 - ‖evalHInftyDisc b ((r : ℂ) * (ζ : ℂ))‖ ^ 2) / (1 - r ^ 2)` converges as `r → 1⁻` to
`((ζ : ℂ) * L * starRingEnd ℂ w).re ≥ 0`, and whenever `‖evalHInftyDisc b z‖ < 1` on
`Metric.ball 0 1` (in particular for non-extreme `b`), Schwarz–Pick yields
`0 < ((ζ : ℂ) * L * starRingEnd ℂ w).re` and `L ≠ 0`. -/
theorem HasAngularDerivativeAt.tendsto_caratheodoryQuotient
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {ζ : Circle}
    (hb : b ∈ Metric.closedBall 0 1) (h : HasAngularDerivativeAt b ζ) :
    ∃ w L : ℂ, ‖w‖ = 1 ∧
      Filter.Tendsto (fun r : ℝ ↦ evalHInftyDisc b ((r : ℂ) * (ζ : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds w) ∧
      Filter.Tendsto (fun r : ℝ ↦ deriv (evalHInftyDisc b) ((r : ℂ) * (ζ : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds L) ∧
      Filter.Tendsto
        (fun r : ℝ ↦ (1 - ‖evalHInftyDisc b ((r : ℂ) * (ζ : ℂ))‖ ^ 2) / (1 - r ^ 2))
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((ζ : ℂ) * L * starRingEnd ℂ w).re) ∧
      0 ≤ ((ζ : ℂ) * L * starRingEnd ℂ w).re ∧
      ((∀ z ∈ Metric.ball (0 : ℂ) 1, ‖evalHInftyDisc b z‖ < 1) →
        0 < ((ζ : ℂ) * L * starRingEnd ℂ w).re ∧ L ≠ 0) := by
  obtain ⟨w, L, hw, hw_lim, hL_lim⟩ := h
  have hw_nt := hasNontangentialLimit_of_stolzAngle hw_lim
  have hL_nt := hasNontangentialLimit_of_stolzAngle hL_lim
  have he_lim := radial_diffQuot_tendsto hb hw hw_nt hL_nt
  let E : ℝ → ℂ := fun r ↦ (w - evalHInftyDisc b ((r : ℂ) * (ζ : ℂ))) / ((1 - r : ℝ) : ℂ)
  have hquot_lim : Tendsto
      (fun r : ℝ ↦ (1 - ‖evalHInftyDisc b ((r : ℂ) * (ζ : ℂ))‖ ^ 2) / (1 - r ^ 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((ζ : ℂ) * L * starRingEnd ℂ w).re) := by
    have h1 : Tendsto (fun r : ℝ ↦ (2 * (E r * starRingEnd ℂ w).re - (1 - r) * ‖E r‖ ^ 2) / (1 + r))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds ((2 * (((ζ : ℂ) * L) * starRingEnd ℂ w).re - (1 - 1) * ‖(ζ : ℂ) * L‖ ^ 2) /
          (1 + 1))) := by
      have hid : Tendsto (fun r : ℝ ↦ r) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      exact (((tendsto_const_nhds.mul
        ((Complex.continuous_re.tendsto _).comp (he_lim.mul_const (starRingEnd ℂ w)))).sub
        (((tendsto_const_nhds.sub hid).mul (he_lim.norm.pow 2)))).div
        (tendsto_const_nhds.add hid) (by norm_num))
    have hval : (2 * (((ζ : ℂ) * L) * starRingEnd ℂ w).re - (1 - 1) * ‖(ζ : ℂ) * L‖ ^ 2) /
        (1 + 1) = ((ζ : ℂ) * L * starRingEnd ℂ w).re := by ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
    have h1r : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hr1).ne'
    have hf_eq : evalHInftyDisc b ((r : ℂ) * (ζ : ℂ)) = w - ((1 - r : ℝ) : ℂ) * E r := by
      dsimp only [E]
      rw [mul_div_cancel₀ _ h1r, sub_sub_cancel]
    rw [hf_eq, caratheodoryQuotient_eq_of_diffQuot hw hr1]
  have hb_norm : ‖b‖ ≤ 1 := mem_closedBall_zero_iff.mp hb
  have hnonneg : 0 ≤ ((ζ : ℂ) * L * starRingEnd ℂ w).re := by
    refine ge_of_tendsto hquot_lim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
    have h1 : ‖evalHInftyDisc b ((r : ℂ) * (ζ : ℂ))‖ ≤ 1 :=
      (norm_evalHInftyDisc_le b _).trans hb_norm
    exact div_nonneg (by nlinarith [norm_nonneg (evalHInftyDisc b ((r : ℂ) * (ζ : ℂ)))])
      (by nlinarith [sq_nonneg r])
  refine ⟨w, L, hw, tendsto_radial_of_stolzAngle hw_lim, tendsto_radial_of_stolzAngle hL_lim,
    hquot_lim, hnonneg, fun hstrict ↦ ?_⟩
  have hmaps : MapsTo (evalHInftyDisc b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ mem_ball_zero_iff.mpr (hstrict z hz)
  have hang := exists_hasAngularDerivAt_of_mapsTo hmaps hw hw_nt hL_nt
  obtain ⟨hL_pos, _, hL_eq, _⟩ :=
    hang.eq_mul_lowerDilationLim (differentiableOn_evalHInftyDisc b) hmaps
  have hζ_conj : (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe]; norm_num
  have hw_conj : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj', hw]; norm_num
  have hprod : (ζ : ℂ) * L * starRingEnd ℂ w = (‖L‖ : ℂ) := by
    calc (ζ : ℂ) * L * starRingEnd ℂ w
        = ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * (w * starRingEnd ℂ w) * (‖L‖ : ℂ) := by
            conv_lhs => rw [hL_eq]
            ring
      _ = (‖L‖ : ℂ) := by rw [hζ_conj, hw_conj, one_mul, one_mul]
  rw [hprod, Complex.ofReal_re]
  exact ⟨hL_pos, norm_pos_iff.mp hL_pos⟩

/-- For a non-extreme Schur function `b ∈ Metric.closedBall 0 1`, any angular derivative point
`ζ : Circle` has strictly positive Carathéodory quotient limit
`0 < ((ζ : ℂ) * L * starRingEnd ℂ w).re` and nonzero angular derivative `L ≠ 0`. -/
theorem HasAngularDerivativeAt.pos_re_of_not_mem_extremePoints
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {ζ : Circle}
    (hb : b ∈ Metric.closedBall 0 1) (hnon : b ∉ extremePoints ℝ (Metric.closedBall 0 1))
    (h : HasAngularDerivativeAt b ζ) :
    ∃ w L : ℂ, ‖w‖ = 1 ∧
      Filter.Tendsto
        (fun r : ℝ ↦ (1 - ‖evalHInftyDisc b ((r : ℂ) * (ζ : ℂ))‖ ^ 2) / (1 - r ^ 2))
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((ζ : ℂ) * L * starRingEnd ℂ w).re) ∧
      0 < ((ζ : ℂ) * L * starRingEnd ℂ w).re ∧ L ≠ 0 := by
  obtain ⟨w, L, hw, _, _, hquot, _, hpos⟩ := h.tendsto_caratheodoryQuotient hb
  obtain ⟨hre, hL⟩ := hpos fun z hz ↦ norm_evalHInftyDisc_lt_one_of_not_mem_extremePoints hb hnon hz
  exact ⟨w, L, hw, hquot, hre, hL⟩

/-! ### Rational Schur functions and hyperbolic derivative invariance -/

private lemma rational_tendsto_stolzAngle (p₀ q₀ : ℂ[X])
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hq₀ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, q₀.eval z ≠ 0)
    (hb_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, evalHInftyDisc b z = p₀.eval z / q₀.eval z)
    (ζ : Circle) :
    let R : ℂ → ℂ := fun z ↦ p₀.eval z / q₀.eval z
    (∀ α : ℝ, 1 < α →
      Tendsto (evalHInftyDisc b) (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)) (nhds (R (ζ : ℂ)))) ∧
    (∀ α : ℝ, 1 < α →
      Tendsto (deriv (evalHInftyDisc b))
        (nhdsWithin (ζ : ℂ) (stolzAngle (ζ : ℂ) α)) (nhds (deriv R (ζ : ℂ)))) := by
  intro R
  have hζ_cl : (ζ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have hqζ : q₀.eval (ζ : ℂ) ≠ 0 := hq₀ (ζ : ℂ) hζ_cl
  let U : Set ℂ := {z : ℂ | q₀.eval z ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage q₀.continuous
  have hζ_U : (ζ : ℂ) ∈ U := hqζ
  let R' : ℂ → ℂ := fun z ↦
    (p₀.derivative.eval z * q₀.eval z - p₀.eval z * q₀.derivative.eval z) / q₀.eval z ^ 2
  have hderiv_U : ∀ z ∈ U, deriv R z = R' z := fun z hz ↦ by
    have hp := p₀.hasDerivAt z
    have hq := q₀.hasDerivAt z
    exact (hp.div hq hz).deriv
  have hR_cont : ContinuousAt R (ζ : ℂ) :=
    p₀.continuous.continuousAt.div q₀.continuous.continuousAt hqζ
  have hR'_cont : ContinuousAt R' (ζ : ℂ) :=
    ((p₀.derivative.continuous.continuousAt.mul q₀.continuous.continuousAt).sub
      (p₀.continuous.continuousAt.mul q₀.derivative.continuous.continuousAt)).div
      (q₀.continuous.continuousAt.pow 2) (pow_ne_zero 2 hqζ)
  have hdR_cont : ContinuousAt (deriv R) (ζ : ℂ) := by
    rw [ContinuousAt, hderiv_U (ζ : ℂ) hζ_U]
    exact hR'_cont.tendsto.congr'
      (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hζ_U) fun z hz ↦ (hderiv_U z hz).symm)
  refine ⟨fun α _ ↦ (hR_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_,
    fun α _ ↦ (hdR_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hb_eq z hz.1).symm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hev : evalHInftyDisc b =ᶠ[nhds z] R :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz.1) hb_eq
    exact hev.deriv_eq.symm

/-- **Boundary Characterization for Rational Schur Functions.** If `b = p₀ / q₀` on
`Metric.ball 0 1` with `q₀` nonvanishing on `Metric.closedBall 0 1`, then `b` has an angular
derivative at `ζ : Circle` if and only if `‖p₀.eval (ζ : ℂ) / q₀.eval (ζ : ℂ)‖ = 1`. -/
theorem IsRationalHInfty.hasAngularDerivativeAt_iff
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    {p₀ q₀ : ℂ[X]} (hq₀ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, q₀.eval z ≠ 0)
    (hb_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, evalHInftyDisc b z = p₀.eval z / q₀.eval z)
    (ζ : Circle) :
    HasAngularDerivativeAt b ζ ↔ ‖p₀.eval (ζ : ℂ) / q₀.eval (ζ : ℂ)‖ = 1 := by
  obtain ⟨hR_lim, hdR_lim⟩ := rational_tendsto_stolzAngle p₀ q₀ hq₀ hb_eq ζ
  refine ⟨fun ⟨w, _, hw, hw_lim, _⟩ ↦ ?_, fun hnorm ↦ ?_⟩
  · have := stolzAngle_nhdsWithin_neBot ζ one_lt_two
    have hw_eq : w = p₀.eval (ζ : ℂ) / q₀.eval (ζ : ℂ) :=
      tendsto_nhds_unique (hw_lim 2 one_lt_two) (hR_lim 2 one_lt_two)
    rwa [← hw_eq]
  · exact ⟨p₀.eval (ζ : ℂ) / q₀.eval (ζ : ℂ), deriv (fun z ↦ p₀.eval z / q₀.eval z) (ζ : ℂ),
      hnorm, hR_lim, hdR_lim⟩

/-- Coprime-quotient boundary characterization for any rational `b : HInftyBanachAlg (ball 0 1)`. -/
theorem IsRationalHInfty.exists_coprime_hasAngularDerivativeAt_iff
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hrat : IsRationalHInfty b) :
    ∃ p₀ q₀ : ℂ[X], IsCoprime p₀ q₀ ∧ (∀ z ∈ Metric.closedBall (0 : ℂ) 1, q₀.eval z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, evalHInftyDisc b z = p₀.eval z / q₀.eval z) ∧
      ∀ ζ : Circle, HasAngularDerivativeAt b ζ ↔ ‖p₀.eval (ζ : ℂ) / q₀.eval (ζ : ℂ)‖ = 1 := by
  obtain ⟨p₀, q₀, hcop, hq₀, hb_eq⟩ := hrat.exists_coprime_ne_zero_closedBall
  exact ⟨p₀, q₀, hcop, hq₀, hb_eq, fun ζ ↦ IsRationalHInfty.hasAngularDerivativeAt_iff hq₀ hb_eq ζ⟩

private lemma hasAngularDerivativeAt_of_hyperbolicDeriv_eq
    {b₁ b₂ : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hb₁ : b₁ ∈ Metric.closedBall 0 1) (hb₂ : b₂ ∈ Metric.closedBall 0 1)
    (hrat₁ : IsRationalHInfty b₁) (hrat₂ : IsRationalHInfty b₂)
    (hnin₁ : ¬ IsInnerElement b₁)
    (hhyp : ∀ ω ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv (evalHInftyDisc b₁) ω‖ / (1 - ‖evalHInftyDisc b₁ ω‖ ^ 2) =
        ‖deriv (evalHInftyDisc b₂) ω‖ / (1 - ‖evalHInftyDisc b₂ ω‖ ^ 2))
    {ζ : Circle} (h₁ : HasAngularDerivativeAt b₁ ζ) :
    HasAngularDerivativeAt b₂ ζ := by
  have hnon₁ := hrat₁.not_mem_extremePoints_of_not_isInnerElement hb₁ hnin₁
  obtain ⟨w₁, L₁, hw₁, _, hd₁_rad, hq₁_rad, _, hpos₁⟩ := h₁.tendsto_caratheodoryQuotient hb₁
  obtain ⟨hc₁_pos, hL₁_ne⟩ :=
    hpos₁ fun z hz ↦ norm_evalHInftyDisc_lt_one_of_not_mem_extremePoints hb₁ hnon₁ hz
  set c₁ : ℝ := ((ζ : ℂ) * L₁ * starRingEnd ℂ w₁).re
  have hL₁_pos : 0 < ‖L₁‖ := norm_pos_iff.mpr hL₁_ne
  have hlim₁ : Tendsto
      (fun r : ℝ ↦ (1 - r ^ 2) *
        (‖deriv (evalHInftyDisc b₁) ((r : ℂ) * (ζ : ℂ))‖ /
          (1 - ‖evalHInftyDisc b₁ ((r : ℂ) * (ζ : ℂ))‖ ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (‖L₁‖ / c₁)) := by
    refine (hd₁_rad.norm.div hq₁_rad hc₁_pos.ne').congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
    have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [sq_nonneg r]
    dsimp only [Pi.div_apply]
    rw [mul_comm (r : ℂ) (ζ : ℂ)]
    field_simp [h1r2]
  have hlim₂ : Tendsto
      (fun r : ℝ ↦ (1 - r ^ 2) *
        (‖deriv (evalHInftyDisc b₂) ((r : ℂ) * (ζ : ℂ))‖ /
          (1 - ‖evalHInftyDisc b₂ ((r : ℂ) * (ζ : ℂ))‖ ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (‖L₁‖ / c₁)) := by
    refine hlim₁.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hmem : (r : ℂ) * (ζ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg hr0.le]
      exact hr1
    rw [hhyp _ hmem]
  obtain ⟨p₂, q₂, _, hq₂, hb₂_eq⟩ := hrat₂.exists_coprime_ne_zero_closedBall
  rw [IsRationalHInfty.hasAngularDerivativeAt_iff hq₂ hb₂_eq]
  obtain ⟨hR₂_lim, hdR₂_lim⟩ := rational_tendsto_stolzAngle p₂ q₂ hq₂ hb₂_eq ζ
  let R₂ : ℂ → ℂ := fun z ↦ p₂.eval z / q₂.eval z
  have hR₂_rad : Tendsto (fun r : ℝ ↦ evalHInftyDisc b₂ ((r : ℂ) * (ζ : ℂ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (R₂ (ζ : ℂ))) :=
    tendsto_radial_of_stolzAngle hR₂_lim
  have hdR₂_rad : Tendsto (fun r : ℝ ↦ deriv (evalHInftyDisc b₂) ((r : ℂ) * (ζ : ℂ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (deriv R₂ (ζ : ℂ))) :=
    tendsto_radial_of_stolzAngle hdR₂_lim
  have hR₂_le1 : ‖R₂ (ζ : ℂ)‖ ≤ 1 := by
    refine le_of_tendsto hR₂_rad.norm ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
    exact (norm_evalHInftyDisc_le b₂ _).trans (mem_closedBall_zero_iff.mp hb₂)
  by_contra hne1
  have hR₂_lt1 : ‖R₂ (ζ : ℂ)‖ < 1 := lt_of_le_of_ne hR₂_le1 hne1
  have hden_pos : 0 < 1 - ‖R₂ (ζ : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (R₂ (ζ : ℂ))]
  have hlim_zero : Tendsto
      (fun r : ℝ ↦ (1 - r ^ 2) *
        (‖deriv (evalHInftyDisc b₂) ((r : ℂ) * (ζ : ℂ))‖ /
          (1 - ‖evalHInftyDisc b₂ ((r : ℂ) * (ζ : ℂ))‖ ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hid : Tendsto (fun r : ℝ ↦ r) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto
        (fun r : ℝ ↦ (1 - r ^ 2) *
          (‖deriv (evalHInftyDisc b₂) ((r : ℂ) * (ζ : ℂ))‖ /
            (1 - ‖evalHInftyDisc b₂ ((r : ℂ) * (ζ : ℂ))‖ ^ 2)))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds ((1 - 1 ^ 2) * (‖deriv R₂ (ζ : ℂ)‖ / (1 - ‖R₂ (ζ : ℂ)‖ ^ 2)))) :=
      ((tendsto_const_nhds.sub (hid.pow 2)).mul
        (hdR₂_rad.norm.div (tendsto_const_nhds.sub (hR₂_rad.norm.pow 2)) hden_pos.ne'))
    simpa only [one_pow, sub_self, zero_mul] using h0
  have heq0 : ‖L₁‖ / c₁ = 0 := tendsto_nhds_unique hlim₂ hlim_zero
  exact (div_pos hL₁_pos hc₁_pos).ne' heq0

/-- **Invariance of Angular Derivative Sets under Hyperbolic Derivative Equality.**
If two rational non-inner Schur functions `b₁, b₂ ∈ Metric.closedBall 0 1` have equal Poincaré
(hyperbolic) derivatives `‖deriv b₁ ω‖ / (1 - ‖b₁ ω‖ ^ 2) = ‖deriv b₂ ω‖ / (1 - ‖b₂ ω‖ ^ 2)` for
all `ω ∈ Metric.ball 0 1`, then they have identical sets of angular derivative points on `Circle`.
-/
theorem IsRationalHInfty.angularDerivativePoints_eq_of_hyperbolicDeriv_eq
    {b₁ b₂ : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hb₁ : b₁ ∈ Metric.closedBall 0 1) (hb₂ : b₂ ∈ Metric.closedBall 0 1)
    (hrat₁ : IsRationalHInfty b₁) (hrat₂ : IsRationalHInfty b₂)
    (hnin₁ : ¬ IsInnerElement b₁) (hnin₂ : ¬ IsInnerElement b₂)
    (hhyp : ∀ ω ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv (evalHInftyDisc b₁) ω‖ / (1 - ‖evalHInftyDisc b₁ ω‖ ^ 2) =
        ‖deriv (evalHInftyDisc b₂) ω‖ / (1 - ‖evalHInftyDisc b₂ ω‖ ^ 2)) :
    {ζ : Circle | HasAngularDerivativeAt b₁ ζ} = {ζ : Circle | HasAngularDerivativeAt b₂ ζ} := by
  ext ζ
  exact ⟨hasAngularDerivativeAt_of_hyperbolicDeriv_eq hb₁ hb₂ hrat₁ hrat₂ hnin₁ hhyp,
    hasAngularDerivativeAt_of_hyperbolicDeriv_eq hb₂ hb₁ hrat₂ hrat₁ hnin₂
      fun ω hω ↦ (hhyp ω hω).symm⟩

end Complex
