/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Smooth One-Dimensional Strongly Log-Concave Variance Bound

This file proves the one-dimensional Brascamp--Lieb variance bound for `C³` potentials
`w : ℝ → ℝ` satisfying `∀ t, κ ≤ deriv (deriv w) t` (`0 < κ`), via the 1D monotone transport
`S = μ.quantile ∘ cdf (gaussianReal 0 1)` and the Gaussian Poincaré inequality.

## Main declarations

* `MeasureTheory.variance_id_logConcaveMeasure_le_of_contDiff_three`: if `0 < κ`, `ContDiff ℝ 3 w`,
  and `∀ t : ℝ, κ ≤ deriv (deriv w) t`, then `variance id (logConcaveMeasure w) ≤ κ⁻¹`.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped NNReal ENNReal

namespace MeasureTheory

/-! ### 1D Smooth Strongly Log-Concave Variance Bound via Monotone Transport -/

/-- A `C²` function `w : ℝ → ℝ` with `κ ≤ deriv (deriv w) t` everywhere is `κ`-strongly convex
on `Set.univ`. -/
private theorem strongConvexOn_of_contDiff_two_deriv_le {κ : ℝ} {w : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) (hκ : ∀ t : ℝ, κ ≤ deriv (deriv w) t) :
    StrongConvexOn Set.univ κ w := by
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
  have hsub : ContDiff ℝ 2 (fun t : ℝ ↦ w t - κ / 2 * t ^ 2) :=
    hw.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ w t - κ / 2 * t ^ 2) := by
    refine convexOn_of_deriv2_nonneg convex_univ hsub.continuous.continuousOn
      (hsub.differentiable (by decide)).differentiableOn
      ((hsub.deriv' (n := 1)).differentiable (by decide)).differentiableOn fun t _ ↦ ?_
    have hd1 : deriv (fun s : ℝ ↦ w s - κ / 2 * s ^ 2) = fun s ↦ deriv w s - κ * s := by
      ext s
      have hw' : HasDerivAt w (deriv w s) s := (hw.differentiable (by decide) s).hasDerivAt
      have hq' : HasDerivAt (fun u : ℝ ↦ κ / 2 * u ^ 2) (κ * s) s := by
        convert ((hasDerivAt_pow 2 s).const_mul (κ / 2)) using 1; ring
      exact (hw'.sub hq').deriv
    change 0 ≤ deriv (deriv (fun s : ℝ ↦ w s - κ / 2 * s ^ 2)) t
    rw [hd1]
    have hw'' : HasDerivAt (deriv w) (deriv (deriv w) t) t :=
      ((hw.deriv' (n := 1)).differentiable (by decide) t).hasDerivAt
    have hl' : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    have hdiff_sub : HasDerivAt (fun s : ℝ ↦ deriv w s - κ * s) (deriv (deriv w) t - κ) t :=
      hw''.sub hl'
    rw [hdiff_sub.deriv]
    linarith [hκ t]
  simpa only [Real.norm_eq_abs, sq_abs] using hconv

/-- Upper Gaussian tail bound: for `0 < a` and `0 < r`,
`∫ t in Ioi r, exp (-a * t ^ 2) ≤ (2 * a * r)⁻¹ * exp (-a * r ^ 2)`. -/
private theorem setIntegral_Ioi_exp_neg_mul_sq_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t in Ioi r, Real.exp (-a * t ^ 2) ≤ (2 * a * r)⁻¹ * Real.exp (-a * r ^ 2) := by
  have hint_l : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) (Ioi r) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hint_r : IntegrableOn (fun t : ℝ ↦ (t / r) * Real.exp (-a * t ^ 2)) (Ioi r) := by
    have h1 : Integrable (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2)) volume :=
      integrable_mul_exp_neg_mul_sq ha
    exact (h1.div_const r).integrableOn.congr_fun
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hle : ∫ t in Ioi r, Real.exp (-a * t ^ 2) ≤
      ∫ t in Ioi r, (t / r) * Real.exp (-a * t ^ 2) := by
    refine setIntegral_mono_on hint_l hint_r measurableSet_Ioi fun t ht ↦ ?_
    have htr : 1 ≤ t / r := (one_le_div hr).mpr (le_of_lt ht)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htr (Real.exp_pos _).le
  have hval : ∫ t in Ioi r, (t / r) * Real.exp (-a * t ^ 2) =
      (2 * a * r)⁻¹ * Real.exp (-a * r ^ 2) := by
    have hderiv : ∀ t ∈ Ici r,
        HasDerivAt (fun u : ℝ ↦ -(2 * a * r)⁻¹ * Real.exp (-a * u ^ 2))
          ((t / r) * Real.exp (-a * t ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ ↦ -a * u ^ 2) (-2 * a * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (-a)) using 1; ring
      convert (h1.exp.const_mul (-(2 * a * r)⁻¹)) using 1
      field_simp [ha.ne', hr.ne']
    have htend : Tendsto (fun u : ℝ ↦ -(2 * a * r)⁻¹ * Real.exp (-a * u ^ 2))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        have hneg : Tendsto (fun u : ℝ ↦ -a * u ^ 2) atTop atBot := by
          have := tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop ha)
          exact this.congr fun u ↦ by simp [neg_mul]
        exact Real.tendsto_exp_atBot.comp hneg
      simpa using hexp.const_mul (-(2 * a * r)⁻¹)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_r htend]
    ring
  exact hle.trans_eq hval

/-- Lower Gaussian tail bound by reflection: for `0 < a` and `r < 0`,
`∫ t in Iic r, exp (-a * t ^ 2) ≤ (2 * a * (-r))⁻¹ * exp (-a * r ^ 2)`. -/
private theorem setIntegral_Iic_exp_neg_mul_sq_le {a r : ℝ} (ha : 0 < a) (hr : r < 0) :
    ∫ t in Iic r, Real.exp (-a * t ^ 2) ≤ (2 * a * (-r))⁻¹ * Real.exp (-a * r ^ 2) := by
  have hneg : ∫ t in Iic r, Real.exp (-a * t ^ 2) = ∫ t in Ioi (-r), Real.exp (-a * t ^ 2) := by
    have h1 := integral_comp_neg_Iic r (fun t : ℝ ↦ Real.exp (-a * t ^ 2))
    simpa [neg_sq] using h1
  rw [hneg]
  simpa [neg_sq] using setIntegral_Ioi_exp_neg_mul_sq_le ha (neg_pos.mpr hr)

/-- If `f` has positive derivative at `a`, then `f x > f a` for all `x` in a right neighborhood of
`a`. -/
private theorem eventually_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {a f' : ℝ}
    (hf : HasDerivAt f f' a) (hf' : 0 < f') : ∀ᶠ x in 𝓝[>] a, f a < f x := by
  have hsl : Tendsto (slope f a) (𝓝[≠] a) (𝓝 f') := hasDerivAt_iff_tendsto_slope.mp hf
  have hpos : ∀ᶠ x in 𝓝[≠] a, 0 < slope f a x := hsl.eventually (Ioi_mem_nhds hf')
  have hsub : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_mono a fun _ hx ↦ ne_of_gt hx
  filter_upwards [hsub hpos, self_mem_nhdsWithin] with x hx hxa
  rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hxa)] at hx
  linarith

/-- If a `C²` function `ψ : ℝ → ℝ` satisfies `ψ''(z) > 0` whenever `ψ(z) > 0` and `ψ'(z) = 0`,
then at any point `z₀` with `ψ(z₀) > 0` and `ψ'(z₀) ≥ 0`, we have `ψ(z) ≥ ψ(z₀)` for all
`z ≥ z₀`. -/
private theorem le_of_second_deriv_pos_on_pos {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hmax : ∀ z : ℝ, 0 < ψ z → deriv ψ z = 0 → 0 < deriv (deriv ψ) z)
    {z₀ : ℝ} (h0 : 0 < ψ z₀) (hd0 : 0 ≤ deriv ψ z₀) :
    ∀ z : ℝ, z₀ ≤ z → ψ z₀ ≤ ψ z := by
  have hdiff1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hdiff2 : Differentiable ℝ (deriv ψ) := (hψ.deriv' (n := 1)).differentiable (by decide)
  have h_no_local_max : ∀ a b : ℝ, a < b → (∀ z ∈ Icc a b, 0 < ψ z) →
      ¬ (∃ m ∈ Ioo a b, IsMaxOn ψ (Icc a b) m) := by
    intro a b _ hpos ⟨m, hm, hmax_m⟩
    have hloc : IsLocalMax ψ m := hmax_m.isLocalMax (Icc_mem_nhds hm.1 hm.2)
    have hd_zero : deriv ψ m = 0 := hloc.deriv_eq_zero
    have hdd_pos : 0 < deriv (deriv ψ) m := hmax m (hpos m ⟨hm.1.le, hm.2.le⟩) hd_zero
    have hev : ∀ᶠ x in 𝓝[>] m, deriv ψ m < deriv ψ x :=
      eventually_gt_of_hasDerivAt_pos (hdiff2 m).hasDerivAt hdd_pos
    rw [hd_zero, eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set t := min b (m + δ / 2)
    have hmt : m < t := lt_min hm.2 (by linarith)
    have ht_le_b : t ≤ b := min_le_left _ _
    have hmono : StrictMonoOn ψ (Icc m t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc m t) hψ.continuous.continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hdist : dist x m < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        linarith [hx.2, min_le_right b (m + δ / 2)]
      exact hball hdist hx.1
    have hlt : ψ m < ψ t := hmono ⟨le_rfl, hmt.le⟩ ⟨hmt.le, le_rfl⟩ hmt
    have hle : ψ t ≤ ψ m := hmax_m ⟨hm.1.le.trans hmt.le, ht_le_b⟩
    linarith
  intro z hz
  by_contra hlt
  push Not at hlt
  have hlt_z : z₀ < z := lt_of_le_of_ne hz (fun h ↦ by subst h; linarith)
  have hex_gt : ∃ w ∈ Ioo z₀ z, ψ z₀ < ψ w := by
    rcases lt_or_eq_of_le hd0 with hd_pos | hd_zero
    · have hev := eventually_gt_of_hasDerivAt_pos (hdiff1 z₀).hasDerivAt hd_pos
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      set w := min ((z₀ + z) / 2) (z₀ + δ / 2)
      refine ⟨w, ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩, ?_⟩
      apply hball
      · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_min (by linarith) (by linarith)))]
        linarith [min_le_right ((z₀ + z) / 2) (z₀ + δ / 2)]
      · exact lt_min (by linarith) (by linarith)
    · have hdd_pos : 0 < deriv (deriv ψ) z₀ := hmax z₀ h0 hd_zero.symm
      have hev := eventually_gt_of_hasDerivAt_pos (hdiff2 z₀).hasDerivAt hdd_pos
      rw [← hd_zero, eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      set w := min ((z₀ + z) / 2) (z₀ + δ / 2)
      have hw0 : z₀ < w := lt_min (by linarith) (by linarith)
      have hmono : StrictMonoOn ψ (Icc z₀ w) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc z₀ w) hψ.continuous.continuousOn fun x hx ↦ ?_
        rw [interior_Icc] at hx
        have hdist : dist x z₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
          linarith [hx.2, min_le_right ((z₀ + z) / 2) (z₀ + δ / 2)]
        exact hball hdist hx.1
      exact ⟨w, ⟨hw0, (min_le_left _ _).trans_lt (by linarith)⟩,
        hmono ⟨le_rfl, hw0.le⟩ ⟨hw0.le, le_rfl⟩ hw0⟩
  obtain ⟨w, hw, hψw⟩ := hex_gt
  obtain ⟨m, hm_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hlt_z.le) hψ.continuous.continuousOn
  have hψm_gt : ψ z₀ < ψ m := hψw.trans_le (hm_max ⟨hw.1.le, hw.2.le⟩)
  have hm_ne_z0 : m ≠ z₀ := fun h ↦ by subst h; linarith
  have hm_ne_z : m ≠ z := fun h ↦ by subst h; linarith
  have hm_Ioo : m ∈ Ioo z₀ z :=
    ⟨lt_of_le_of_ne hm_mem.1 hm_ne_z0.symm, lt_of_le_of_ne hm_mem.2 hm_ne_z⟩
  have hpos_m : 0 < ψ m := h0.trans hψm_gt
  have hev_pos : ∀ᶠ x in 𝓝 m, 0 < ψ x := hψ.continuous.continuousAt.eventually (Ioi_mem_nhds hpos_m)
  obtain ⟨r, hr, hr_pos⟩ := Metric.eventually_nhds_iff.mp hev_pos
  set ρ := min (r / 2) (min (m - z₀) (z - m))
  have hρ : 0 < ρ := lt_min (by linarith) (lt_min (sub_pos.mpr hm_Ioo.1) (sub_pos.mpr hm_Ioo.2))
  refine h_no_local_max (m - ρ) (m + ρ) (by linarith) (fun x hx ↦ ?_)
    ⟨m, ⟨by linarith, by linarith⟩, ?_⟩
  · apply hr_pos
    rw [Real.dist_eq, abs_lt]
    have hρ1 : ρ ≤ r / 2 := min_le_left _ _
    constructor <;> linarith [hx.1, hx.2]
  · intro x hx
    have hρ2 : ρ ≤ m - z₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hρ3 : ρ ≤ z - m := (min_le_right _ _).trans (min_le_right _ _)
    exact hm_max ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Tail-comparison contradiction helper: if `1 < κ * c ^ 2`, `0 < κ`, `0 < c`, `0 < M`, then an
inequality of the form `(√(2π))⁻¹ exp(-(y + 1)²/2) ≤ M κ⁻¹ exp(-(κ/2)(c y + B)²)`
cannot hold for all sufficiently large `y`. -/
private theorem not_eventually_gaussian_tail_le {κ c M B : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hκc : 1 < κ * c ^ 2)
    (h : ∀ᶠ y : ℝ in atTop, 1 ≤ c * y + B →
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y + 1) ^ 2 / 2) ≤
        M * κ⁻¹ * Real.exp (-(κ / 2) * (c * y + B) ^ 2)) : False := by
  set A := (κ * c ^ 2 - 1) / 2
  have hA : 0 < A := by simp only [A]; linarith
  have htend : Tendsto (fun y : ℝ ↦ A * y ^ 2 + (κ * c * B - 1) * y +
      ((κ / 2) * B ^ 2 - 1 / 2)) atTop atTop := by
    have hdom : Tendsto (fun y : ℝ ↦ y * (A * y + (κ * c * B - 1))) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀
        (Tendsto.atTop_add (tendsto_id.const_mul_atTop hA) tendsto_const_nhds)
    have heq : (fun y : ℝ ↦ A * y ^ 2 + (κ * c * B - 1) * y + ((κ / 2) * B ^ 2 - 1 / 2)) =
        fun y ↦ y * (A * y + (κ * c * B - 1)) + ((κ / 2) * B ^ 2 - 1 / 2) := by
      ext y; ring
    rw [heq]
    exact hdom.atTop_add tendsto_const_nhds
  obtain ⟨y, hy_tail, hy_lin, hy_big⟩ :=
    (h.and ((eventually_ge_atTop ((1 - B) / c)).and
      (htend.eventually_gt_atTop (Real.log (M * κ⁻¹ * Real.sqrt (2 * Real.pi)))))).exists
  have hlin : 1 ≤ c * y + B := by
    have := (div_le_iff₀ hc).mp hy_lin; linarith
  have hcomb := hy_tail hlin
  have hpos_sqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.exp (-(y + 1) ^ 2 / 2) ≤
      M * κ⁻¹ * Real.sqrt (2 * Real.pi) * Real.exp (-(κ / 2) * (c * y + B) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hcomb hpos_sqrt.le
    field_simp [hpos_sqrt.ne'] at this ⊢
    linarith
  have hratio : Real.exp ((κ / 2) * (c * y + B) ^ 2 - (y + 1) ^ 2 / 2) ≤
      M * κ⁻¹ * Real.sqrt (2 * Real.pi) := by
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((κ / 2) * (c * y + B) ^ 2)).le
    have h4 : Real.exp (-(y + 1) ^ 2 / 2) = (Real.exp ((y + 1) ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    have h5 : -(κ / 2) * (c * y + B) ^ 2 + (κ / 2) * (c * y + B) ^ 2 = 0 := by ring
    calc Real.exp ((κ / 2) * (c * y + B) ^ 2)
        = Real.exp ((y + 1) ^ 2 / 2) *
            (Real.exp (-(y + 1) ^ 2 / 2) * Real.exp ((κ / 2) * (c * y + B) ^ 2)) := by
          rw [h4]; field_simp [(Real.exp_pos _).ne']
      _ ≤ Real.exp ((y + 1) ^ 2 / 2) *
            (M * κ⁻¹ * Real.sqrt (2 * Real.pi) *
              (Real.exp (-(κ / 2) * (c * y + B) ^ 2) *
                Real.exp ((κ / 2) * (c * y + B) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le; linarith [h3]
      _ = M * κ⁻¹ * Real.sqrt (2 * Real.pi) * Real.exp ((y + 1) ^ 2 / 2) := by
          rw [← Real.exp_add, h5, Real.exp_zero, mul_one]; ring
  have hlog_le : (κ / 2) * (c * y + B) ^ 2 - (y + 1) ^ 2 / 2 ≤
      Real.log (M * κ⁻¹ * Real.sqrt (2 * Real.pi)) := by
    rw [← Real.log_exp ((κ / 2) * (c * y + B) ^ 2 - (y + 1) ^ 2 / 2)]
    exact Real.log_le_log (Real.exp_pos _) hratio
  have halg : (κ / 2) * (c * y + B) ^ 2 - (y + 1) ^ 2 / 2 =
      A * y ^ 2 + (κ * c * B - 1) * y + ((κ / 2) * B ^ 2 - 1 / 2) := by
    simp only [A]; ring
  linarith

/-- **1D smooth strongly log-concave variance bound**: if `w : ℝ → ℝ` is `C³` with
`∀ t, κ ≤ deriv (deriv w) t` and `0 < κ`, then `variance id (logConcaveMeasure w) ≤ κ⁻¹`. -/
theorem variance_id_logConcaveMeasure_le_of_contDiff_three {κ : ℝ} {w : ℝ → ℝ}
    (hκ : 0 < κ) (hw : ContDiff ℝ 3 w) (hconv : ∀ t : ℝ, κ ≤ deriv (deriv w) t) :
    variance (id : ℝ → ℝ) (logConcaveMeasure w) ≤ κ⁻¹ := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by decide)
  have hW : StrongConvexOn Set.univ κ w := strongConvexOn_of_contDiff_two_deriv_le hw2 hconv
  have : IsProbabilityMeasure (logConcaveMeasure w) := hW.isProbabilityMeasure_logConcaveMeasure hκ
  have : NullSingletonClass (logConcaveMeasure w) := by
    rw [logConcaveMeasure_def]; infer_instance
  set μ := logConcaveMeasure w
  set p := logConcaveDensity w
  have hp_pos : ∀ t, 0 < p t := hW.logConcaveDensity_pos hκ
  have hp_cont : Continuous p := hW.continuous_logConcaveDensity
  have hμ_dens : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (p t)) := logConcaveMeasure_def w
  have hcdf_mono : StrictMono (cdf μ) :=
    TauCeti.Probability.strictMono_cdf_of_eq_withDensity hμ_dens hp_cont.measurable.aemeasurable
      hp_pos
  have hcdf_deriv : ∀ t, HasDerivAt (cdf μ) (p t) t := fun t ↦
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ_dens hp_cont.measurable.aemeasurable
      (ae_of_all _ fun u ↦ (hp_pos u).le) hp_cont.continuousAt
  set γ : Measure ℝ := gaussianReal 0 1
  set φ : ℝ → ℝ := gaussianPDFReal 0 1
  set Φ : ℝ → ℝ := fun z ↦ cdf γ z
  have hΦ_pos : ∀ z, 0 < Φ z := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
  have hΦ_lt_one : ∀ z, Φ z < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero
  have hΦ_deriv : ∀ z, HasDerivAt Φ (φ z) z :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
  have hφ_pos : ∀ z, 0 < φ z := fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero
  set S : ℝ → ℝ := fun z ↦ μ.quantile (Φ z)
  have hcdf_S : ∀ z, cdf μ (S z) = Φ z := fun z ↦
    Measure.cdf_quantile_of_noAtoms μ (hΦ_pos z) (hΦ_lt_one z)
  have hq_cont : ContinuousOn μ.quantile (Ioo 0 1) :=
    Measure.continuousOn_quantile_of_strictMonoOn μ ordConnected_univ
      (hcdf_mono.strictMonoOn _) (fun _ _ ↦ trivial)
  have hS_cont : Continuous S :=
    hq_cont.comp_continuous (continuous_iff_continuousAt.mpr fun z ↦ (hΦ_deriv z).continuousAt)
      fun z ↦ ⟨hΦ_pos z, hΦ_lt_one z⟩
  have hS_deriv : ∀ z, HasDerivAt S (φ z / p (S z)) z := by
    intro z
    have hq_d : HasDerivAt μ.quantile (p (S z))⁻¹ (Φ z) :=
      (hcdf_deriv (S z)).of_local_left_inverse
        (hq_cont.continuousAt (Ioo_mem_nhds (hΦ_pos z) (hΦ_lt_one z)))
        (hp_pos (S z)).ne'
        (by
          filter_upwards [Ioo_mem_nhds (hΦ_pos z) (hΦ_lt_one z)] with u hu
          exact Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2)
    have hcomp : HasDerivAt (fun u ↦ μ.quantile (Φ u)) ((p (S z))⁻¹ * φ z) z :=
      hq_d.comp z (hΦ_deriv z)
    simpa [S, div_eq_mul_inv, mul_comm] using hcomp
  have hS_deriv_eq : deriv S = fun z ↦ φ z / p (S z) := by
    ext z; exact (hS_deriv z).deriv
  have hS_deriv_pos : ∀ z, 0 < deriv S z := fun z ↦ by
    rw [hS_deriv_eq]; exact div_pos (hφ_pos z) (hp_pos (S z))
  have hZ_pos : 0 < logConcavePartition w := hW.logConcavePartition_pos hκ
  have hp_cd3 : ContDiff ℝ 3 p := by
    have : p = fun t ↦ (logConcavePartition w)⁻¹ * Real.exp (-w t) :=
      funext (logConcaveDensity_apply w)
    rw [this]
    exact contDiff_const.mul (hw.neg.exp)
  have hφ_cd3 : ContDiff ℝ 3 φ := by
    have : φ = fun z : ℝ ↦ (√(2 * Real.pi * 1))⁻¹ * Real.exp (-(z - 0) ^ 2 / (2 * 1)) := by
      ext z; simp [φ, gaussianPDFReal_def]
    rw [this]; fun_prop
  have hS_cd1 : ContDiff ℝ 1 S := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun z ↦ (hS_deriv z).differentiableAt, ?_⟩
    rw [hS_deriv_eq]
    exact hφ_cd3.continuous.div (hp_cont.comp hS_cont) fun z ↦ (hp_pos (S z)).ne'
  have hS_cd2 : ContDiff ℝ 2 S := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun z ↦ (hS_deriv z).differentiableAt, by simp, ?_⟩
    rw [hS_deriv_eq]
    exact (hφ_cd3.of_le (by decide)).div ((hp_cd3.of_le (by decide)).comp hS_cd1)
      fun z ↦ (hp_pos (S z)).ne'
  set ψ : ℝ → ℝ := fun z ↦ Real.log (Real.sqrt κ * deriv S z)
  have hψ_eq : ∀ z, ψ z =
      Real.log (Real.sqrt κ * (Real.sqrt (2 * Real.pi))⁻¹ * logConcavePartition w) -
        z ^ 2 / 2 + w (S z) := by
    intro z
    have h1 : Real.sqrt κ * deriv S z =
        Real.sqrt κ * (Real.sqrt (2 * Real.pi))⁻¹ * logConcavePartition w *
          Real.exp (-z ^ 2 / 2 + w (S z)) := by
      rw [hS_deriv_eq]
      simp only [φ, p, gaussianPDFReal_def, logConcaveDensity_def, NNReal.coe_one, mul_one,
        sub_zero]
      rw [Real.exp_add, Real.exp_neg]
      field_simp [hZ_pos.ne', (Real.exp_pos (w (S z))).ne']
    rw [show ψ z = Real.log (Real.sqrt κ * deriv S z) from rfl, h1,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hψ_cd2 : ContDiff ℝ 2 ψ := by
    have : ψ = fun z ↦
        Real.log (Real.sqrt κ * (Real.sqrt (2 * Real.pi))⁻¹ * logConcavePartition w) -
          z ^ 2 / 2 + w (S z) := funext hψ_eq
    rw [this]
    exact (contDiff_const.sub ((contDiff_id.pow 2).div_const 2)).add (hw2.comp hS_cd2)
  have hψ_d1 : ∀ z, HasDerivAt ψ (deriv w (S z) * deriv S z - z) z := by
    intro z
    have : ψ = fun u ↦
        Real.log (Real.sqrt κ * (Real.sqrt (2 * Real.pi))⁻¹ * logConcavePartition w) -
          u ^ 2 / 2 + w (S u) := funext hψ_eq
    rw [this]
    have hq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) z z := by
      convert (hasDerivAt_pow 2 z).div_const 2 using 1; ring
    have hcomp : HasDerivAt (fun u ↦ w (S u)) (deriv w (S z) * deriv S z) z :=
      ((hw2.differentiable (by decide) (S z)).hasDerivAt).comp z
        (hS_deriv z).differentiableAt.hasDerivAt
    convert ((hasDerivAt_const z _).sub hq).add hcomp using 1; ring
  have hψ_d1_eq : deriv ψ = fun z ↦ deriv w (S z) * deriv S z - z := by
    ext z; exact (hψ_d1 z).deriv
  have hψ_d2 : ∀ z, HasDerivAt (deriv ψ)
      (deriv (deriv w) (S z) * (deriv S z) ^ 2 + deriv w (S z) * deriv (deriv S) z - 1) z := by
    intro z
    rw [hψ_d1_eq]
    have hw'_d : HasDerivAt (fun u ↦ deriv w (S u)) (deriv (deriv w) (S z) * deriv S z) z :=
      (((hw2.deriv' (n := 1)).differentiable (by decide) (S z)).hasDerivAt).comp z
        (hS_deriv z).differentiableAt.hasDerivAt
    have hS'_d : HasDerivAt (deriv S) (deriv (deriv S) z) z :=
      ((hS_cd2.deriv' (n := 1)).differentiable (by decide) z).hasDerivAt
    have hmul : HasDerivAt (fun u ↦ deriv w (S u) * deriv S u - u)
        (deriv (deriv w) (S z) * deriv S z * deriv S z + deriv w (S z) * deriv (deriv S) z - 1) z :=
      (hw'_d.mul hS'_d).sub (hasDerivAt_id z)
    convert hmul using 1; ring
  have hS_d2_eq : ∀ z, deriv (deriv S) z = deriv ψ z * deriv S z := by
    intro z
    have hlog_d : HasDerivAt ψ ((deriv S z)⁻¹ * deriv (deriv S) z) z := by
      have hS'_d : HasDerivAt (fun u ↦ Real.sqrt κ * deriv S u)
          (Real.sqrt κ * deriv (deriv S) z) z :=
        ((hS_cd2.deriv' (n := 1)).differentiable (by decide) z).hasDerivAt.const_mul _
      have hpos : Real.sqrt κ * deriv S z ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.mpr hκ).ne' (hS_deriv_pos z).ne'
      convert hS'_d.log hpos using 1
      field_simp [(Real.sqrt_pos.mpr hκ).ne', (hS_deriv_pos z).ne']
    have heq : deriv ψ z = (deriv S z)⁻¹ * deriv (deriv S) z := hlog_d.deriv
    field_simp [(hS_deriv_pos z).ne'] at heq ⊢
    linarith
  have hmax_prop : ∀ z, 0 < ψ z → deriv ψ z = 0 → 0 < deriv (deriv ψ) z := by
    intro z hψz hdz
    rw [(hψ_d2 z).deriv, hS_d2_eq z, hdz, zero_mul, mul_zero, add_zero]
    have h1 : 1 < Real.sqrt κ * deriv S z := by
      have := Real.exp_lt_exp.mpr hψz
      rwa [Real.exp_zero, Real.exp_log (mul_pos (Real.sqrt_pos.mpr hκ) (hS_deriv_pos z))] at this
    have h2 : 1 < κ * (deriv S z) ^ 2 := by
      have hsq : (1 : ℝ) ^ 2 < (Real.sqrt κ * deriv S z) ^ 2 := sq_lt_sq' (by linarith) h1
      rwa [one_pow, mul_pow, Real.sq_sqrt hκ.le] at hsq
    have h3 : κ * (deriv S z) ^ 2 ≤ deriv (deriv w) (S z) * (deriv S z) ^ 2 :=
      mul_le_mul_of_nonneg_right (hconv (S z)) (sq_nonneg _)
    linarith
  have hψ_nonpos : ∀ z, ψ z ≤ 0 := by
    intro z₀
    by_contra hpos
    push Not at hpos
    obtain ⟨x₀, hx₀, _⟩ := hW.existsUnique_isMinOn_univ hκ
    set M := (logConcavePartition w)⁻¹ * Real.exp (-w x₀)
    have hM : 0 < M := mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _)
    have hp_env : ∀ t, p t ≤ M * Real.exp (-(κ / 2) * (t - x₀) ^ 2) := fun t ↦ by
      simpa [M, p, Real.norm_eq_abs, sq_abs] using hW.logConcaveDensity_le_gaussian hκ hx₀ t
    have hS_bound : ∀ z, 0 < Real.sqrt κ * deriv S z := fun z ↦
      mul_pos (Real.sqrt_pos.mpr hκ) (hS_deriv_pos z)
    set c := deriv S z₀
    have hc_pos : 0 < c := hS_deriv_pos z₀
    have hc_gt : 1 < κ * c ^ 2 := by
      have h1 : 1 < Real.sqrt κ * c := by
        have := Real.exp_lt_exp.mpr hpos
        rwa [Real.exp_zero, Real.exp_log (hS_bound z₀)] at this
      have hsq : (1 : ℝ) ^ 2 < (Real.sqrt κ * c) ^ 2 := sq_lt_sq' (by linarith) h1
      rwa [one_pow, mul_pow, Real.sq_sqrt hκ.le] at hsq
    rcases le_or_gt 0 (deriv ψ z₀) with hd0 | hd0
    · have hge : ∀ z, z₀ ≤ z → c ≤ deriv S z := by
        intro z hz
        have hψ_ge := le_of_second_deriv_pos_on_pos hψ_cd2 hmax_prop hpos hd0 z hz
        have hexp := Real.exp_le_exp.mpr hψ_ge
        rw [Real.exp_log (hS_bound z₀), Real.exp_log (hS_bound z)] at hexp
        exact le_of_mul_le_mul_left hexp (Real.sqrt_pos.mpr hκ)
      have hS_ge : ∀ z, z₀ ≤ z → S z₀ + c * (z - z₀) ≤ S z := by
        intro z hz
        have hmono : MonotoneOn (fun u ↦ S u - c * u) (Icc z₀ z) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc z₀ z)
            (hS_cont.sub (continuous_const.mul continuous_id)).continuousOn
            (fun u _ ↦ ((hS_deriv u).sub
              ((hasDerivAt_id u).const_mul c)).differentiableAt.differentiableWithinAt)
            fun u hu ↦ ?_
          rw [interior_Icc] at hu
          have hd : HasDerivAt (fun v ↦ S v - c * v) (deriv S u - c) u := by
            rw [hS_deriv_eq]
            convert (hS_deriv u).sub ((hasDerivAt_id u).const_mul c) using 1
            · rfl
            · simp
          rw [hd.deriv]; linarith [hge u hu.1.le]
        have := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
        linarith
      refine not_eventually_gaussian_tail_le (M := M) (B := S z₀ - c * z₀ - x₀) hκ hc_pos hc_gt ?_
      filter_upwards [eventually_ge_atTop (max z₀ 0)] with z hz hlin
      have hz0 : z₀ ≤ z := (le_max_left _ _).trans hz
      have hz_nn : 0 ≤ z := (le_max_right _ _).trans hz
      have hSz_ge : c * z + (S z₀ - c * z₀ - x₀) ≤ S z - x₀ := by linarith [hS_ge z hz0]
      have hgauss_lb : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z + 1) ^ 2 / 2) ≤ 1 - Φ z := by
        have h1 := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
          (m := 0) (s := z) (t := 1) 1 hz_nn
        rw [one_mul, Measure.measureReal_Ioi_eq_one_sub_cdf] at h1
        simpa [Φ, γ, gaussianPDFReal_def] using h1
      have hμ_ub : 1 - Φ z = ∫ t in Ioi (S z), p t := by
        rw [← hcdf_S z, ← Measure.measureReal_Ioi_eq_one_sub_cdf, hμ_dens]
        exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
          (ae_of_all _ fun t ↦ (hp_pos t).le) measurableSet_Ioi.nullMeasurableSet
          (hW.integrable_logConcaveDensity hκ).integrableOn.aemeasurable
      have hint_ub : ∫ t in Ioi (S z), p t ≤
          M * κ⁻¹ * Real.exp (-(κ / 2) * (c * z + (S z₀ - c * z₀ - x₀)) ^ 2) := by
        have h1 : ∫ t in Ioi (S z), p t ≤
            ∫ t in Ioi (S z), M * Real.exp (-(κ / 2) * (t - x₀) ^ 2) :=
          setIntegral_mono_on (hW.integrable_logConcaveDensity hκ).integrableOn
            (((integrable_exp_neg_mul_sq (half_pos hκ)).comp_sub_right x₀).const_mul M).integrableOn
            measurableSet_Ioi fun t _ ↦ hp_env t
        have hshift : ∫ t in Ioi (S z), Real.exp (-(κ / 2) * (t - x₀) ^ 2) =
            ∫ u in Ioi (S z - x₀), Real.exp (-(κ / 2) * u ^ 2) := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
            ← integral_sub_right_eq_self (fun t ↦ (Ioi (S z - x₀)).indicator
              (fun u ↦ Real.exp (-(κ / 2) * u ^ 2)) t) x₀]
          congr 1; ext t; simp [Set.indicator]
        rw [integral_const_mul, hshift] at h1
        have h2 := setIntegral_Ioi_exp_neg_mul_sq_le (half_pos hκ) (by linarith : 0 < S z - x₀)
        have hinv : (2 * (κ / 2) * (S z - x₀))⁻¹ ≤ κ⁻¹ := by
          rw [show 2 * (κ / 2) * (S z - x₀) = κ * (S z - x₀) by ring,
            inv_le_inv₀ (mul_pos hκ (by linarith)) hκ]
          nlinarith
        have hexp : Real.exp (-(κ / 2) * (S z - x₀) ^ 2) ≤
            Real.exp (-(κ / 2) * (c * z + (S z₀ - c * z₀ - x₀)) ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith) hSz_ge])
        calc ∫ t in Ioi (S z), p t
            ≤ M * ∫ u in Ioi (S z - x₀), Real.exp (-(κ / 2) * u ^ 2) := h1
          _ ≤ M * ((2 * (κ / 2) * (S z - x₀))⁻¹ * Real.exp (-(κ / 2) * (S z - x₀) ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 hM.le
          _ ≤ M * (κ⁻¹ * Real.exp (-(κ / 2) * (c * z + (S z₀ - c * z₀ - x₀)) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity))
                hM.le
          _ = M * κ⁻¹ * Real.exp (-(κ / 2) * (c * z + (S z₀ - c * z₀ - x₀)) ^ 2) := by ring
      exact hgauss_lb.trans (hμ_ub ▸ hint_ub)
    · set ψr : ℝ → ℝ := fun z ↦ ψ (-z)
      have hψr_cd2 : ContDiff ℝ 2 ψr := hψ_cd2.comp contDiff_neg
      have hd1_r : ∀ z, deriv ψr z = -deriv ψ (-z) := fun z ↦ by
        have h1 : HasDerivAt ψr (deriv ψ (-z) * (-1)) z :=
          ((hψ_cd2.differentiable (by decide) (-z)).hasDerivAt).comp z (hasDerivAt_neg z)
        simpa using h1.deriv
      have hd2_r : ∀ z, deriv (deriv ψr) z = deriv (deriv ψ) (-z) := fun z ↦ by
        have hfn : deriv ψr = fun u ↦ -deriv ψ (-u) := funext hd1_r
        rw [hfn]
        have h1 : HasDerivAt (fun u ↦ deriv ψ (-u)) (deriv (deriv ψ) (-z) * (-1)) z :=
          (((hψ_cd2.deriv' (n := 1)).differentiable (by decide) (-z)).hasDerivAt).comp z
            (hasDerivAt_neg z)
        simpa using h1.neg.deriv
      have hmax_r : ∀ z, 0 < ψr z → deriv ψr z = 0 → 0 < deriv (deriv ψr) z := fun z h1 h2 ↦ by
        rw [hd2_r z]; exact hmax_prop (-z) h1 (by rw [hd1_r] at h2; linarith)
      have hge_neg : ∀ z, z ≤ z₀ → c ≤ deriv S z := by
        intro z hz
        have hψ_ge := le_of_second_deriv_pos_on_pos hψr_cd2 hmax_r
          (z₀ := -z₀) (by simpa [ψr] using hpos) (by rw [hd1_r]; simp; linarith)
          (-z) (neg_le_neg hz)
        simp only [ψr, neg_neg] at hψ_ge
        have hexp := Real.exp_le_exp.mpr hψ_ge
        rw [Real.exp_log (hS_bound z₀), Real.exp_log (hS_bound z)] at hexp
        exact le_of_mul_le_mul_left hexp (Real.sqrt_pos.mpr hκ)
      have hS_le : ∀ z, z ≤ z₀ → S z ≤ S z₀ + c * (z - z₀) := by
        intro z hz
        have hmono : MonotoneOn (fun u ↦ S u - c * u) (Icc z z₀) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc z z₀)
            (hS_cont.sub (continuous_const.mul continuous_id)).continuousOn
            (fun u _ ↦ ((hS_deriv u).sub
              ((hasDerivAt_id u).const_mul c)).differentiableAt.differentiableWithinAt)
            fun u hu ↦ ?_
          rw [interior_Icc] at hu
          have hd : HasDerivAt (fun v ↦ S v - c * v) (deriv S u - c) u := by
            rw [hS_deriv_eq]
            convert (hS_deriv u).sub ((hasDerivAt_id u).const_mul c) using 1
            · rfl
            · simp
          rw [hd.deriv]; linarith [hge_neg u hu.2.le]
        have := hmono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
        linarith
      have hΦ_symm : ∀ y : ℝ, Φ (-y) = 1 - Φ y := fun y ↦ by
        simp only [Φ, γ, TauCeti.Probability.cdf_gaussianReal_zero_one, neg_div,
          TauCeti.Real.erf_neg]
        ring
      refine not_eventually_gaussian_tail_le (M := M) (B := x₀ - S z₀ + c * z₀) hκ hc_pos hc_gt ?_
      filter_upwards [eventually_ge_atTop (max (-z₀) 0)] with y hy hlin
      have hy0 : -z₀ ≤ y := (le_max_left _ _).trans hy
      have hy_nn : 0 ≤ y := (le_max_right _ _).trans hy
      have hSy_ge : c * y + (x₀ - S z₀ + c * z₀) ≤ x₀ - S (-y) := by
        linarith [hS_le (-y) (by linarith)]
      have hgauss_lb : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y + 1) ^ 2 / 2) ≤ Φ (-y) := by
        rw [hΦ_symm y]
        have h1 := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
          (m := 0) (s := y) (t := 1) 1 hy_nn
        rw [one_mul, Measure.measureReal_Ioi_eq_one_sub_cdf] at h1
        simpa [Φ, γ, gaussianPDFReal_def] using h1
      have hμ_ub : Φ (-y) = ∫ t in Iic (S (-y)), p t := by
        rw [← hcdf_S (-y), cdf_eq_real, hμ_dens]
        exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
          (ae_of_all _ fun t ↦ (hp_pos t).le) measurableSet_Iic.nullMeasurableSet
          (hW.integrable_logConcaveDensity hκ).integrableOn.aemeasurable
      have hint_ub : ∫ t in Iic (S (-y)), p t ≤
          M * κ⁻¹ * Real.exp (-(κ / 2) * (c * y + (x₀ - S z₀ + c * z₀)) ^ 2) := by
        have h1 : ∫ t in Iic (S (-y)), p t ≤
            ∫ t in Iic (S (-y)), M * Real.exp (-(κ / 2) * (t - x₀) ^ 2) :=
          setIntegral_mono_on (hW.integrable_logConcaveDensity hκ).integrableOn
            (((integrable_exp_neg_mul_sq (half_pos hκ)).comp_sub_right x₀).const_mul M).integrableOn
            measurableSet_Iic fun t _ ↦ hp_env t
        have hshift : ∫ t in Iic (S (-y)), Real.exp (-(κ / 2) * (t - x₀) ^ 2) =
            ∫ u in Iic (S (-y) - x₀), Real.exp (-(κ / 2) * u ^ 2) := by
          rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
            ← integral_sub_right_eq_self (fun t ↦ (Iic (S (-y) - x₀)).indicator
              (fun u ↦ Real.exp (-(κ / 2) * u ^ 2)) t) x₀]
          congr 1; ext t; simp [Set.indicator]
        rw [integral_const_mul, hshift] at h1
        have h2 := setIntegral_Iic_exp_neg_mul_sq_le (half_pos hκ) (by linarith : S (-y) - x₀ < 0)
        have hinv : (2 * (κ / 2) * -(S (-y) - x₀))⁻¹ ≤ κ⁻¹ := by
          rw [show 2 * (κ / 2) * -(S (-y) - x₀) = κ * (x₀ - S (-y)) by ring,
            inv_le_inv₀ (mul_pos hκ (by linarith)) hκ]
          nlinarith
        have hexp : Real.exp (-(κ / 2) * (S (-y) - x₀) ^ 2) ≤
            Real.exp (-(κ / 2) * (c * y + (x₀ - S z₀ + c * z₀)) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq : (c * y + (x₀ - S z₀ + c * z₀)) ^ 2 ≤ (S (-y) - x₀) ^ 2 := by
            rw [show (S (-y) - x₀) ^ 2 = (x₀ - S (-y)) ^ 2 by ring]
            exact sq_le_sq' (by linarith) hSy_ge
          nlinarith
        calc ∫ t in Iic (S (-y)), p t
            ≤ M * ∫ u in Iic (S (-y) - x₀), Real.exp (-(κ / 2) * u ^ 2) := h1
          _ ≤ M * ((2 * (κ / 2) * -(S (-y) - x₀))⁻¹ * Real.exp (-(κ / 2) * (S (-y) - x₀) ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 hM.le
          _ ≤ M * (κ⁻¹ * Real.exp (-(κ / 2) * (c * y + (x₀ - S z₀ + c * z₀)) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity))
                hM.le
          _ = M * κ⁻¹ * Real.exp (-(κ / 2) * (c * y + (x₀ - S z₀ + c * z₀)) ^ 2) := by ring
      exact hgauss_lb.trans (hμ_ub ▸ hint_ub)
  set K : ℝ≥0 := ⟨(Real.sqrt κ)⁻¹, by positivity⟩
  have hS_lip : LipschitzWith K S := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hS_deriv z).differentiableAt) fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (hS_deriv_pos z)]
    have hexp := Real.exp_le_exp.mpr (hψ_nonpos z)
    rw [Real.exp_zero, Real.exp_log (mul_pos (Real.sqrt_pos.mpr hκ) (hS_deriv_pos z))] at hexp
    change deriv S z ≤ (Real.sqrt κ)⁻¹
    rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hκ)]
    linarith
  have hmap : γ.map S = μ := by
    have h1 : γ.map Φ = volume.restrict (Ioo (0 : ℝ) 1) := by
      have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
      rw [show Φ = ⇑(cdf γ) from rfl, Measure.cdf_map_eq_volume_restrict γ,
        restrict_Ioo_eq_restrict_Icc]
    have hcomp : γ.map S = (γ.map Φ).map μ.quantile := by
      rw [Measure.map_map (Measure.measurable_quantile μ) (cdf γ).mono.measurable]; rfl
    rw [hcomp, h1, Measure.map_quantile_volume_Ioo μ]
  have hS_Lp : MemLp S 2 γ := by
    have hμ_Lp : MemLp (id : ℝ → ℝ) 2 μ := hW.memLp_id_two_logConcaveMeasure hκ
    rw [← hmap, memLp_map_measure_iff hμ_Lp.aestronglyMeasurable hS_cont.measurable.aemeasurable]
      at hμ_Lp
    exact hμ_Lp
  rw [← hmap, variance_id_map hS_cont.measurable.aemeasurable]
  calc variance S γ ≤ 1 * (K : ℝ) ^ 2 :=
        TauCeti.Probability.poincareInequality_gaussianReal_zero_one.variance_le_of_lipschitzWith
          zero_le_one hS_lip hS_Lp
    _ = κ⁻¹ := by
        change 1 * ((Real.sqrt κ)⁻¹) ^ 2 = κ⁻¹
        rw [one_mul, inv_pow, Real.sq_sqrt hκ.le]

end MeasureTheory
