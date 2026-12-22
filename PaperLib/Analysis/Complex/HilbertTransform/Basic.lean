module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Pointwise Principal-Value Hilbert Transform

This module develops the pointwise Cauchy principal-value Hilbert transform on compactly supported
smooth functions:

* `Complex.hilbertTransformPV` defined via the symmetric Cauchy principal-value limit
  `lim_{δ → 0⁺} π⁻¹ ∫_{|s - s'| ≥ δ} u(s') / (s - s') ds'`;
* its folded Lebesgue integral representation over `(0, ∞)` for compactly supported `C¹` data;
* algebraic, conjugation, translation, parity, and real-valuedness properties;
* strict positivity on `(0, ∞)` for nonnegative even decreasing smooth bumps, yielding a
  non-vacuity witness;
* smooth parametric dependence on `ℝ × ℝ` and smoothness on `C^∞_c(ℝ, ℂ)`.

## Main declarations

* `Complex.hilbertTransformPV`, `Complex.hilbertTransformPV_def`
* `Complex.tendsto_hilbertTransformPV_trunc`, `Complex.hilbertTransformPV_eq_folded_integral`
* `Complex.hilbertTransformPV_zero`, `Complex.hilbertTransformPV_add`,
  `Complex.hilbertTransformPV_sub`, `Complex.hilbertTransformPV_neg`,
  `Complex.hilbertTransformPV_const_mul`, `Complex.hilbertTransformPV_conj`,
  `Complex.hilbertTransformPV_translate`, `Complex.hilbertTransformPV_even_neg`,
  `Complex.hilbertTransformPV_real_im_eq_zero`, `Complex.hilbertTransformPV_re_pos_of_even_antitone`
* `Complex.contDiff_hilbertTransformPV_param`, `Complex.contDiff_hilbertTransformPV`
* `Complex.exists_hilbertTransformPV_ne_zero`

## References

* Yoshimasa Matsuno, *Multiphase solutions and their reductions for a nonlocal nonlinear
  Schr\"odinger equation with focusing nonlinearity*, arXiv:2302.05108 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Real ContDiff

namespace Complex

section HilbertTransformPV

/-- Pointwise Cauchy principal-value Hilbert transform of `u : ℝ → ℂ` at `s : ℝ`:
`H u (s) = lim_{δ → 0⁺} π⁻¹ ∫_{|s - s'| ≥ δ} u(s') / (s - s') ds'`. -/
noncomputable def hilbertTransformPV (u : ℝ → ℂ) (s : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun δ ↦
    (Real.pi : ℂ)⁻¹ * ∫ s' in {s' : ℝ | δ ≤ |s - s'|}, u s' / ((s - s' : ℝ) : ℂ)

/-- Definitional formula for `Complex.hilbertTransformPV`. -/
theorem hilbertTransformPV_def (u : ℝ → ℂ) (s : ℝ) :
    hilbertTransformPV u s =
      limUnder (𝓝[>] (0 : ℝ)) fun δ ↦
        (Real.pi : ℂ)⁻¹ * ∫ s' in {s' : ℝ | δ ≤ |s - s'|}, u s' / ((s - s' : ℝ) : ℂ) := rfl

private lemma exists_radius_and_lipschitz_of_hasCompactSupport {u : ℝ → ℂ}
    (hsupp : HasCompactSupport u) (hu : ContDiff ℝ 1 u) :
    ∃ R > (0 : ℝ), (∀ x : ℝ, R ≤ |x| → u x = 0) ∧
      ∃ L ≥ (0 : ℝ), ∀ x y : ℝ, ‖u x - u y‖ ≤ L * |x - y| := by
  obtain ⟨R, hRpos, hR⟩ := hsupp.exists_pos_le_norm
  obtain ⟨L, hL⟩ := (hu.continuous_deriv le_rfl).bounded_above_of_compact_support hsupp.deriv
  refine ⟨R, hRpos, fun x hx ↦ hR x (by simpa [Real.norm_eq_abs] using hx),
    max L 0, le_max_right _ _, fun x y ↦ ?_⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hu.differentiable one_ne_zero) z) (fun z _ ↦ (hL z).trans (le_max_left _ _))
    convex_univ (mem_univ y) (mem_univ x)

private lemma integrableOn_folded_Ioi {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (u (s - t) - u (s + t)) / (t : ℂ)) (Ioi (0 : ℝ)) := by
  obtain ⟨R, _, hR, L, _, hLip⟩ := exists_radius_and_lipschitz_of_hasCompactSupport hsupp hu
  have hcont : ContinuousOn (fun t : ℝ ↦ (u (s - t) - u (s + t)) / (t : ℂ)) (Ioi 0) :=
    (((hu.continuous.comp (continuous_const.sub continuous_id)).sub
      (hu.continuous.comp (continuous_const.add continuous_id))).continuousOn).div
      Complex.continuous_ofReal.continuousOn fun _ ht ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hdom : Integrable ((Ioc (0 : ℝ) (|s| + R)).indicator fun _ ↦ 2 * L) :=
    (integrableOn_const (C := 2 * L) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc
  refine hdom.integrableOn.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  by_cases htM : t ≤ |s| + R
  · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) (|s| + R) from ⟨ht, htM⟩),
      norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h1 := hLip (s - t) (s + t)
    rw [show s - t - (s + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity)] at h1
    exact (div_le_iff₀ ht).mpr (by linarith)
  · push Not at htM
    have h1 : R ≤ |s - t| := by
      have := abs_sub_abs_le_abs_sub t s; rw [abs_sub_comm, abs_of_pos ht] at this; linarith
    have h2 : R ≤ |s + t| := by
      have := abs_sub_abs_le_abs_sub t (-s)
      rw [sub_neg_eq_add, add_comm, abs_neg, abs_of_pos ht] at this; linarith
    rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) (|s| + R) from fun h ↦ htM.not_ge h.2),
      hR _ h1, hR _ h2, sub_self, zero_div, norm_zero]

private lemma integrableOn_cauchy_set {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : Continuous u) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ}
    (hA : MeasurableSet A) (hAsub : A ⊆ {s' : ℝ | δ ≤ |s - s'|}) :
    IntegrableOn (fun s' : ℝ ↦ u s' / ((s - s' : ℝ) : ℂ)) A := by
  have hcont : ContinuousOn (fun s' : ℝ ↦ u s' / ((s - s' : ℝ) : ℂ)) A :=
    hu.continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
      fun s' hs' ↦ Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le (hAsub hs')))
  refine ((hu.integrable_of_hasCompactSupport (μ := volume) hsupp).norm.const_mul
    δ⁻¹).integrableOn.mono' (hcont.aestronglyMeasurable hA) ?_
  filter_upwards [ae_restrict_mem hA] with s' hs'
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hAsub hs')) (norm_nonneg _)

private lemma integral_cauchy_trunc_eq_folded {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : Continuous u) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ s' in {s' : ℝ | δ ≤ |s - s'|}, u s' / ((s - s' : ℝ) : ℂ)) =
      ∫ t in Ici δ, (u (s - t) - u (s + t)) / (t : ℂ) := by
  have hset : {s' : ℝ | δ ≤ |s - s'|} = Iic (s - δ) ∪ Ici (s + δ) := by
    ext s'; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hdisj : Disjoint (Iic (s - δ)) (Ici (s + δ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ici.mp h2]
  rw [hset, setIntegral_union hdisj measurableSet_Ici
    (integrableOn_cauchy_set hsupp hu s hδ measurableSet_Iic fun _ hx ↦ hset ▸ Or.inl hx)
    (integrableOn_cauchy_set hsupp hu s hδ measurableSet_Ici fun _ hx ↦ hset ▸ Or.inr hx)]
  have hL : (∫ s' in Iic (s - δ), u s' / ((s - s' : ℝ) : ℂ)) =
      ∫ t in Ici δ, u (s - t) / (t : ℂ) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ s]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : s - t ∈ Iic (s - δ) ↔ t ∈ Ici δ := by
      simp only [mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only; by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_sub_cancel]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hR : (∫ s' in Ici (s + δ), u s' / ((s - s' : ℝ) : ℂ)) =
      ∫ t in Ici δ, -(u (s + t) / (t : ℂ)) := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_add_left_eq_self (μ := volume) _ s]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : s + t ∈ Ici (s + δ) ↔ t ∈ Ici δ := by
      simp only [mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only; by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_add_cancel_left,
        Complex.ofReal_neg, div_neg]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hint_shift (v : ℝ → ℂ) (hv : Continuous v) (hsv : HasCompactSupport v) :
      IntegrableOn (fun t : ℝ ↦ v t / (t : ℂ)) (Ici δ) := by
    have hc : ContinuousOn (fun t : ℝ ↦ v t / (t : ℂ)) (Ici δ) :=
      hv.continuousOn.div Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Complex.ofReal_ne_zero.mpr (hδ.trans_le ht).ne'
    refine ((hv.integrable_of_hasCompactSupport (μ := volume) hsv).norm.const_mul
      δ⁻¹).integrableOn.mono' (hc.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : δ ≤ t)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hδ.le.trans ht), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ ht) (norm_nonneg _)
  have hint1 : IntegrableOn (fun t : ℝ ↦ u (s - t) / (t : ℂ)) (Ici δ) :=
    hint_shift (fun t ↦ u (s - t)) (hu.comp (continuous_const.sub continuous_id))
      (hsupp.comp_homeomorph (Homeomorph.subLeft s))
  have hint2 : IntegrableOn (fun t : ℝ ↦ -(u (s + t) / (t : ℂ))) (Ici δ) :=
    (hint_shift (fun t ↦ u (s + t)) (hu.comp (continuous_const.add continuous_id))
      (hsupp.comp_homeomorph (Homeomorph.addLeft s))).neg
  rw [hL, hR, ← integral_add hint1 hint2]
  exact setIntegral_congr_fun measurableSet_Ici fun _ _ ↦ by ring

/-- For compactly supported `C¹` data `u : ℝ → ℂ`, the symmetrically truncated Cauchy principal
value integrals converge as `δ → 0⁺` to the folded Lebesgue integral over `(0, ∞)`. -/
theorem tendsto_hilbertTransformPV_trunc {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (s : ℝ) :
    Tendsto
      (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ s' in {s' : ℝ | δ ≤ |s - s'|}, u s' / ((s - s' : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (u (s - t) - u (s + t)) / (t : ℂ))) := by
  let g : ℝ → ℂ := fun t ↦ (u (s - t) - u (s + t)) / (t : ℂ)
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := integrableOn_folded_Ioi hsupp hu s
  have hlim : Tendsto (fun δ : ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ici δ).indicator g t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
      (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ici)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hg.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
    exact (indicator_of_mem hδ.2.le g).symm
  refine (hlim.const_mul (Real.pi : ℂ)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hδ),
    integral_cauchy_trunc_eq_folded hsupp hu.continuous s hδ]

/-- Folded integral representation of `Complex.hilbertTransformPV` for compactly supported `C¹`
data. -/
theorem hilbertTransformPV_eq_folded_integral {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (s : ℝ) :
    hilbertTransformPV u s =
      (Real.pi : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (u (s - t) - u (s + t)) / (t : ℂ) :=
  (tendsto_hilbertTransformPV_trunc hsupp hu s).limUnder_eq

/-- The principal-value Hilbert transform of the zero function vanishes identically. -/
@[simp, grind =] theorem hilbertTransformPV_zero (s : ℝ) : hilbertTransformPV 0 s = 0 := by
  rw [hilbertTransformPV_def, show (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ s' in {s' : ℝ | δ ≤ |s - s'|}, (0 : ℝ → ℂ) s' / ((s - s' : ℝ) : ℂ)) = fun _ ↦ 0 by
    ext; simp]
  exact tendsto_const_nhds.limUnder_eq

/-- Additivity of `Complex.hilbertTransformPV` on compactly supported `C¹` functions. -/
theorem hilbertTransformPV_add {u v : ℝ → ℂ} (hsu : HasCompactSupport u) (hu : ContDiff ℝ 1 u)
    (hsv : HasCompactSupport v) (hv : ContDiff ℝ 1 v) (s : ℝ) :
    hilbertTransformPV (fun x ↦ u x + v x) s = hilbertTransformPV u s + hilbertTransformPV v s := by
  rw [hilbertTransformPV_eq_folded_integral (u := fun x ↦ u x + v x) (hsu.add hsv) (hu.add hv) s,
    hilbertTransformPV_eq_folded_integral hsu hu s, hilbertTransformPV_eq_folded_integral hsv hv s,
    ← mul_add, ← integral_add (integrableOn_folded_Ioi hsu hu s) (integrableOn_folded_Ioi hsv hv s)]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Negation equivariance of `Complex.hilbertTransformPV` on compactly supported `C¹` functions. -/
theorem hilbertTransformPV_neg {u : ℝ → ℂ} (hsu : HasCompactSupport u) (hu : ContDiff ℝ 1 u)
    (s : ℝ) : hilbertTransformPV (fun x ↦ -u x) s = -hilbertTransformPV u s := by
  rw [hilbertTransformPV_eq_folded_integral (u := fun x ↦ -u x) hsu.neg hu.neg s,
    hilbertTransformPV_eq_folded_integral hsu hu s, ← mul_neg, ← integral_neg]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Subtraction compatibility of `Complex.hilbertTransformPV` on compactly supported `C¹`
functions. -/
theorem hilbertTransformPV_sub {u v : ℝ → ℂ} (hsu : HasCompactSupport u) (hu : ContDiff ℝ 1 u)
    (hsv : HasCompactSupport v) (hv : ContDiff ℝ 1 v) (s : ℝ) :
    hilbertTransformPV (fun x ↦ u x - v x) s =
      hilbertTransformPV u s - hilbertTransformPV v s := by
  rw [show (fun x ↦ u x - v x) = fun x ↦ u x + -v x from funext fun _ ↦ sub_eq_add_neg _ _,
    hilbertTransformPV_add (v := fun x ↦ -v x) hsu hu hsv.neg hv.neg s,
    hilbertTransformPV_neg hsv hv s, sub_eq_add_neg]

/-- Complex scalar homogeneity of `Complex.hilbertTransformPV` on compactly supported `C¹`
functions. -/
theorem hilbertTransformPV_const_mul {u : ℝ → ℂ} (hsu : HasCompactSupport u) (hu : ContDiff ℝ 1 u)
    (c : ℂ) (s : ℝ) : hilbertTransformPV (fun x ↦ c * u x) s = c * hilbertTransformPV u s := by
  rw [hilbertTransformPV_eq_folded_integral (u := fun x ↦ c * u x) hsu.mul_left
      (contDiff_const.mul hu) s,
    hilbertTransformPV_eq_folded_integral hsu hu s, mul_left_comm c, ← integral_const_mul c]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Complex conjugation commutes with `Complex.hilbertTransformPV` on compactly supported `C¹`
functions. -/
theorem hilbertTransformPV_conj {u : ℝ → ℂ} (hsu : HasCompactSupport u) (hu : ContDiff ℝ 1 u)
    (s : ℝ) :
    hilbertTransformPV (fun x ↦ starRingEnd ℂ (u x)) s =
      starRingEnd ℂ (hilbertTransformPV u s) := by
  rw [hilbertTransformPV_eq_folded_integral (u := fun x ↦ starRingEnd ℂ (u x))
      (hsu.comp_left (map_zero _)) (Complex.conjCLE.contDiff.comp hu) s,
    hilbertTransformPV_eq_folded_integral hsu hu s, map_mul, map_inv₀, Complex.conj_ofReal,
    ← integral_conj]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [map_div₀, map_sub, Complex.conj_ofReal]

/-- Translation equivariance of `Complex.hilbertTransformPV` (unconditional). -/
theorem hilbertTransformPV_translate (u : ℝ → ℂ) (a s : ℝ) :
    hilbertTransformPV (fun x ↦ u (x + a)) s = hilbertTransformPV u (s + a) := by
  simp only [hilbertTransformPV_def]; congr 1; funext δ; congr 1
  have hm (c : ℝ) : MeasurableSet {x : ℝ | δ ≤ |c - x|} :=
    (isClosed_le (continuous_const : Continuous fun _ : ℝ ↦ δ)
      (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
  have htr := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun s' : ℝ ↦ ({x : ℝ | δ ≤ |s + a - x|}).indicator
      (fun x ↦ u x / ((s + a - x : ℝ) : ℂ)) s') a
  rw [← integral_indicator (hm s), ← integral_indicator (hm (s + a)), ← htr]
  refine integral_congr_ae (.of_forall fun s' ↦ ?_)
  have hmem : s' + a ∈ {x : ℝ | δ ≤ |s + a - x|} ↔ s' ∈ {x : ℝ | δ ≤ |s - x|} := by
    simp [add_sub_add_right_eq_sub]
  dsimp only; by_cases hs' : s' ∈ {x : ℝ | δ ≤ |s - x|}
  · rw [indicator_of_mem hs', indicator_of_mem (hmem.mpr hs'), add_sub_add_right_eq_sub]
  · rw [indicator_of_notMem hs', indicator_of_notMem (mt hmem.mp hs')]

/-- The principal-value Hilbert transform of an even compactly supported `C¹` function is odd. -/
theorem hilbertTransformPV_even_neg {u : ℝ → ℂ} (hsu : HasCompactSupport u) (hu : ContDiff ℝ 1 u)
    (heven : Function.Even u) (s : ℝ) :
    hilbertTransformPV u (-s) = -hilbertTransformPV u s := by
  rw [hilbertTransformPV_eq_folded_integral hsu hu (-s),
    hilbertTransformPV_eq_folded_integral hsu hu s, ← mul_neg, ← integral_neg]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have h1 : u (-s - t) = u (s + t) := by rw [show -s - t = -(s + t) by ring]; exact heven _
  have h2 : u (-s + t) = u (s - t) := by rw [show -s + t = -(s - t) by ring]; exact heven _
  rw [h1, h2]; ring

/-- The principal-value Hilbert transform of a real-valued compactly supported `C¹` function is
real-valued. -/
theorem hilbertTransformPV_real_im_eq_zero {u : ℝ → ℝ} (hsu : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (s : ℝ) :
    (hilbertTransformPV (fun x ↦ (u x : ℂ)) s).im = 0 := by
  have hconj := hilbertTransformPV_conj (u := fun x ↦ (u x : ℂ))
    (hsu.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hu) s
  rw [show (fun x ↦ starRingEnd ℂ (u x : ℂ)) = fun x ↦ (u x : ℂ) from
    funext fun _ ↦ Complex.conj_ofReal _] at hconj
  exact Complex.conj_eq_iff_im.mp hconj.symm

/-- For an even compactly supported `C¹` bump `u : ℝ → ℝ` that is nonincreasing on `[0, ∞)` with
`u 0 > 0` (which automatically implies `u ≥ 0` everywhere), the real part of
`hilbertTransformPV u s` is strictly positive for every `s > 0`. -/
theorem hilbertTransformPV_re_pos_of_even_antitone {u : ℝ → ℝ} (hsu : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (heven : Function.Even u) (hanti : AntitoneOn u (Ici (0 : ℝ)))
    (h0 : 0 < u 0) {s : ℝ} (hs : 0 < s) :
    0 < (hilbertTransformPV (fun x ↦ (u x : ℂ)) s).re := by
  have hsu' : HasCompactSupport (fun x ↦ (u x : ℂ)) := hsu.comp_left Complex.ofReal_zero
  have hu' : ContDiff ℝ 1 (fun x ↦ (u x : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
  rw [hilbertTransformPV_eq_folded_integral hsu' hu' s]
  let g : ℝ → ℝ := fun t ↦ (u (s - t) - u (s + t)) / t
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) :=
    (integrableOn_folded_Ioi hsu' hu' s).re.congr_fun (fun _ _ ↦ by
      simp only [RCLike.re_to_complex, g]; rw [← Complex.ofReal_sub, ← Complex.ofReal_div,
        Complex.ofReal_re]) measurableSet_Ioi
  rw [show (∫ t in Ioi (0 : ℝ), ((u (s - t) : ℂ) - (u (s + t) : ℂ)) / (t : ℂ)) =
        ((∫ t in Ioi (0 : ℝ), g t : ℝ) : ℂ) by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ Complex.ofRealCLM (g t))
        fun _ _ ↦ by simp [g], Complex.ofRealCLM.integral_comp_comm hg_int]; rfl,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine mul_pos (inv_pos.mpr Real.pi_pos) ?_
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) :=
    (((hu.continuous.comp (continuous_const.sub continuous_id)).sub
      (hu.continuous.comp (continuous_const.add continuous_id))).continuousOn).div
      continuousOn_id fun _ ht ↦ ne_of_gt ht
  have hg_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t (ht : 0 < t) ↦ by
    have h1 : u (s + t) ≤ u |s - t| :=
      hanti (abs_nonneg _) (mem_Ici.mpr (by linarith)) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h2 : u |s - t| = u (s - t) := by
      rcases le_or_gt 0 (s - t) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, heven (s - t)]
    exact div_nonneg (sub_nonneg.mpr (h2 ▸ h1)) ht.le
  have hex : ∃ t₀ ∈ Ioi (0 : ℝ), 0 < g t₀ := by
    by_contra hall; push Not at hall
    have hstep : ∀ n : ℕ, u (2 * (n : ℝ) * s) = u 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        let t : ℝ := (2 * (n : ℝ) + 1) * s
        have ht : 0 < t := by positivity
        have hsub0 : u (s - t) = u (s + t) := sub_eq_zero.mp
          ((div_eq_zero_iff.mp (le_antisymm (hall t ht) (hg_nonneg t ht))).resolve_right ht.ne')
        rw [show 2 * ((n + 1 : ℕ) : ℝ) * s = s + t by push_cast; simp only [t]; ring,
          ← hsub0, show s - t = -(2 * (n : ℝ) * s) by simp only [t]; ring, heven, ih]
    obtain ⟨R, -, hR⟩ := hsu.exists_pos_le_norm
    obtain ⟨n, hn⟩ := exists_nat_gt (R / (2 * s))
    have hlarge : R ≤ ‖2 * (n : ℝ) * s‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * s)).mp hn]
    linarith [hR (2 * (n : ℝ) * s) hlarge, hstep n]
  obtain ⟨t₀, ht₀, hgt₀⟩ := hex
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp
    (((hg_cont.continuousAt (isOpen_Ioi.mem_nhds ht₀)).eventually (lt_mem_nhds hgt₀)).and
      (isOpen_Ioi.mem_nhds ht₀))
  have hsub : Ioo (t₀ - r / 2) (t₀ + r / 2) ⊆ Ioi (0 : ℝ) := fun _ ht ↦
    (hr (show dist _ t₀ < r by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).2
  refine (lt_of_lt_of_le ?_ (setIntegral_mono_set hg_int
    (ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg) hsub.eventuallySubset))
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hg_nonneg t (hsub ht))
    (hg_int.mono_set hsub), inter_eq_right.mpr fun _ ht ↦ ne_of_gt (hr (show dist _ t₀ < r by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).1, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith)

private lemma contDiff_folded_near {U : ℝ × ℝ → ℂ} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ ↦
      ∫ t in Ioo (0 : ℝ) 1, -∫ τ in Ioc (-1 : ℝ) 1, fderiv ℝ U (q.1 + τ * t, q.2) (1, 0) := by
  have hd₁U : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ fderiv ℝ U q (1, 0) :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hU.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hK₁ : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ ↦
      -∫ τ in Ioc (-1 : ℝ) 1, fderiv ℝ U (z.1.1 + τ * z.2, z.1.2) (1, 0) :=
    (hd₁U.comp (((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).add
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).prodMk
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))).parametric_integral
      isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne |>.neg
  exact hK₁.parametric_integral isCompact_Icc Ioo_subset_Icc_self measure_Ioo_lt_top.ne

private lemma contDiff_folded_far {U : ℝ × ℝ → ℂ} (hU : ContDiff ℝ ∞ U) {M : ℝ} :
    ContDiff ℝ ∞ fun q : ℝ × ℝ ↦
      ∫ t in Ioc (1 : ℝ) M, (t⁻¹ : ℝ) • (U (q.1 - t, q.2) - U (q.1 + t, q.2)) := by
  have hnum : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ ↦
      U (z.1.1 - z.2, z.1.2) - U (z.1.1 + z.2, z.1.2) :=
    (hU.comp (((contDiff_fst.comp contDiff_fst).sub contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst))).sub
    (hU.comp (((contDiff_fst.comp contDiff_fst).add contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst)))
  have hinv : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦ z.2⁻¹) (univ ×ˢ Icc (1 : ℝ) M) :=
    contDiffOn_snd.inv fun ⟨_, _⟩ ⟨_, ht⟩ ↦ by linarith [ht.1]
  exact contDiffOn_univ.mp ((hinv.smul hnum.contDiffOn).parametric_integral isOpen_univ
    isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne)

private lemma folded_eq_neg_integral_fderiv {U : ℝ × ℝ → ℂ} (hU : ContDiff ℝ ∞ U)
    {s p t : ℝ} (ht0 : 0 < t) :
    (U (s - t, p) - U (s + t, p)) / (t : ℂ) =
      -∫ τ in Ioc (-1 : ℝ) 1, fderiv ℝ U (s + τ * t, p) (1, 0) := by
  have hd₁U_cont : Continuous fun q : ℝ × ℝ ↦ fderiv ℝ U q (1, 0) :=
    ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hU.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
  have hderiv : ∀ τ ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ U (s + τ * t, p))
        ((t : ℂ) * fderiv ℝ U (s + τ * t, p) (1, 0)) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (s + τ * t, p)) (t, (0 : ℝ)) τ :=
      (by simpa using ((hasDerivAt_id τ).mul_const t).const_add s :
        HasDerivAt (fun τ : ℝ ↦ s + τ * t) t τ).prodMk (hasDerivAt_const τ p)
    refine (((hU.differentiable (by simp)) (s + τ * t, p)).hasFDerivAt.comp_hasDerivAt τ
      hlin).congr_deriv ?_
    rw [show (t, (0 : ℝ)) = t • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul, Complex.real_smul]
  have hcont_d : Continuous fun τ : ℝ ↦ (t : ℂ) * fderiv ℝ U (s + τ * t, p) (1, 0) :=
    continuous_const.mul (hd₁U_cont.comp
      ((continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_const))
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_d.intervalIntegrable _ _)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hftc
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_const_mul] at hftc
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr ht0.ne')]; linear_combination hftc

private lemma hilbertTransformPV_eq_near_add_far {U : ℝ × ℝ → ℂ} (hU : ContDiff ℝ ∞ U)
    {R s₀ s p : ℝ} (hR : ∀ s' p' : ℝ, R < |s'| → U (s', p') = 0)
    (hs1 : s₀ - 1 < s) (hs2 : s < s₀ + 1) :
    hilbertTransformPV (fun s' ↦ U (s', p)) s =
      (Real.pi : ℂ)⁻¹ *
        ((∫ t in Ioo (0 : ℝ) 1, -∫ τ in Ioc (-1 : ℝ) 1, fderiv ℝ U (s + τ * t, p) (1, 0)) +
          ∫ t in Ioc (1 : ℝ) (|s₀| + max R 0 + 2),
            (t⁻¹ : ℝ) • (U (s - t, p) - U (s + t, p))) := by
  let M : ℝ := |s₀| + max R 0 + 2
  have hM1 : 1 < M := by linarith [abs_nonneg s₀, le_max_right R 0]
  have hsupp_p : HasCompactSupport (fun s' ↦ U (s', p)) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(max R 0)) (b := max R 0)) fun s' hs' ↦ abs_le.mp <|
        (by by_contra hgt; push Not at hgt; exact Function.mem_support.mp hs' (hR s' p hgt) :
          |s'| ≤ R).trans (le_max_left _ _)
  have hu_p : ContDiff ℝ 1 (fun s' ↦ U (s', p)) :=
    (hU.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  rw [hilbertTransformPV_eq_folded_integral hsupp_p hu_p s]; congr 1
  have hzero_tail : ∀ t ∈ Ioi M, (U (s - t, p) - U (s + t, p)) / (t : ℂ) = 0 :=
    fun t (ht : M < t) ↦ by
      have hsabs : |s| ≤ |s₀| + 1 :=
        abs_le.mpr ⟨by linarith [neg_abs_le s₀], by linarith [le_abs_self s₀]⟩
      have h1 : R < |s - t| := by
        have := abs_sub_abs_le_abs_sub t s
        rw [abs_sub_comm, abs_of_pos (by linarith)] at this
        exact (le_max_left R 0).trans_lt (by simp only [M] at ht; linarith)
      have h2 : R < |s + t| := by
        have := abs_sub_abs_le_abs_sub t (-s)
        rw [sub_neg_eq_add, add_comm, abs_neg, abs_of_pos (by linarith)] at this
        exact (le_max_left R 0).trans_lt (by simp only [M] at ht; linarith)
      rw [hR _ p h1, hR _ p h2, sub_self, zero_div]
  have hint_all := integrableOn_folded_Ioi hsupp_p hu_p s
  rw [(Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ M)).symm,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi (by linarith))),
    setIntegral_eq_zero_of_forall_eq_zero hzero_tail, add_zero,
    (Ioc_union_Ioc_eq_Ioc zero_le_one hM1.le).symm,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_all.mono_set Ioc_subset_Ioi_self)
      (hint_all.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one))),
    integral_Ioc_eq_integral_Ioo]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ folded_eq_neg_integral_fderiv hU ht.1
  · exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
      simp only [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- Parametric smoothness of the principal-value Hilbert transform: if `U : ℝ × ℝ → ℂ` is smooth
and vanishes uniformly for `|s| > R`, then `(s, p) ↦ hilbertTransformPV (fun s' ↦ U (s', p)) s` is
`C^∞` on `ℝ × ℝ`. -/
theorem contDiff_hilbertTransformPV_param {U : ℝ × ℝ → ℂ} (hU : ContDiff ℝ ∞ U)
    (hsupp : ∃ R : ℝ, ∀ s p : ℝ, R < |s| → U (s, p) = 0) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ hilbertTransformPV (fun s' ↦ U (s', q.2)) q.1 := by
  obtain ⟨R, hR⟩ := hsupp
  rw [contDiff_iff_contDiffAt]; rintro ⟨s₀, p₀⟩
  have hsum : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ((∫ t in Ioo (0 : ℝ) 1, -∫ τ in Ioc (-1 : ℝ) 1, fderiv ℝ U (q.1 + τ * t, q.2) (1, 0)) +
          ∫ t in Ioc (1 : ℝ) (|s₀| + max R 0 + 2),
            (t⁻¹ : ℝ) • (U (q.1 - t, q.2) - U (q.1 + t, q.2)))) (s₀, p₀) :=
    (contDiff_const.mul ((contDiff_folded_near hU).add (contDiff_folded_far hU))).contDiffAt
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_Ioo (a := s₀ - 1) (b := s₀ + 1)).prod isOpen_univ).mem_nhds
    ⟨⟨by linarith, by linarith⟩, trivial⟩] with ⟨s, p⟩ ⟨⟨hs1, hs2⟩, _⟩
  exact hilbertTransformPV_eq_near_add_far hU hR hs1 hs2

/-- Smoothness of the principal-value Hilbert transform on `C^∞_c(ℝ, ℂ)`. -/
theorem contDiff_hilbertTransformPV {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (hilbertTransformPV u) := by
  obtain ⟨R, -, hR⟩ := hsupp.exists_pos_le_norm
  have hparam := contDiff_hilbertTransformPV_param (U := fun q : ℝ × ℝ ↦ u q.1)
    (hu.comp contDiff_fst) ⟨R, fun s _ hs ↦ hR s (by simpa [Real.norm_eq_abs] using hs.le)⟩
  rw [show hilbertTransformPV u =
      (fun q : ℝ × ℝ ↦ hilbertTransformPV (fun s' ↦ u s') q.1) ∘ (fun s : ℝ ↦ (s, (0 : ℝ)))
    from rfl]
  exact hparam.comp (contDiff_id.prodMk contDiff_const)

/-- Non-vacuity witness: there exists a compactly supported `C^∞` function `u : ℝ → ℂ` whose
principal-value Hilbert transform is nonzero at `1` (whereas `hilbertTransformPV 0 1 = 0`). -/
theorem exists_hilbertTransformPV_ne_zero :
    ∃ u : ℝ → ℂ, HasCompactSupport u ∧ ContDiff ℝ ∞ u ∧ hilbertTransformPV u 1 ≠ 0 := by
  let f : ℝ → ℝ := fun x ↦ Real.smoothTransition (2 - x ^ 2)
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2)) fun x hx ↦ by
      have : 0 < 2 - x ^ 2 := by
        by_contra hle; push Not at hle
        exact Function.mem_support.mp hx (Real.smoothTransition.zero_of_nonpos hle)
      exact ⟨by nlinarith, by nlinarith⟩
  have hf_smooth : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hre := hilbertTransformPV_re_pos_of_even_antitone hf_supp (hf_smooth.of_le (by simp))
    (fun _ ↦ by simp [f]) (fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦
      Real.smoothTransition.monotone (by nlinarith))
    (by
      have h1 : f 0 = 1 := by
        simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
        exact Real.smoothTransition.one_of_one_le (by norm_num)
      linarith) one_pos
  refine ⟨fun x ↦ (f x : ℂ), hf_supp.comp_left Complex.ofReal_zero,
    Complex.ofRealCLM.contDiff.comp hf_smooth, fun h0 ↦ ?_⟩
  rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre

end HilbertTransformPV

end Complex
