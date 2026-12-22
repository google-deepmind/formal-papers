module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Grunsky Logarithm and Grunsky Coefficients

This module develops the canonical Grunsky logarithm and Grunsky coefficients for normalized
univalent functions $f \in \mathcal{S}$ (`Complex.IsSchlicht`) on the open unit disc
`Metric.ball (0 : ℂ) 1`:

1. The canonical holomorphic difference-quotient logarithm `Complex.grunskyLog` satisfying
   $\exp(L_f(t, z)) = \mathrm{dslope}\, f\, z\, t$ on $B(0, 1) \times B(0, 1)$ and symmetry
   $L_f(t, z) = L_f(z, t)$.
2. The Grunsky coefficients `Complex.grunskyCoeff` ($\omega_{p, q}$), their symmetry
   $\omega_{p, q} = \omega_{q, p}$, the convergent bivariate Taylor expansion of
   `Complex.grunskyLog`, and row-wise Taylor expansions in the second variable.

## Main declarations

* `Complex.grunskyLog`, `Complex.grunskyLog_def`, `Complex.grunskyLog_zero_zero`,
  `Complex.grunskyLog_comm`, `Complex.analyticOnNhd_grunskyLog`, `Complex.exp_grunskyLog_eq_dslope`,
  `Complex.hasDerivAt_grunskyLog`.
* `Complex.grunskyCoeff`, `Complex.grunskyCoeff_def`, `Complex.grunskyCoeff_zero_zero`,
  `Complex.grunskyCoeff_one_zero`, `Complex.hasSum_grunskyLog`, `Complex.hasSum_grunskyCoeff_row`,
  `Complex.grunskyCoeff_comm`.

## References

* Milutin Obradović, Nikola Tuneski, *Improvements of certain results of the class $\mathcal{S}$
  of univalent functions*, arXiv:2411.13102 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Grunsky logarithm and bivariate difference-quotient analyticity -/

private lemma dslope_comm (f : ℂ → ℂ) (t z : ℂ) : dslope f z t = dslope f t z := by
  rcases eq_or_ne t z with rfl | hne
  · rfl
  · rw [dslope_of_ne _ hne, dslope_of_ne _ hne.symm, slope_def_field, slope_def_field,
      ← neg_sub (f z) (f t), ← neg_sub z t, neg_div_neg_eq]

private lemma dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f z t ≠ 0 := by
  rcases eq_or_ne t z with rfl | hne
  · rw [dslope_same]
    exact TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn ht
  · rw [dslope_of_ne _ hne, slope_def_field]
    exact div_ne_zero (sub_ne_zero.mpr fun h ↦ hne (hf.injOn ht hz h)) (sub_ne_zero.mpr hne)

private lemma dslope_eq_integral_deriv_segment {f : ℂ → ℂ} (hf : IsSchlicht f)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f z t = ∫ u in (0 : ℝ)..1, deriv f (z + (u : ℂ) * (t - z)) := by
  have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, z + (u : ℂ) * (t - z) ∈ Metric.ball (0 : ℂ) 1 := by
    intro u hu
    have hconv := (convex_ball (0 : ℂ) 1) hz ht (sub_nonneg.mpr hu.2) hu.1 (by ring)
    rw [show z + (u : ℂ) * (t - z) = (1 - u) • z + u • t by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring]
    exact hconv
  have hcont : ContinuousOn (fun u : ℝ ↦ deriv f (z + (u : ℂ) * (t - z))) (Set.Icc 0 1) := by
    have hd_cont : ContinuousOn (deriv f) (Metric.ball 0 1) :=
      (hf.differentiableOn.deriv isOpen_ball).continuousOn
    exact hd_cont.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun u hu ↦ hseg u hu
  rcases eq_or_ne t z with rfl | hne
  · simp [dslope_same]
  · rw [dslope_of_ne _ hne, slope_def_field]
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (z + (s : ℂ) * (t - z)))
          ((t - z) * deriv f (z + (u : ℂ) * (t - z))) u := by
      intro u hu
      have hdf := (hf.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (hseg u hu))).hasDerivAt
      have harg : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) * (t - z)) (t - z) u := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        simpa using (h1.mul_const (t - z)).const_add z
      exact (hdf.scomp u harg).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun u : ℝ ↦ (t - z) * deriv f (z + (u : ℂ) * (t - z)))
        volume 0 1 :=
      (hcont.const_smul (t - z)).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ by rw [Set.uIcc_of_le zero_le_one] at hu; exact hderiv u hu) hint
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hftc
    rw [show z + (t - z) = t by ring, mul_comm] at hftc
    exact (div_eq_iff (sub_ne_zero.mpr hne)).mpr hftc.symm

private lemma analyticAt_dslope_prod {f : ℂ → ℂ} (hf : IsSchlicht f)
    {t₀ z₀ : ℂ} (ht₀ : t₀ ∈ Metric.ball (0 : ℂ) 1) (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ dslope f p.2 p.1) (t₀, z₀) := by
  have hseg0 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      z₀ + (u : ℂ) * (t₀ - z₀) ∈ Metric.ball (0 : ℂ) 1 := by
    intro u hu
    have hconv := (convex_ball (0 : ℂ) 1) hz₀ ht₀ (sub_nonneg.mpr hu.2) hu.1 (by ring)
    rw [show z₀ + (u : ℂ) * (t₀ - z₀) = (1 - u) • z₀ + u • t₀ by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring]
    exact hconv
  let K : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  let φ : ℝ → ℂ := fun u ↦ ((max 0 (min 1 u) : ℝ) : ℂ)
  have hφ : Continuous φ := Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.min continuous_id))
  have hφK : ∀ u : ℝ, φ u ∈ K := fun u ↦
    ⟨max 0 (min 1 u), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  let F : (ℂ × ℂ) × ℂ → ℂ := fun q ↦ deriv f (q.1.2 + q.2 * (q.1.1 - q.1.2))
  have hF_an : ∀ w ∈ K, AnalyticAt ℂ F ((t₀, z₀), w) := by
    rintro _ ⟨u, hu, rfl⟩
    have hball : z₀ + (u : ℂ) * (t₀ - z₀) ∈ Metric.ball (0 : ℂ) 1 := hseg0 u hu
    have hdf_an : AnalyticAt ℂ (deriv f) (z₀ + (u : ℂ) * (t₀ - z₀)) :=
      ((hf.differentiableOn.deriv isOpen_ball).analyticOnNhd isOpen_ball) _ hball
    have harg_an : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ q.1.2 + q.2 * (q.1.1 - q.1.2))
        ((t₀, z₀), (u : ℂ)) :=
      (analyticAt_snd.comp analyticAt_fst).add
        (analyticAt_snd.mul
          ((analyticAt_fst.comp analyticAt_fst).sub (analyticAt_snd.comp analyticAt_fst)))
    exact hdf_an.comp_of_eq harg_an rfl
  let g : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hg_int : Integrable g volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hI_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ ∫ u : ℝ, g u • F (p, φ u)) (t₀, z₀) :=
    TauCeti.analyticAt_integral_smul hK hφ hφK hF_an hg_int
  have h_ev : (fun p : ℂ × ℂ ↦ dslope f p.2 p.1) =ᶠ[𝓝 (t₀, z₀)]
      (fun p : ℂ × ℂ ↦ ∫ u : ℝ, g u • F (p, φ u)) := by
    have hmem : Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 ∈ 𝓝 (t₀, z₀) :=
      (isOpen_ball.prod isOpen_ball).mem_nhds ⟨ht₀, hz₀⟩
    filter_upwards [hmem] with p hp
    rw [dslope_eq_integral_deriv_segment hf hp.1 hp.2,
      intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hind : (∫ u : ℝ, g u • F (p, φ u)) = ∫ u in Set.Icc (0 : ℝ) 1, F (p, φ u) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      congr 1
      ext u
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, hu]
    rw [hind]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    have hφu : φ u = (u : ℂ) := by simp only [φ, min_eq_right hu.2, max_eq_right hu.1]
    simp [F, hφu]
  exact hI_an.congr h_ev.symm

/-- Canonical holomorphic logarithm `Complex.grunskyLog f t z` of the difference quotient
`(f t - f z) / (t - z)` on `Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1`, defined via radial
logarithmic integration from `(0, 0)`. -/
noncomputable def grunskyLog (f : ℂ → ℂ) (t z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1,
    fderiv ℂ (fun p : ℂ × ℂ ↦ dslope f p.2 p.1) ((s : ℂ) * t, (s : ℂ) * z) (t, z) /
      dslope f ((s : ℂ) * z) ((s : ℂ) * t)

/-- Definitional formula for `Complex.grunskyLog`. -/
theorem grunskyLog_def (f : ℂ → ℂ) (t z : ℂ) :
    grunskyLog f t z = ∫ s in (0 : ℝ)..1,
      fderiv ℂ (fun p : ℂ × ℂ ↦ dslope f p.2 p.1) ((s : ℂ) * t, (s : ℂ) * z) (t, z) /
        dslope f ((s : ℂ) * z) ((s : ℂ) * t) := by
  rfl

/-- At the origin `(0, 0)`, `Complex.grunskyLog f 0 0 = 0`. -/
@[simp, grind =]
theorem grunskyLog_zero_zero (f : ℂ → ℂ) : grunskyLog f 0 0 = 0 := by
  simp only [grunskyLog, mul_zero, Prod.mk_zero_zero, map_zero, zero_div,
    intervalIntegral.integral_zero]

/-- Symmetry of the Grunsky logarithm: for `IsSchlicht f` and `t, z ∈ Metric.ball 0 1`,
`grunskyLog f t z = grunskyLog f z t`. -/
theorem grunskyLog_comm {f : ℂ → ℂ} (hf : IsSchlicht f)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    grunskyLog f t z = grunskyLog f z t := by
  rw [grunskyLog_def, grunskyLog_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hst : (s : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
    nlinarith [norm_nonneg t, hs.2]
  have hsz : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z, hs.2]
  let Q : ℂ × ℂ → ℂ := fun p ↦ dslope f p.2 p.1
  let sw : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    ContinuousLinearMap.prod (ContinuousLinearMap.snd ℂ ℂ ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hQ_sw : Q ∘ sw = Q := by
    ext p
    exact dslope_comm f p.2 p.1
  have hQ_diff : DifferentiableAt ℂ Q (sw ((s : ℂ) * t, (s : ℂ) * z)) :=
    (analyticAt_dslope_prod hf hsz hst).differentiableAt
  have hcomp := fderiv_comp ((s : ℂ) * t, (s : ℂ) * z) hQ_diff sw.differentiableAt
  rw [hQ_sw, sw.fderiv] at hcomp
  have hval := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ ↦ L (t, z)) hcomp
  change fderiv ℂ Q ((s : ℂ) * t, (s : ℂ) * z) (t, z) =
      fderiv ℂ Q ((s : ℂ) * z, (s : ℂ) * t) (z, t) at hval
  rw [dslope_comm f ((s : ℂ) * z) ((s : ℂ) * t), hval]

/-- Joint complex analyticity of `Complex.grunskyLog` on
`Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_grunskyLog {f : ℂ → ℂ} (hf : IsSchlicht f) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ grunskyLog f p.1 p.2)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) := by
  rintro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
  let Q : ℂ × ℂ → ℂ := fun p ↦ dslope f p.2 p.1
  let K : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  let φ : ℝ → ℂ := fun u ↦ ((max 0 (min 1 u) : ℝ) : ℂ)
  have hφ : Continuous φ := Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.min continuous_id))
  have hφK : ∀ u : ℝ, φ u ∈ K := fun u ↦
    ⟨max 0 (min 1 u), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  let F : (ℂ × ℂ) × ℂ → ℂ := fun q ↦
    (q.1.1 * (fderiv ℂ Q (q.2 * q.1.1, q.2 * q.1.2) (1, 0)) +
      q.1.2 * (fderiv ℂ Q (q.2 * q.1.1, q.2 * q.1.2) (0, 1))) / Q (q.2 * q.1.1, q.2 * q.1.2)
  have hF_an : ∀ w ∈ K, AnalyticAt ℂ F ((t₀, z₀), w) := by
    rintro _ ⟨s, hs, rfl⟩
    have hst : (s : ℂ) * t₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [mem_ball_zero_iff.mp ht₀, norm_nonneg t₀, hs.2]
    have hsz : (s : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [mem_ball_zero_iff.mp hz₀, norm_nonneg z₀, hs.2]
    have hQ_an : AnalyticAt ℂ Q ((s : ℂ) * t₀, (s : ℂ) * z₀) :=
      analyticAt_dslope_prod hf hst hsz
    have harg_an : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ (q.2 * q.1.1, q.2 * q.1.2))
        ((t₀, z₀), (s : ℂ)) :=
      (analyticAt_snd.mul (analyticAt_fst.comp analyticAt_fst)).prod
        (analyticAt_snd.mul (analyticAt_snd.comp analyticAt_fst))
    have he1 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦
        fderiv ℂ Q (q.2 * q.1.1, q.2 * q.1.2) (1, 0)) ((t₀, z₀), (s : ℂ)) :=
      ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp_of_eq
        (hQ_an.fderiv.comp_of_eq harg_an rfl) rfl
    have he2 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦
        fderiv ℂ Q (q.2 * q.1.1, q.2 * q.1.2) (0, 1)) ((t₀, z₀), (s : ℂ)) :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp_of_eq
        (hQ_an.fderiv.comp_of_eq harg_an rfl) rfl
    have hnum_an : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦
        q.1.1 * (fderiv ℂ Q (q.2 * q.1.1, q.2 * q.1.2) (1, 0)) +
          q.1.2 * (fderiv ℂ Q (q.2 * q.1.1, q.2 * q.1.2) (0, 1))) ((t₀, z₀), (s : ℂ)) :=
      ((analyticAt_fst.comp analyticAt_fst).mul he1).add
        ((analyticAt_snd.comp analyticAt_fst).mul he2)
    exact hnum_an.div (hQ_an.comp_of_eq harg_an rfl) (dslope_ne_zero_of_isSchlicht hf hst hsz)
  let g : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hg_int : Integrable g volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hI_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ ∫ u : ℝ, g u • F (p, φ u)) (t₀, z₀) :=
    TauCeti.analyticAt_integral_smul hK hφ hφK hF_an hg_int
  refine hI_an.congr ?_
  have hmem : Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 ∈ 𝓝 (t₀, z₀) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨ht₀, hz₀⟩
  filter_upwards [hmem] with p _
  rw [grunskyLog, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hind : (∫ u : ℝ, g u • F (p, φ u)) = ∫ u in Set.Icc (0 : ℝ) 1, F (p, φ u) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1
    ext u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, hu]
  rw [hind]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
  have hφu : φ u = (u : ℂ) := by simp only [φ, min_eq_right hu.2, max_eq_right hu.1]
  have hdecomp : (p.1, p.2) = p.1 • ((1 : ℂ), (0 : ℂ)) + p.2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  have hlin : fderiv ℂ Q ((u : ℂ) * p.1, (u : ℂ) * p.2) (p.1, p.2) =
      p.1 * fderiv ℂ Q ((u : ℂ) * p.1, (u : ℂ) * p.2) (1, 0) +
        p.2 * fderiv ℂ Q ((u : ℂ) * p.1, (u : ℂ) * p.2) (0, 1) := by
    conv_lhs => rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [F, hφu, ← hlin, Q]

/-- Exponential identity on `Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1`:
`Complex.exp (grunskyLog f t z) = dslope f z t`. -/
theorem exp_grunskyLog_eq_dslope {f : ℂ → ℂ} (hf : IsSchlicht f)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.exp (grunskyLog f t z) = dslope f z t := by
  let Q : ℂ × ℂ → ℂ := fun p ↦ dslope f p.2 p.1
  let M : ℝ := max ‖t‖ ‖z‖
  have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg t)
  have hM1 : M < 1 := max_lt (mem_ball_zero_iff.mp ht) (mem_ball_zero_iff.mp hz)
  let R : ℝ := if M = 0 then 2 else (1 + M⁻¹) / 2
  have hR1 : 1 < R := by
    dsimp [R]
    split_ifs with h0
    · norm_num
    · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm h0)
      have : 1 < M⁻¹ := (one_lt_inv₀ hMpos).mpr hM1
      linarith
  have hmemU : ∀ u ∈ Metric.ball (0 : ℝ) R,
      ((u : ℂ) * t, (u : ℂ) * z) ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 := by
    intro u hu
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hu
    have hRM : |u| * M < 1 := by
      dsimp [R] at hu
      split_ifs at hu with h0
      · simp [h0]
      · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm h0)
        have hlt : ((1 + M⁻¹) / 2) * M < 1 := by
          calc ((1 + M⁻¹) / 2) * M = (M + 1) / 2 := by field_simp [hMpos.ne']
            _ < 1 := by linarith
        exact (mul_le_mul_of_nonneg_right hu.le hM0).trans_lt hlt
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg u)).trans_lt hRM
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg u)).trans_lt hRM
  let g : ℝ → ℂ := fun u ↦ fderiv ℂ Q ((u : ℂ) * t, (u : ℂ) * z) (t, z) /
    Q ((u : ℂ) * t, (u : ℂ) * z)
  have hg_cont : ContinuousOn g (Metric.ball 0 R) := by
    refine ContinuousOn.div ?_ ?_ (fun u hu ↦
      dslope_ne_zero_of_isSchlicht hf (hmemU u hu).1 (hmemU u hu).2)
    · refine ContinuousOn.clm_apply ?_ continuousOn_const
      have hfderiv_cont : ContinuousOn (fderiv ℂ Q)
          (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
        fun p hp ↦ (analyticAt_dslope_prod hf hp.1 hp.2).fderiv.continuousAt.continuousWithinAt
      exact hfderiv_cont.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun u hu ↦ hmemU u hu)
    · have hQ_cont : ContinuousOn Q (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
        fun p hp ↦ (analyticAt_dslope_prod hf hp.1 hp.2).continuousAt.continuousWithinAt
      exact hQ_cont.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun u hu ↦ hmemU u hu)
  let k : ℝ → ℂ := fun u ↦ Q ((u : ℂ) * t, (u : ℂ) * z) * Complex.exp (-(∫ s in (0 : ℝ)..u, g s))
  have hk_deriv : ∀ u ∈ Metric.ball (0 : ℝ) R, HasDerivAt k 0 u := by
    intro u hu
    have hQ_an : AnalyticAt ℂ Q ((u : ℂ) * t, (u : ℂ) * z) :=
      analyticAt_dslope_prod hf (hmemU u hu).1 (hmemU u hu).2
    have harg : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) * t, (x : ℂ) * z)) (t, z) u := by
      have hsm := (hasDerivAt_id u).smul_const (t, z)
      rw [one_smul] at hsm
      convert hsm using 1
      funext x
      simp [Complex.real_smul]
    have hQr0 : HasDerivAt (Q ∘ fun x : ℝ ↦ ((x : ℂ) * t, (x : ℂ) * z))
        ((fderiv ℂ Q ((u : ℂ) * t, (u : ℂ) * z)).restrictScalars ℝ (t, z)) u :=
      (hQ_an.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u harg
    have hQr : HasDerivAt (fun x : ℝ ↦ Q ((x : ℂ) * t, (x : ℂ) * z))
        (fderiv ℂ Q ((u : ℂ) * t, (u : ℂ) * z) (t, z)) u := hQr0
    have hI_int : IntervalIntegrable g volume 0 u := by
      have hseg : Set.uIcc 0 u ⊆ Metric.ball (0 : ℝ) R := by
        intro x hx
        rw [mem_ball_zero_iff, Real.norm_eq_abs]
        have hxu : |x| ≤ |u| := by
          rcases Set.mem_uIcc.mp hx with ⟨h0x, hxu⟩ | ⟨hux, hx0⟩
          · rw [abs_of_nonneg h0x, abs_of_nonneg (h0x.trans hxu)]; exact hxu
          · rw [abs_of_nonpos hx0, abs_of_nonpos (hux.trans hx0)]; exact neg_le_neg hux
        exact hxu.trans_lt (by simpa [Real.norm_eq_abs] using hu)
      exact (hg_cont.mono hseg).intervalIntegrable
    have hg_at : ContinuousAt g u := hg_cont.continuousAt (isOpen_ball.mem_nhds hu)
    have hInt : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (g u) u :=
      intervalIntegral.integral_hasDerivAt_right hI_int
        (hg_cont.stronglyMeasurableAtFilter isOpen_ball u hu) hg_at
    have hne : Q ((u : ℂ) * t, (u : ℂ) * z) ≠ 0 :=
      dslope_ne_zero_of_isSchlicht hf (hmemU u hu).1 (hmemU u hu).2
    convert hQr.fun_mul hInt.neg.cexp using 1
    dsimp [g]
    field_simp [hne]
    ring
  have h0U : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := mem_ball_self (zero_lt_one.trans hR1)
  have h1U : (1 : ℝ) ∈ Metric.ball (0 : ℝ) R := by simpa [mem_ball_zero_iff] using hR1
  have hk1 : k 1 = k 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun u hu ↦ (hk_deriv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hk_deriv u hu).deriv) h1U h0U
  have hk0_eq : k 0 = 1 := by
    simp [k, Q, dslope_same, hf.deriv_zero]
  have hL1 : grunskyLog f t z = ∫ s in (0 : ℝ)..1, g s := rfl
  rw [hk0_eq] at hk1
  have hmul1 : Q (t, z) * Complex.exp (-grunskyLog f t z) = 1 := by
    simpa [k, hL1] using hk1
  rw [← one_mul (Complex.exp (grunskyLog f t z)), ← hmul1, mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, mul_one]

/-- Directional derivative of `Complex.grunskyLog f · z` on `Metric.ball 0 1`. -/
theorem hasDerivAt_grunskyLog {f : ℂ → ℂ} (hf : IsSchlicht f)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun u ↦ grunskyLog f u z)
      (deriv (fun u ↦ dslope f z u) t / dslope f z t) t := by
  have hL_an : AnalyticAt ℂ (fun u ↦ grunskyLog f u z) t :=
    (analyticOnNhd_grunskyLog hf (t, z) ⟨ht, hz⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  have hL_deriv := hL_an.differentiableAt.hasDerivAt
  have hexp_ev : (fun u ↦ Complex.exp (grunskyLog f u z)) =ᶠ[𝓝 t] fun u ↦ dslope f z u := by
    filter_upwards [isOpen_ball.mem_nhds ht] with u hu
    exact exp_grunskyLog_eq_dslope hf hu hz
  have hd_eq : deriv (fun u ↦ Complex.exp (grunskyLog f u z)) t = deriv (fun u ↦ dslope f z u) t :=
    hexp_ev.deriv_eq
  have hexp_deriv : HasDerivAt (fun u ↦ Complex.exp (grunskyLog f u z))
      (Complex.exp (grunskyLog f t z) * deriv (fun u ↦ grunskyLog f u z) t) t := by
    simpa [mul_comm] using hL_deriv.cexp
  rw [exp_grunskyLog_eq_dslope hf ht hz] at hexp_deriv
  have hne : dslope f z t ≠ 0 := dslope_ne_zero_of_isSchlicht hf ht hz
  have hderiv_val : deriv (fun u ↦ grunskyLog f u z) t =
      deriv (fun u ↦ dslope f z u) t / dslope f z t := by
    have h1 := hexp_deriv.deriv.symm.trans hd_eq
    exact (eq_div_iff hne).mpr (by rw [mul_comm, h1])
  rwa [← hderiv_val]

/-! ### Grunsky coefficients, bivariate Taylor series, and symmetry -/

/-- The $(p, q)$-th Grunsky coefficient $\omega_{p, q}(f)$ of $f \in \mathcal{S}$, defined as
$\frac{1}{p!\,q!} \partial_t^p \partial_z^q L_f(0, 0)$. -/
noncomputable def grunskyCoeff (f : ℂ → ℂ) (p q : ℕ) : ℂ :=
  ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
    iteratedDeriv p (fun t ↦ iteratedDeriv q (grunskyLog f t) 0) 0

/-- Definitional formula for `Complex.grunskyCoeff`. -/
theorem grunskyCoeff_def (f : ℂ → ℂ) (p q : ℕ) :
    grunskyCoeff f p q =
      ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
        iteratedDeriv p (fun t ↦ iteratedDeriv q (grunskyLog f t) 0) 0 := by
  rfl

/-- For every `f : ℂ → ℂ`, `grunskyCoeff f 0 0 = 0`. -/
@[simp, grind =]
theorem grunskyCoeff_zero_zero (f : ℂ → ℂ) : grunskyCoeff f 0 0 = 0 := by
  simp [grunskyCoeff]

/-- For `IsSchlicht f`, `grunskyCoeff f 1 0 = iteratedDeriv 2 f 0 / 2`
(i.e. $\omega_{1, 0} = a_2$). -/
theorem grunskyCoeff_one_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    grunskyCoeff f 1 0 = iteratedDeriv 2 f 0 / 2 := by
  rw [grunskyCoeff_def]
  simp only [Nat.factorial_one, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, iteratedDeriv_one]
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [(hasDerivAt_grunskyLog hf h0 h0).deriv, dslope_same, hf.deriv_zero, div_one]
  have hf_an : AnalyticAt ℂ f 0 := (hf.differentiableOn.analyticOnNhd isOpen_ball) 0 h0
  obtain ⟨Ff, hFf, hEf⟩ := hf_an.exists_eq_sum_add_pow_mul 3
  have hd_ds : dslope f 0 = fun u ↦ 1 + (iteratedDeriv 2 f 0 / 2) * u + u ^ 2 * Ff u := by
    ext u
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [dslope_same, hf.deriv_zero]
    · have he := hEf u
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
        iteratedDeriv_one, hf.map_zero, hf.deriv_zero, Nat.factorial_zero, Nat.factorial_one,
        Nat.factorial_two, pow_zero, Nat.cast_one, div_one, pow_one, smul_eq_mul,
        Nat.cast_ofNat] at he
      rw [dslope_of_ne _ hu0, slope_def_field, hf.map_zero, sub_zero, sub_zero, he]
      field_simp [hu0]; ring
  rw [hd_ds]
  have hderiv : HasDerivAt (fun u ↦ 1 + (iteratedDeriv 2 f 0 / 2) * u + u ^ 2 * Ff u)
      (iteratedDeriv 2 f 0 / 2) 0 := by
    have h1 : HasDerivAt (fun u : ℂ ↦ 1 + (iteratedDeriv 2 f 0 / 2) * u)
        (iteratedDeriv 2 f 0 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (iteratedDeriv 2 f 0 / 2)).const_add 1
    have h2 : HasDerivAt (fun u : ℂ ↦ u ^ 2 * Ff u) 0 0 := by
      have hsq : HasDerivAt (fun u : ℂ ↦ u ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℂ))
      simpa using hsq.fun_mul hFf.differentiableAt.hasDerivAt
    simpa using h1.fun_add h2
  exact hderiv.deriv

private lemma eq_ofScalars_coeff_of_ball {g : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 r))
    (hs : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ z ^ n * a n) (g z)) :
    ∀ n : ℕ, a n = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0 := by
  let rnn : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : 0 < (rnn : ℝ≥0∞) := ENNReal.coe_pos.mpr hr
  have hrad : (rnn : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρr : (ρ : ℝ) < r := ENNReal.coe_lt_coe.mp hρ
    have hz : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (NNReal.coe_nonneg ρ)]; exact hρr
    have hlim : Tendsto (fun n : ℕ ↦ ‖((ρ : ℝ) : ℂ) ^ n * a n‖) atTop (𝓝 0) := by
      simpa using (hs _ hz).summable.tendsto_atTop_zero.norm
    have hlim' : Tendsto (fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ a n‖ * (ρ : ℝ) ^ n)
        atTop (𝓝 0) := by
      refine hlim.congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Complex.norm_of_nonneg (NNReal.coe_nonneg ρ), mul_comm]
    exact FormalMultilinearSeries.le_radius_of_tendsto _ hlim'
  have hfp : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ a) 0 (rnn : ℝ≥0∞) :=
    { r_le := hrad
      r_pos := hr'
      hasSum := fun {y} hy ↦ by
        rw [Metric.eball_coe] at hy
        change y ∈ Metric.ball (0 : ℂ) r at hy
        simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm, zero_add] using
          hs y hy }
  have h_an : AnalyticAt ℂ g 0 := hg 0 (mem_ball_self hr)
  have heq := hfp.hasFPowerSeriesAt.eq_formalMultilinearSeries h_an.hasFPowerSeriesAt
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at heq
  intro n
  have hn := congrFun heq n
  simpa [div_eq_inv_mul] using hn

/-- Unconditional bivariate Taylor expansion of `Complex.grunskyLog` on
`Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_grunskyLog {f : ℂ → ℂ} (hf : IsSchlicht f)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun α : ℕ × ℕ ↦ grunskyCoeff f α.1 α.2 * t ^ α.1 * z ^ α.2) (grunskyLog f t z) := by
  let M : ℝ := max ‖t‖ ‖z‖
  have hM1 : M < 1 := max_lt (mem_ball_zero_iff.mp ht) (mem_ball_zero_iff.mp hz)
  let R : ℝ := (M + 1) / 2
  have hMR : M < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 < R := (le_max_of_le_left (norm_nonneg t)).trans_lt hMR
  let Rnn : ℝ≥0 := ⟨R, hR0.le⟩
  let L2 : (Fin 2 → ℂ) → ℂ := fun w ↦ grunskyLog f (w 0) (w 1)
  have hpi_sub : ∀ w ∈ Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R),
      (w 0, w 1) ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 := fun w hw ↦
    ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hw 0 trivial)).trans_lt hR1),
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hw 1 trivial)).trans_lt hR1)⟩
  have hL2_cont : ContinuousOn L2 (Set.univ.pi fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R) := by
    intro w hw
    have han := analyticOnNhd_grunskyLog hf (w 0, w 1) (hpi_sub w hw)
    have hcomp : ContinuousAt (fun x : Fin 2 → ℂ ↦ (x 0, x 1)) w :=
      (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
    exact (han.continuousAt.comp_of_eq hcomp rfl).continuousWithinAt
  have hL2_diff : ∀ w ∈ Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R),
      ∀ i : Fin 2, w i ∈ Metric.ball (0 : ℂ) R →
        DifferentiableAt ℂ (fun x ↦ L2 (Function.update w i x)) (w i) := by
    intro w hw i hi
    fin_cases i
    · have han := analyticOnNhd_grunskyLog hf (w 0, w 1) (hpi_sub w hw)
      have harg : AnalyticAt ℂ (fun x : ℂ ↦ (x, w 1)) (w 0) :=
        analyticAt_id.prod analyticAt_const
      exact ((han.comp_of_eq harg rfl).congr (Eventually.of_forall fun x ↦ by
        simp [L2, Function.update])).differentiableAt
    · have han := analyticOnNhd_grunskyLog hf (w 0, w 1) (hpi_sub w hw)
      have harg : AnalyticAt ℂ (fun x : ℂ ↦ (w 0, x)) (w 1) :=
        analyticAt_const.prod analyticAt_id
      exact ((han.comp_of_eq harg rfl).congr (Eventually.of_forall fun x ↦ by
        simp [L2, Function.update])).differentiableAt
  let C : (Fin 2 → ℕ) → ℂ := fun α ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2 •
    ∯ z in T((fun _ : Fin 2 ↦ (0 : ℂ)), (fun _ ↦ R)),
      (∏ i, (z i - 0) ^ (α i + 1))⁻¹ • L2 z
  have hs_torus : ∀ u v : ℂ, ‖u‖ < R → ‖v‖ < R →
      HasSum (fun α : Fin 2 → ℕ ↦ (u ^ α 0 * v ^ α 1) * C α) (grunskyLog f u v) := by
    intro u v hu hv
    have hs := ContinuousOn.hasSum_torusIntegral_cauchyCoeff hL2_cont hL2_diff
      (w := ![u, v]) (fun i ↦ by fin_cases i <;> simpa using ‹_›)
    have heq : L2 ((fun _ ↦ (0 : ℂ)) + ![u, v]) = grunskyLog f u v := by
      dsimp only [L2]
      simp [zero_add]
    rw [heq] at hs
    refine hs.congr_fun fun α ↦ ?_
    rw [Fin.prod_univ_two, smul_eq_mul]
    simp [C, mul_assoc]
  have hbd : ∃ B : ℝ, ∀ α : Fin 2 → ℕ, ‖C α‖ ≤ B * (R⁻¹ ^ α 0 * R⁻¹ ^ α 1) := by
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) R) :=
      isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hL2_cont
    refine ⟨B, fun α ↦ ?_⟩
    have hle := TauCeti.norm_torusIntegral_cauchyCoeff_le (E := ℂ) (n := 2)
      (c := fun _ : Fin 2 ↦ (0 : ℂ)) (R := fun _ ↦ R) (f := L2) (fun _ ↦ hR0)
      (fun z hz ↦ hB z fun i _ ↦ sphere_subset_closedBall (hz i trivial)) α
    have hle' : ‖C α‖ ≤ B * ((R ^ α 1)⁻¹ * (R ^ α 0)⁻¹) := by
      simpa [C, Fin.prod_univ_two] using hle
    exact hle'.trans_eq (by simp only [inv_pow]; ring)
  obtain ⟨B, hB⟩ := hbd
  let e : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
    { toFun := fun pq ↦ ![pq.1, pq.2]
      invFun := fun α ↦ (α 0, α 1)
      left_inv := fun ⟨p, q⟩ ↦ rfl
      right_inv := fun α ↦ by ext i; fin_cases i <;> rfl }
  have he0 : ∀ p q : ℕ, e (p, q) 0 = p := fun _ _ ↦ rfl
  have he1 : ∀ p q : ℕ, e (p, q) 1 = q := fun _ _ ↦ rfl
  have hs_abs : ∀ u v : ℂ, ‖u‖ < R → ‖v‖ < R →
      Summable (fun pq : ℕ × ℕ ↦ ‖(u ^ pq.1 * v ^ pq.2) * C (e pq)‖) := by
    intro u v hu hv
    have hs1 : Summable (fun p : ℕ ↦ (‖u‖ / R) ^ p) :=
      summable_geometric_of_lt_one (by positivity) ((div_lt_one hR0).mpr hu)
    have hs2 : Summable (fun q : ℕ ↦ (‖v‖ / R) ^ q) :=
      summable_geometric_of_lt_one (by positivity) ((div_lt_one hR0).mpr hv)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun pq ↦ ?_)
      ((hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
        (max B 0))
    have hCp := hB (e pq)
    rw [he0 pq.1 pq.2, he1 pq.1 pq.2] at hCp
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖u‖ ^ pq.1 * ‖v‖ ^ pq.2 * ‖C (e pq)‖
        ≤ ‖u‖ ^ pq.1 * ‖v‖ ^ pq.2 * (B * (R⁻¹ ^ pq.1 * R⁻¹ ^ pq.2)) := by gcongr
      _ ≤ ‖u‖ ^ pq.1 * ‖v‖ ^ pq.2 * (max B 0 * (R⁻¹ ^ pq.1 * R⁻¹ ^ pq.2)) := by
          gcongr; exact le_max_left _ _
      _ = max B 0 * ((‖u‖ / R) ^ pq.1 * (‖v‖ / R) ^ pq.2) := by
          simp only [div_pow, inv_pow]; ring
  have hs_pq : ∀ u v : ℂ, ‖u‖ < R → ‖v‖ < R →
      HasSum (fun pq : ℕ × ℕ ↦ (u ^ pq.1 * v ^ pq.2) * C (e pq)) (grunskyLog f u v) := by
    intro u v hu hv
    exact (e.hasSum_iff.mpr (hs_torus u v hu hv)).congr_fun fun pq ↦ rfl
  have hrow_abs : ∀ u : ℂ, ‖u‖ < R → ∀ q : ℕ, Summable (fun p : ℕ ↦ ‖u ^ p * C (e (p, q))‖) := by
    intro u hu q
    have hs1 : Summable (fun p : ℕ ↦ (‖u‖ / R) ^ p) :=
      summable_geometric_of_lt_one (by positivity) ((div_lt_one hR0).mpr hu)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hs1.mul_left (max B 0 * R⁻¹ ^ q))
    have hCp := hB (e (p, q))
    rw [he0 p q, he1 p q] at hCp
    rw [norm_mul, norm_pow]
    calc ‖u‖ ^ p * ‖C (e (p, q))‖ ≤ ‖u‖ ^ p * (max B 0 * (R⁻¹ ^ p * R⁻¹ ^ q)) := by
          gcongr; exact hCp.trans (by gcongr; exact le_max_left _ _)
      _ = max B 0 * R⁻¹ ^ q * (‖u‖ / R) ^ p := by simp only [div_pow, inv_pow]; ring
  have hcol_q : ∀ u : ℂ, ‖u‖ < R → ∀ q : ℕ,
      (∑' p : ℕ, u ^ p * C (e (p, q))) =
        ((q.factorial : ℂ)⁻¹) * iteratedDeriv q (grunskyLog f u) 0 := by
    intro u hu q
    have h_outer : ∀ v ∈ Metric.ball (0 : ℂ) R,
        HasSum (fun n : ℕ ↦ v ^ n * (∑' p : ℕ, u ^ p * C (e (p, n)))) (grunskyLog f u v) := by
      intro v hv
      have hvR : ‖v‖ < R := mem_ball_zero_iff.mp hv
      have hs := hs_pq u v hu hvR
      have hs_sw : HasSum (fun qn : ℕ × ℕ ↦ v ^ qn.1 * (u ^ qn.2 * C (e (qn.2, qn.1))))
          (grunskyLog f u v) :=
        ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs).congr_fun fun ⟨q', p'⟩ ↦ by
          change v ^ q' * (u ^ p' * C (e (p', q'))) = u ^ p' * v ^ q' * C (e (p', q'))
          ring
      refine hs_sw.prod_fiberwise fun n ↦ ?_
      exact (hrow_abs u hu n).of_norm.hasSum.mul_left (v ^ n)
    have h_an : AnalyticOnNhd ℂ (grunskyLog f u) (Metric.ball 0 R) := by
      intro v hv
      have han := analyticOnNhd_grunskyLog hf (u, v)
        ⟨mem_ball_zero_iff.mpr (hu.trans hR1),
          mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hv).trans hR1)⟩
      exact han.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    exact eq_ofScalars_coeff_of_ball hR0 h_an h_outer q
  have hC_eq : ∀ p q : ℕ, C (e (p, q)) = grunskyCoeff f p q := by
    intro p q
    have h_an_t : AnalyticOnNhd ℂ
        (fun u ↦ ((q.factorial : ℂ)⁻¹) * iteratedDeriv q (grunskyLog f u) 0)
        (Metric.ball 0 R) := by
      intro u hu
      have h_sum_an : AnalyticAt ℂ (fun w ↦ (∑' p' : ℕ, w ^ p' * C (e (p', q)))) u := by
        have hfp : HasFPowerSeriesOnBall (fun w ↦ ∑' p' : ℕ, w ^ p' * C (e (p', q)))
            (FormalMultilinearSeries.ofScalars ℂ fun p' ↦ C (e (p', q))) 0 (Rnn : ℝ≥0∞) :=
          { r_le := ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ by
              have hρr : (ρ : ℝ) < R := ENNReal.coe_lt_coe.mp hρ
              have hlim : Tendsto (fun p' ↦ ‖((ρ : ℝ) : ℂ) ^ p' * C (e (p', q))‖)
                  atTop (𝓝 0) := by
                simpa using (hrow_abs ρ (by
                  simpa [Complex.norm_of_nonneg (NNReal.coe_nonneg ρ)] using hρr) q
                  ).tendsto_atTop_zero
              refine FormalMultilinearSeries.le_radius_of_tendsto _ (hlim.congr fun p' ↦ ?_)
              rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
                Complex.norm_of_nonneg (NNReal.coe_nonneg ρ), mul_comm]
            r_pos := ENNReal.coe_pos.mpr hR0
            hasSum := fun {w} hw ↦ by
              rw [Metric.eball_coe] at hw
              change w ∈ Metric.ball (0 : ℂ) R at hw
              simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm,
                zero_add] using (hrow_abs w (mem_ball_zero_iff.mp hw) q).of_norm.hasSum }
        exact hfp.analyticAt_of_mem (by
          rw [Metric.eball_coe]
          exact hu)
      exact h_sum_an.congr (by
        filter_upwards [isOpen_ball.mem_nhds hu] with w hw
        exact hcol_q w (mem_ball_zero_iff.mp hw) q)
    have heq := eq_ofScalars_coeff_of_ball hR0 h_an_t (fun u hu ↦ by
      rw [← hcol_q u (mem_ball_zero_iff.mp hu) q]
      exact (hrow_abs u (mem_ball_zero_iff.mp hu) q).of_norm.hasSum) p
    rw [heq, iteratedDeriv_const_mul_field, ← mul_assoc, grunskyCoeff_def]
    congr 1
    push_cast
    ring
  have htR : ‖t‖ < R := (le_max_left _ _).trans_lt hMR
  have hzR : ‖z‖ < R := (le_max_right _ _).trans_lt hMR
  exact (hs_pq t z htR hzR).congr_fun fun α ↦ by rw [hC_eq α.1 α.2]; ring

private lemma summable_norm_grunskyCoeff_ball {f : ℂ → ℂ} (hf : IsSchlicht f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun α : ℕ × ℕ ↦ ‖grunskyCoeff f α.1 α.2‖ * r ^ α.1 * r ^ α.2) := by
  let R : ℝ := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 < R := hr0.trans_lt hrR
  have hs := hasSum_grunskyLog hf (t := (R : ℂ)) (z := (R : ℂ))
    (by rw [mem_ball_zero_iff, Complex.norm_of_nonneg hR0.le]; exact hR1)
    (by rw [mem_ball_zero_iff, Complex.norm_of_nonneg hR0.le]; exact hR1)
  obtain ⟨B, hB⟩ := hs.summable.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun α ↦ ?_)
    (((summable_geometric_of_lt_one (div_nonneg hr0 hR0.le) ((div_lt_one hR0).mpr hrR)
      ).mul_of_nonneg
      (summable_geometric_of_lt_one (div_nonneg hr0 hR0.le) ((div_lt_one hR0).mpr hrR))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (max B 0))
  have hmem : ‖grunskyCoeff f α.1 α.2 * (R : ℂ) ^ α.1 * (R : ℂ) ^ α.2‖ ≤ B :=
    hB ⟨α, rfl⟩
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg hR0.le] at hmem
  have hle : ‖grunskyCoeff f α.1 α.2‖ * R ^ α.1 * R ^ α.2 ≤ max B 0 := hmem.trans (le_max_left _ _)
  calc ‖grunskyCoeff f α.1 α.2‖ * r ^ α.1 * r ^ α.2
      = (‖grunskyCoeff f α.1 α.2‖ * R ^ α.1 * R ^ α.2) * ((r / R) ^ α.1 * (r / R) ^ α.2) := by
        simp only [div_pow]; field_simp [hR0.ne']
    _ ≤ max B 0 * ((r / R) ^ α.1 * (r / R) ^ α.2) := by
        gcongr

/-- Row-wise holomorphic power series expansion of `Complex.grunskyLog` in the second variable:
for `z ∈ Metric.ball 0 1`, `((p ! : ℂ)⁻¹ * iteratedDeriv p (fun u ↦ grunskyLog f u z) 0)`
equals `∑' q, grunskyCoeff f p q * z ^ q`. -/
theorem hasSum_grunskyCoeff_row {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (p : ℕ) :
    HasSum (fun q : ℕ ↦ grunskyCoeff f p q * z ^ q)
      ((p.factorial : ℂ)⁻¹ * iteratedDeriv p (fun u ↦ grunskyLog f u z) 0) := by
  let R : ℝ := (‖z‖ + 1) / 2
  have hzR : ‖z‖ < R := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hR1 : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hR0 : 0 < R := (norm_nonneg z).trans_lt hzR
  have hrow_abs : ∀ m : ℕ, Summable (fun q : ℕ ↦ ‖grunskyCoeff f m q * z ^ q‖) := by
    intro m
    have hs := summable_norm_grunskyCoeff_ball hf (r := R) hR0.le hR1
    have hproj := (hs.comp_injective (Prod.mk_right_injective m)).mul_left (R⁻¹ ^ m)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hproj
    rw [norm_mul, norm_pow]
    calc ‖grunskyCoeff f m q‖ * ‖z‖ ^ q
        ≤ ‖grunskyCoeff f m q‖ * R ^ q := by gcongr
      _ = R⁻¹ ^ m * (‖grunskyCoeff f m q‖ * R ^ m * R ^ q) := by
          simp only [inv_pow]; field_simp [hR0.ne']
  have h_outer : ∀ u ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun m : ℕ ↦ u ^ m * (∑' q : ℕ, grunskyCoeff f m q * z ^ q)) (grunskyLog f u z) := by
    intro u hu
    have hu1 : u ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans hR1)
    have hs := hasSum_grunskyLog hf hu1 hz
    have h_sw : HasSum (fun α : ℕ × ℕ ↦ u ^ α.1 * (grunskyCoeff f α.1 α.2 * z ^ α.2))
        (grunskyLog f u z) :=
      hs.congr_fun fun α ↦ by ring
    refine h_sw.prod_fiberwise fun m ↦ ?_
    exact (hrow_abs m).of_norm.hasSum.mul_left (u ^ m)
  have h_an : AnalyticOnNhd ℂ (fun u ↦ grunskyLog f u z) (Metric.ball 0 R) := fun u hu ↦
    (analyticOnNhd_grunskyLog hf (u, z)
      ⟨mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans hR1), hz⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  rw [← eq_ofScalars_coeff_of_ball hR0 h_an h_outer p]
  exact (hrow_abs p).of_norm.hasSum

/-- Symmetry of the Grunsky coefficients: for `IsSchlicht f`,
`grunskyCoeff f p q = grunskyCoeff f q p` for all `p, q : ℕ`. -/
theorem grunskyCoeff_comm {f : ℂ → ℂ} (hf : IsSchlicht f) (p q : ℕ) :
    grunskyCoeff f p q = grunskyCoeff f q p := by
  let R : ℝ := 1 / 2
  have hR0 : 0 < R := by norm_num
  have hR1 : R < 1 := by norm_num
  let Rnn : ℝ≥0 := ⟨R, hR0.le⟩
  have h_outer : ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun q' : ℕ ↦ z ^ q' * grunskyCoeff f p q')
        ((p.factorial : ℂ)⁻¹ * iteratedDeriv p (fun u ↦ grunskyLog f u z) 0) :=
    fun z hz ↦ (hasSum_grunskyCoeff_row hf (mem_ball_zero_iff.mpr
      ((mem_ball_zero_iff.mp hz).trans hR1)) p).congr_fun fun q' ↦ by ring
  have h_outer_sym : ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun q' : ℕ ↦ z ^ q' * grunskyCoeff f q' p)
        ((p.factorial : ℂ)⁻¹ * iteratedDeriv p (fun u ↦ grunskyLog f u z) 0) := by
    intro z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans hR1)
    have h_ev : (fun u ↦ grunskyLog f u z) =ᶠ[𝓝 (0 : ℂ)] fun u ↦ grunskyLog f z u := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with u hu
      exact grunskyLog_comm hf hu hz1
    rw [h_ev.iteratedDeriv_eq p]
    have h_abs_q : ∀ m : ℕ, Summable (fun q' : ℕ ↦ ‖grunskyCoeff f q' m * z ^ q'‖) := by
      intro m
      have hs := summable_norm_grunskyCoeff_ball hf (r := R) hR0.le hR1
      have hz_lt : ‖z‖ < R := mem_ball_zero_iff.mp hz
      have hproj := (hs.comp_injective (Prod.mk_left_injective m)).mul_left (R⁻¹ ^ m)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q' ↦ ?_) hproj
      rw [norm_mul, norm_pow]
      calc ‖grunskyCoeff f q' m‖ * ‖z‖ ^ q' ≤ ‖grunskyCoeff f q' m‖ * R ^ q' := by gcongr
        _ = R⁻¹ ^ m * (‖grunskyCoeff f q' m‖ * R ^ q' * R ^ m) := by
            simp only [inv_pow]; field_simp [hR0.ne']
    have heq : (p.factorial : ℂ)⁻¹ * iteratedDeriv p (fun u ↦ grunskyLog f z u) 0 =
        ∑' q' : ℕ, grunskyCoeff f q' p * z ^ q' := by
      have h_pow : ∀ u ∈ Metric.ball (0 : ℂ) R,
          HasSum (fun m : ℕ ↦ u ^ m * (∑' q' : ℕ, grunskyCoeff f q' m * z ^ q'))
            (grunskyLog f z u) := by
        intro u hu
        have hu1 : u ∈ Metric.ball (0 : ℂ) 1 :=
          mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans hR1)
        have hs := hasSum_grunskyLog hf hz1 hu1
        have h_sw : HasSum (fun α : ℕ × ℕ ↦ u ^ α.1 * (grunskyCoeff f α.2 α.1 * z ^ α.2))
            (grunskyLog f z u) :=
          ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs).congr_fun fun ⟨m, q'⟩ ↦ by
            change u ^ m * (grunskyCoeff f q' m * z ^ q') = grunskyCoeff f q' m * z ^ q' * u ^ m
            ring
        refine h_sw.prod_fiberwise fun m ↦ ?_
        exact (h_abs_q m).of_norm.hasSum.mul_left (u ^ m)
      have h_an : AnalyticOnNhd ℂ (fun u ↦ grunskyLog f z u) (Metric.ball 0 R) := fun u hu ↦
        (analyticOnNhd_grunskyLog hf (z, u)
          ⟨hz1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans hR1)⟩).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl
      exact (eq_ofScalars_coeff_of_ball hR0 h_an h_pow p).symm
    rw [heq]
    exact ((h_abs_q p).of_norm.hasSum).congr_fun fun q' ↦ by ring
  have h_an_p : AnalyticOnNhd ℂ
      (fun z ↦ (p.factorial : ℂ)⁻¹ * iteratedDeriv p (fun u ↦ grunskyLog f u z) 0)
      (Metric.ball 0 R) := by
    intro z hz
    have hfp : HasFPowerSeriesOnBall (fun z' ↦ ∑' q' : ℕ, z' ^ q' * grunskyCoeff f p q')
        (FormalMultilinearSeries.ofScalars ℂ fun q' ↦ grunskyCoeff f p q') 0 (Rnn : ℝ≥0∞) :=
      { r_le := ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ by
          have hρr : (ρ : ℝ) < R := ENNReal.coe_lt_coe.mp hρ
          have hlim : Tendsto (fun q' ↦ ‖((ρ : ℝ) : ℂ) ^ q' * grunskyCoeff f p q'‖)
              atTop (𝓝 0) := by
            simpa using (h_outer ((ρ : ℝ) : ℂ) (by
              rw [mem_ball_zero_iff, Complex.norm_of_nonneg (NNReal.coe_nonneg ρ)]; exact hρr
              )).summable.tendsto_atTop_zero.norm
          refine FormalMultilinearSeries.le_radius_of_tendsto _ (hlim.congr fun q' ↦ ?_)
          rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
            Complex.norm_of_nonneg (NNReal.coe_nonneg ρ), mul_comm]
        r_pos := ENNReal.coe_pos.mpr hR0
        hasSum := fun {w} hw ↦ by
          rw [Metric.eball_coe] at hw
          change w ∈ Metric.ball (0 : ℂ) R at hw
          simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
            (h_outer w hw).summable.hasSum }
    exact (hfp.analyticAt_of_mem (by
      rw [Metric.eball_coe]
      exact hz)).congr (by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact (h_outer w hw).tsum_eq)
  have h1 := eq_ofScalars_coeff_of_ball hR0 h_an_p h_outer q
  have h2 := eq_ofScalars_coeff_of_ball hR0 h_an_p h_outer_sym q
  exact h1.trans h2.symm

end Complex
