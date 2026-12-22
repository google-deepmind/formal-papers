/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Deformed Marchenko–Pastur Law and Boundary Stieltjes Inversion

This module develops two foundational components of random matrix spectral theory:

1. **Complex atom recovery and boundary CDF differentiability**:
   - `MeasureTheory.tendsto_neg_I_mul_resolventTransform_nhdsGT` and
     `MeasureTheory.tendsto_I_mul_resolventTransform_nhdsGT`: vertical boundary limit
     `-i y m_μ(a + i y) → μ({a})` as `y → 0⁺` for any finite Borel measure `μ` on `ℝ`.
   - `ProbabilityTheory.measureReal_singleton_eq_zero_of_tendsto_im_resolventTransform` and
     `ProbabilityTheory.hasDerivAt_cdf_of_tendsto_im_resolventTransform`: when `Im m_μ(z) → ℓ` as
     `z → x₀` in `ℂ⁺`, `μ({x₀}) = 0` and the cumulative distribution function `cdf μ` is
     differentiable at `x₀` with derivative `π⁻¹ ℓ`.

2. **Pastur–Silverstein–Bai deformed Marchenko–Pastur law**:
   For arbitrary Borel probability measures `A, B` on `ℝ` (with no moment or compact-support
   assumptions) and aspect ratio `γ ≥ 0`, the Pastur–Silverstein–Bai master equation
   `m(z) = m_B(z - γ ∫ u / (1 + u m(z)) dA(u))` (`Im z > 0`, `Im m(z) > 0`) admits a unique
   holomorphic solution `ProbabilityTheory.deformedMarchenkoPasturStieltjes γ A B` on `ℂ⁺` obeying
   `-i y m(i y) → 1` as `y → ∞`, realized as the resolvent transform of a unique probability
   measure `ProbabilityTheory.deformedMarchenkoPasturMeasure γ A B`.

## Main declarations

- `MeasureTheory.tendsto_neg_I_mul_resolventTransform_nhdsGT`,
  `MeasureTheory.tendsto_I_mul_resolventTransform_nhdsGT`: complex vertical atom recovery.
- `ProbabilityTheory.measureReal_singleton_eq_zero_of_tendsto_im_resolventTransform`,
  `ProbabilityTheory.hasDerivAt_cdf_of_tendsto_im_resolventTransform`: Silverstein–Choi boundary
  differentiability of `cdf μ`.
- `ProbabilityTheory.deformedMarchenkoPasturStieltjes`: unique upper-half-plane fixed point,
  holomorphicity (`differentiableOn_deformedMarchenkoPasturStieltjes`), and vertical asymptotic
  (`tendsto_neg_I_mul_deformedMarchenkoPasturStieltjes_atTop`).
- `ProbabilityTheory.deformedMarchenkoPasturMeasure`: deformed Marchenko–Pastur probability law,
  resolvent characterization (`resolventTransform_deformedMarchenkoPasturMeasure_eq`,
  `eq_deformedMarchenkoPasturMeasure_of_fixedPoint`), and specializations
  (`deformedMarchenkoPasturMeasure_zero_left`, `deformedMarchenkoPasturMeasure_dirac_zero_left`,
  `deformedMarchenkoPasturMeasure_dirac_zero_right`).

## References

* Haoran Li, *Analysis of The Limiting Spectral Distribution of Large Random Matrices of The
  Marčenko-Pastur Type*, arXiv:2408.10068 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace MeasureTheory

private theorem tendsto_neg_I_mul_resolvent_indicator (a x : ℝ) :
    Tendsto (fun y : ℝ ↦ -I * (y : ℂ) * resolvent (R := ℝ) ((a : ℂ) + (y : ℂ) * I) x)
      (𝓝[>] 0) (𝓝 (Set.indicator {a} (fun _ : ℝ ↦ (1 : ℂ)) x)) := by
  by_cases hx : x = a
  · subst x
    rw [Set.indicator_of_mem (Set.mem_singleton a)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    have hne : -((y : ℂ) * I) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hy0 I_ne_zero)
    rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
    have hsub : (a : ℂ) - ((a : ℂ) + (y : ℂ) * I) = -((y : ℂ) * I) := by ring
    rw [hsub, show -I * (y : ℂ) = -((y : ℂ) * I) by ring]
    exact (mul_inv_cancel₀ hne).symm
  · rw [Set.indicator_of_notMem (by simpa using hx)]
    have hden : (x : ℂ) - ((a : ℂ) + ((0 : ℝ) : ℂ) * I) ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx)
    have hy_tend : Tendsto (fun y : ℝ ↦ (y : ℂ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hinv : Tendsto (fun y : ℝ ↦ ((x : ℂ) - ((a : ℂ) + (y : ℂ) * I))⁻¹) (𝓝[>] 0)
        (𝓝 (((x : ℂ) - ((a : ℂ) + ((0 : ℝ) : ℂ) * I))⁻¹)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.add (hy_tend.mul tendsto_const_nhds))).inv₀ hden
    have hprod := ((tendsto_const_nhds (x := -I)).mul hy_tend).mul hinv
    simpa [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap] using hprod

/-- **Complex vertical atom recovery for the resolvent transform**: for any finite Borel measure
`μ` on `ℝ` and `a ∈ ℝ`, `-i y m_μ(a + i y) → μ({a})` as `y → 0⁺`. -/
theorem tendsto_neg_I_mul_resolventTransform_nhdsGT {μ : Measure ℝ} [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto
      (fun y : ℝ ↦ -Complex.I * (y : ℂ) * resolventTransform μ ((a : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 ((μ.real {a} : ℝ) : ℂ)) := by
  have hlim : Tendsto
      (fun y : ℝ ↦ ∫ x : ℝ, -I * (y : ℂ) * resolvent (R := ℝ) ((a : ℂ) + (y : ℂ) * I) x ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, Set.indicator {a} (fun _ : ℝ ↦ (1 : ℂ)) x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) (ae_of_all _ (tendsto_neg_I_mul_resolvent_indicator a))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have him : ((a : ℂ) + (y : ℂ) * I).im ≠ 0 := by simpa using ne_of_gt (show 0 < y from hy)
      exact (continuous_const.mul (Complex.continuous_resolvent_real him)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_pos : 0 < y := hy
      have him : ((a : ℂ) + (y : ℂ) * I).im = y := by simp
      refine ae_of_all _ fun x ↦ ?_
      rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy_pos]
      have hres := Complex.norm_resolvent_real_le ((a : ℂ) + (y : ℂ) * I) x
        (by rw [him]; positivity)
      rw [him, abs_of_pos hy_pos] at hres
      exact (mul_le_mul_of_nonneg_left hres hy_pos.le).trans_eq (mul_inv_cancel₀ hy_pos.ne')
  rw [integral_indicator_const (1 : ℂ) (measurableSet_singleton a), Complex.real_smul, mul_one]
    at hlim
  exact hlim.congr fun y ↦ by rw [resolventTransform_apply, ← integral_const_mul]

/-- **Signed complex vertical atom recovery**: for any finite Borel measure `μ` on `ℝ` and `a ∈ ℝ`,
`i y m_μ(a + i y) → -μ({a})` as `y → 0⁺`. -/
theorem tendsto_I_mul_resolventTransform_nhdsGT {μ : Measure ℝ} [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto
      (fun y : ℝ ↦ Complex.I * (y : ℂ) * resolventTransform μ ((a : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (-((μ.real {a} : ℝ) : ℂ))) := by
  exact (tendsto_neg_I_mul_resolventTransform_nhdsGT (μ := μ) a).neg.congr fun y ↦ by ring

end MeasureTheory

namespace ProbabilityTheory

private theorem notMem_image_support_of_im_ne_zero {μ : Measure ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    z ∉ algebraMap ℝ ℂ '' μ.support := by
  rintro ⟨x, -, hx⟩
  exact hz (by simpa [Complex.coe_algebraMap] using (congrArg Complex.im hx).symm)

private theorem continuous_im_resolventTransform_line (μ : Measure ℝ) [IsFiniteMeasure μ]
    {η : ℝ} (hη : 0 < η) :
    Continuous (fun ξ : ℝ ↦ (resolventTransform μ ((ξ : ℂ) + (η : ℂ) * I)).im) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  have him : ((ξ : ℂ) + (η : ℂ) * I).im ≠ 0 := by simpa using hη.ne'
  have hd := MeasureTheory.hasDerivAt_resolventTransform (μ := μ) ((ξ : ℂ) + (η : ℂ) * I)
    (notMem_image_support_of_im_ne_zero him)
  have hg : Continuous (fun u : ℝ ↦ (u : ℂ) + (η : ℂ) * I) :=
    Complex.continuous_ofReal.add continuous_const
  exact Complex.continuous_im.continuousAt.comp (hd.continuousAt.comp (x := ξ) hg.continuousAt)

/-- If `(resolventTransform μ z).im` converges to a finite limit as `z → x₀` within the upper
half-plane, then `μ` assigns zero mass to the singleton `{x₀}`. -/
theorem measureReal_singleton_eq_zero_of_tendsto_im_resolventTransform {μ : Measure ℝ}
    [IsFiniteMeasure μ] {x₀ ℓ : ℝ}
    (hlim : Tendsto (fun z : ℂ ↦ (resolventTransform μ z).im)
      (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)) (𝓝 ℓ)) :
    μ.real {x₀} = 0 := by
  have hz_tend : Tendsto (fun η : ℝ ↦ (x₀ : ℂ) + (η : ℂ) * I) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun η : ℝ ↦ (x₀ : ℂ) + (η : ℂ) * I) (𝓝 0)
          (𝓝 ((x₀ : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
        tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.mul
          tendsto_const_nhds)
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      simpa using (show 0 < η from hη)
  have hη_id : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hmul := hη_id.mul (hlim.comp hz_tend)
  rw [zero_mul] at hmul
  exact tendsto_nhds_unique (MeasureTheory.tendsto_mul_im_resolventTransform (μ := μ) x₀) hmul

private theorem cdf_sub_cdf_eq_measureReal_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (hb0 : μ.real {b} = 0) :
    cdf μ b - cdf μ a = μ.real (Ioo a b) := by
  rw [cdf_eq_real, cdf_eq_real]
  have hunion1 : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab.le
  have hdisj1 : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc (le_refl a)
  have hm1 : μ.real (Iic b) = μ.real (Iic a) + μ.real (Ioc a b) := by
    rw [← hunion1, measureReal_union hdisj1 measurableSet_Ioc]
  have hunion2 : Ioo a b ∪ {b} = Ioc a b := by
    ext x; simp only [mem_union, mem_Ioo, mem_singleton_iff, mem_Ioc]
    exact ⟨by rintro (⟨h1, h2⟩ | rfl); exacts [⟨h1, h2.le⟩, ⟨hab, le_rfl⟩],
      fun ⟨h1, h2⟩ ↦ h2.lt_or_eq.imp (fun hlt ↦ ⟨h1, hlt⟩) id⟩
  have hdisj2 : Disjoint (Ioo a b) ({b} : Set ℝ) :=
    disjoint_singleton_right.mpr fun h ↦ lt_irrefl b h.2
  have hm2 : μ.real (Ioc a b) = μ.real (Ioo a b) + μ.real {b} := by
    rw [← hunion2, measureReal_union hdisj2 (measurableSet_singleton b)]
  linarith

/-- **Boundary Stieltjes inversion for cumulative distribution functions**: if `μ` is a Borel
probability measure on `ℝ` and `Im m_μ(z) → ℓ` as `z → x₀` within `{z : ℂ | 0 < z.im}`, then
`cdf μ` is differentiable at `x₀` with derivative `π⁻¹ * ℓ`. -/
theorem hasDerivAt_cdf_of_tendsto_im_resolventTransform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x₀ ℓ : ℝ}
    (hlim : Tendsto (fun z : ℂ ↦ (resolventTransform μ z).im)
      (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)) (𝓝 ℓ)) :
    HasDerivAt (cdf μ) (Real.pi⁻¹ * ℓ) x₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hε : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (Real.pi * c) hε
  let δ : ℝ := δ₁ / 2
  have hδ : 0 < δ := half_pos hδ₁
  have hclose : ∀ t ∈ Icc (x₀ - δ) (x₀ + δ), ∀ η ∈ Ioo (0 : ℝ) δ,
      |(resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im - ℓ| ≤ Real.pi * c := by
    intro t ht η hη
    have hdist : dist ((t : ℂ) + (η : ℂ) * I) (x₀ : ℂ) < δ₁ := by
      rw [dist_eq_norm, show (t : ℂ) + (η : ℂ) * I - (x₀ : ℂ) =
          ((t - x₀ : ℝ) : ℂ) + (η : ℂ) * I by push_cast; ring]
      have h1 := norm_add_le (((t - x₀ : ℝ) : ℂ)) ((η : ℂ) * I)
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_I, mul_one, abs_of_pos hη.1] at h1
      have ht_abs : |t - x₀| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hη2 : η < δ₁ / 2 := hη.2
      have ht2 : |t - x₀| ≤ δ₁ / 2 := ht_abs
      linarith
    have him_pos : 0 < ((t : ℂ) + (η : ℂ) * I).im := by simpa using hη.1
    exact (Real.dist_eq _ _ ▸ hball him_pos hdist).le
  have hatom : ∀ t ∈ Icc (x₀ - δ) (x₀ + δ), μ.real {t} = 0 := by
    intro t ht
    have hzero : Tendsto (fun η : ℝ ↦ η * (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun η : ℝ ↦ η * (|ℓ| + Real.pi * c)) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη.1]
        refine mul_le_mul_of_nonneg_left ?_ hη.1.le
        have hb := hclose t ht η hη
        linarith [abs_sub_abs_le_abs_sub (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im ℓ]
      · have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using hid.mul_const (|ℓ| + Real.pi * c)
    exact tendsto_nhds_unique (MeasureTheory.tendsto_mul_im_resolventTransform (μ := μ) t) hzero
  have hint_est : ∀ a b : ℝ, a ∈ Icc (x₀ - δ) (x₀ + δ) → b ∈ Icc (x₀ - δ) (x₀ + δ) → a < b →
      |(cdf μ b - cdf μ a) - (b - a) * (Real.pi⁻¹ * ℓ)| ≤ c * (b - a) := by
    intro a b ha hb hab
    have hlim_ab : Tendsto
        (fun η : ℝ ↦ |(Real.pi⁻¹ * ∫ ξ in a..b,
          (resolventTransform μ ((ξ : ℂ) + (η : ℂ) * I)).im) - (b - a) * (Real.pi⁻¹ * ℓ)|)
        (𝓝[>] 0) (𝓝 |(cdf μ b - cdf μ a) - (b - a) * (Real.pi⁻¹ * ℓ)|) := by
      have ht := MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab
      rw [hatom a ha, hatom b hb, add_zero, zero_div, add_zero,
        ← cdf_sub_cdf_eq_measureReal_Ioo hab (hatom b hb)] at ht
      exact (ht.sub tendsto_const_nhds).abs
    refine le_of_tendsto hlim_ab ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
    have hint_f : IntervalIntegrable
        (fun ξ : ℝ ↦ (resolventTransform μ ((ξ : ℂ) + (η : ℂ) * I)).im) volume a b :=
      (continuous_im_resolventTransform_line μ hη.1).intervalIntegrable a b
    have hrew : (Real.pi⁻¹ * ∫ ξ in a..b, (resolventTransform μ ((ξ : ℂ) + (η : ℂ) * I)).im) -
        (b - a) * (Real.pi⁻¹ * ℓ) =
        Real.pi⁻¹ * ∫ ξ in a..b, ((resolventTransform μ ((ξ : ℂ) + (η : ℂ) * I)).im - ℓ) := by
      rw [intervalIntegral.integral_sub hint_f (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := Real.pi * c)
      (f := fun ξ : ℝ ↦ (resolventTransform μ ((ξ : ℂ) + (η : ℂ) * I)).im - ℓ) fun ξ hξ ↦ by
        rw [uIoc_of_le hab.le] at hξ
        have hξ_mem : ξ ∈ Icc (x₀ - δ) (x₀ + δ) := ⟨ha.1.trans hξ.1.le, hξ.2.trans hb.2⟩
        simpa only [Real.norm_eq_abs] using hclose ξ hξ_mem η hη
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hnorm
    exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr Real.pi_pos.le)).trans_eq
      (by field_simp [Real.pi_ne_zero])
  filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have hx_mem : x ∈ Icc (x₀ - δ) (x₀ + δ) :=
    ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
  have hx₀_mem : x₀ ∈ Icc (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  simp only [Real.norm_eq_abs, smul_eq_mul]
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have h := hint_est x x₀ hx_mem hx₀_mem hlt
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have heq : |(cdf μ x - cdf μ x₀) - (x - x₀) * (Real.pi⁻¹ * ℓ)| =
        |(cdf μ x₀ - cdf μ x) - (x₀ - x) * (Real.pi⁻¹ * ℓ)| := by
      rw [← abs_neg]; congr 1; ring
    exact heq.trans_le h
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact hint_est x₀ x hx₀_mem hx_mem hgt

section DeformedMarchenkoPastur

private noncomputable def psbIntegral (A : Measure ℝ) (m : ℂ) : ℂ :=
  ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * m) ∂A

private noncomputable def psbArg (γ : ℝ) (A : Measure ℝ) (z m : ℂ) : ℂ :=
  z - (γ : ℂ) * psbIntegral A m

private noncomputable def psbBeta (γ : ℝ) (A : Measure ℝ) (m : ℂ) : ℝ :=
  γ * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2 ∂A

private noncomputable def psbAlphaTilde (B : Measure ℝ) (w : ℂ) : ℝ :=
  ∫ τ : ℝ, (‖(τ : ℂ) - w‖ ^ 2)⁻¹ ∂B

private theorem one_add_ofReal_mul_ne_zero {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    1 + (u : ℂ) * m ≠ 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · intro h0
    have him := congrArg Complex.im h0
    simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_add,
      zero_im] at him
    exact mul_ne_zero hu hm him

private theorem abs_mul_abs_im_le_norm_one_add {m : ℂ} (u : ℝ) :
    |u| * |m.im| ≤ ‖1 + (u : ℂ) * m‖ := by
  have him : (1 + (u : ℂ) * m).im = u * m.im := by simp
  calc |u| * |m.im| = |u * m.im| := (abs_mul u m.im).symm
    _ = |(1 + (u : ℂ) * m).im| := by rw [him]
    _ ≤ ‖1 + (u : ℂ) * m‖ := Complex.abs_im_le_norm _

private theorem norm_div_one_add_le {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ≤ |m.im|⁻¹ := by
  have hpos : 0 < ‖1 + (u : ℂ) * m‖ := norm_pos_iff.mpr (one_add_ofReal_mul_ne_zero hm u)
  have him_pos : 0 < |m.im| := abs_pos.mpr hm
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hpos]
  calc |u| = |u| * |m.im| * |m.im|⁻¹ := by rw [mul_inv_cancel_right₀ him_pos.ne']
    _ ≤ ‖1 + (u : ℂ) * m‖ * |m.im|⁻¹ :=
        mul_le_mul_of_nonneg_right (abs_mul_abs_im_le_norm_one_add u) (inv_nonneg.mpr him_pos.le)
    _ = |m.im|⁻¹ * ‖1 + (u : ℂ) * m‖ := mul_comm _ _

private theorem sq_div_norm_sq_one_add_le {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2 ≤ (|m.im|⁻¹) ^ 2 := by
  have h := norm_div_one_add_le hm u
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs] at h
  exact (pow_le_pow_left₀ (div_nonneg (abs_nonneg u) (norm_nonneg _)) h 2).trans_eq'
    (by rw [div_pow, sq_abs])

private theorem continuous_div_one_add {m : ℂ} (hm : m.im ≠ 0) :
    Continuous (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * m)) :=
  Complex.continuous_ofReal.div
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (one_add_ofReal_mul_ne_zero hm)

private theorem integrable_div_one_add {A : Measure ℝ} [IsFiniteMeasure A] {m : ℂ}
    (hm : m.im ≠ 0) :
    Integrable (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * m)) A :=
  Integrable.of_bound (continuous_div_one_add hm).aestronglyMeasurable |m.im|⁻¹
    (ae_of_all _ (norm_div_one_add_le hm))

private theorem integrable_sq_div_norm_sq_one_add {A : Measure ℝ} [IsFiniteMeasure A] {m : ℂ}
    (hm : m.im ≠ 0) :
    Integrable (fun u : ℝ ↦ u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2) A := by
  have hcont : Continuous (fun u : ℝ ↦ u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2) :=
    (continuous_pow 2).div
      ((continuous_norm.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).pow 2)
      fun u ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_add_ofReal_mul_ne_zero hm u))
  refine Integrable.of_bound hcont.aestronglyMeasurable ((|m.im|⁻¹) ^ 2) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg u) (sq_nonneg _))]
  exact sq_div_norm_sq_one_add_le hm u

private theorem im_div_one_add (m : ℂ) (u : ℝ) :
    ((u : ℂ) / (1 + (u : ℂ) * m)).im = -m.im * (u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2) := by
  rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
  simp only [ofReal_re, ofReal_im, add_re, add_im, one_re, one_im, mul_re, mul_im, zero_mul,
    add_zero, zero_add, zero_div, zero_sub]
  ring

private theorem im_psbIntegral {A : Measure ℝ} [IsFiniteMeasure A] {m : ℂ} (hm : m.im ≠ 0) :
    (psbIntegral A m).im = -m.im * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2 ∂A := by
  have him : (psbIntegral A m).im = ∫ u : ℝ, ((u : ℂ) / (1 + (u : ℂ) * m)).im ∂A := by
    simpa [psbIntegral, RCLike.im_eq_complex_im] using
      (integral_im (integrable_div_one_add hm)).symm
  rw [him, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (im_div_one_add m))

private theorem psbBeta_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (A : Measure ℝ) (m : ℂ) :
    0 ≤ psbBeta γ A m :=
  mul_nonneg hγ (integral_nonneg fun u ↦ div_nonneg (sq_nonneg u) (sq_nonneg _))

private theorem im_psbArg {γ : ℝ} {A : Measure ℝ} [IsFiniteMeasure A] (z : ℂ) {m : ℂ}
    (hm : m.im ≠ 0) :
    (psbArg γ A z m).im = z.im + m.im * psbBeta γ A m := by
  simp only [psbArg, psbBeta, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    im_psbIntegral hm]
  ring

private theorem im_psbArg_ge {γ : ℝ} (hγ : 0 ≤ γ) {A : Measure ℝ} [IsFiniteMeasure A]
    (z : ℂ) {m : ℂ} (hm : 0 < m.im) :
    z.im ≤ (psbArg γ A z m).im := by
  rw [im_psbArg z hm.ne']
  linarith [mul_nonneg hm.le (psbBeta_nonneg hγ A m)]

private theorem im_resolventTransform_eq_mul_psbAlphaTilde (B : Measure ℝ) [IsFiniteMeasure B]
    (w : ℂ) :
    (resolventTransform B w).im = w.im * psbAlphaTilde B w := by
  rw [MeasureTheory.im_resolventTransform, psbAlphaTilde, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  have hns : (τ - w.re) ^ 2 + w.im ^ 2 = ‖(τ : ℂ) - w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [hns, div_eq_mul_inv]

private theorem psbAlphaTilde_pos {B : Measure ℝ} [IsProbabilityMeasure B] {w : ℂ}
    (hw : 0 < w.im) :
    0 < psbAlphaTilde B w := by
  have hpos := MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero B) hw
  rw [im_resolventTransform_eq_mul_psbAlphaTilde] at hpos
  exact pos_of_mul_pos_right hpos hw.le

private theorem psbAlphaTilde_mul_psbBeta_lt_one {γ : ℝ} (hγ : 0 ≤ γ) {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {z m : ℂ} (hz : 0 < z.im) (hm : 0 < m.im)
    (hfix : m = resolventTransform B (psbArg γ A z m)) :
    psbAlphaTilde B (psbArg γ A z m) * psbBeta γ A m < 1 ∧
      psbAlphaTilde B (psbArg γ A z m) ≤ m.im / z.im := by
  set w := psbArg γ A z m
  have hw : 0 < w.im := hz.trans_le (im_psbArg_ge hγ z hm)
  have hα : 0 < psbAlphaTilde B w := psbAlphaTilde_pos hw
  have him := congrArg Complex.im hfix
  rw [im_resolventTransform_eq_mul_psbAlphaTilde, im_psbArg z hm.ne'] at him
  have h1 : m.im * (1 - psbAlphaTilde B w * psbBeta γ A m) = z.im * psbAlphaTilde B w := by
    linarith
  have hpos : 0 < m.im * (1 - psbAlphaTilde B w * psbBeta γ A m) := by
    rw [h1]; exact mul_pos hz hα
  have hsub_pos : 0 < 1 - psbAlphaTilde B w * psbBeta γ A m :=
    pos_of_mul_pos_right hpos hm.le
  refine ⟨by linarith, (le_div_iff₀ hz).mpr ?_⟩
  have hnn : 0 ≤ m.im * psbBeta γ A m * psbAlphaTilde B w :=
    mul_nonneg (mul_nonneg hm.le (psbBeta_nonneg hγ A m)) hα.le
  linarith

private theorem psb_uniqueness {γ : ℝ} (hγ : 0 ≤ γ) {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {z m₁ m₂ : ℂ}
    (hz : 0 < z.im) (hm₁ : 0 < m₁.im) (hm₂ : 0 < m₂.im)
    (hfix₁ : m₁ = resolventTransform B (psbArg γ A z m₁))
    (hfix₂ : m₂ = resolventTransform B (psbArg γ A z m₂)) :
    m₁ = m₂ := by
  set w₁ := psbArg γ A z m₁
  set w₂ := psbArg γ A z m₂
  have hw₁ : 0 < w₁.im := hz.trans_le (im_psbArg_ge hγ z hm₁)
  have hw₂ : 0 < w₂.im := hz.trans_le (im_psbArg_ge hγ z hm₂)
  have hlt₁ := (psbAlphaTilde_mul_psbBeta_lt_one hγ hz hm₁ hfix₁).1
  have hlt₂ := (psbAlphaTilde_mul_psbBeta_lt_one hγ hz hm₂ hfix₂).1
  let α₁₂ : ℂ := ∫ τ : ℝ, resolvent (R := ℝ) w₁ τ * resolvent (R := ℝ) w₂ τ ∂B
  let β₁₂ : ℂ := (γ : ℂ) * ∫ u : ℝ,
      (u : ℂ) ^ 2 / ((1 + (u : ℂ) * m₁) * (1 + (u : ℂ) * m₂)) ∂A
  have hres_diff : m₁ - m₂ = (w₁ - w₂) * α₁₂ := by
    rw [hfix₁, hfix₂, resolventTransform_apply, resolventTransform_apply,
      ← integral_sub (MeasureTheory.integrable_resolvent_of_im_ne_zero hw₁.ne')
        (MeasureTheory.integrable_resolvent_of_im_ne_zero hw₂.ne'),
      show (w₁ - w₂) * α₁₂ =
          ∫ τ : ℝ, (w₁ - w₂) * (resolvent (R := ℝ) w₁ τ * resolvent (R := ℝ) w₂ τ) ∂B from
        (integral_const_mul _ _).symm]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only
    rw [spectrum.resolvent_sub_resolvent (Complex.mem_resolventSet_real hw₁.ne' τ)
      (Complex.mem_resolventSet_real hw₂.ne' τ)]
    ring
  have hw_diff : w₁ - w₂ = (m₁ - m₂) * β₁₂ := by
    have hsub : psbIntegral A m₁ - psbIntegral A m₂ =
        -(m₁ - m₂) * ∫ u : ℝ,
          (u : ℂ) ^ 2 / ((1 + (u : ℂ) * m₁) * (1 + (u : ℂ) * m₂)) ∂A := by
      rw [psbIntegral, psbIntegral,
        ← integral_sub (integrable_div_one_add hm₁.ne') (integrable_div_one_add hm₂.ne'),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      have hne₁ := one_add_ofReal_mul_ne_zero hm₁.ne' u
      have hne₂ := one_add_ofReal_mul_ne_zero hm₂.ne' u
      field_simp [hne₁, hne₂]; ring
    dsimp only [w₁, w₂, psbArg, β₁₂]
    calc (z - (γ : ℂ) * psbIntegral A m₁) - (z - (γ : ℂ) * psbIntegral A m₂)
        = -(γ : ℂ) * (psbIntegral A m₁ - psbIntegral A m₂) := by ring
      _ = (m₁ - m₂) * ((γ : ℂ) * ∫ u : ℝ,
            (u : ℂ) ^ 2 / ((1 + (u : ℂ) * m₁) * (1 + (u : ℂ) * m₂)) ∂A) := by
          rw [hsub]; ring
  have hα_sq : ‖α₁₂‖ ^ 2 ≤ psbAlphaTilde B w₁ * psbAlphaTilde B w₂ := by
    let f₁ (τ : ℝ) : ℝ := ‖resolvent (R := ℝ) w₁ τ‖
    let f₂ (τ : ℝ) : ℝ := ‖resolvent (R := ℝ) w₂ τ‖
    have hlp₁ : MemLp f₁ 2 B := MemLp.of_bound
      (continuous_norm.comp (Complex.continuous_resolvent_real hw₁.ne')).aestronglyMeasurable
      |w₁.im|⁻¹ (ae_of_all _ fun τ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact Complex.norm_resolvent_real_le w₁ τ hw₁.ne')
    have hlp₂ : MemLp f₂ 2 B := MemLp.of_bound
      (continuous_norm.comp (Complex.continuous_resolvent_real hw₂.ne')).aestronglyMeasurable
      |w₂.im|⁻¹ (ae_of_all _ fun τ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact Complex.norm_resolvent_real_le w₂ τ hw₂.ne')
    have hnorm : ‖α₁₂‖ ≤ ∫ τ : ℝ, f₁ τ * f₂ τ ∂B :=
      (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun τ ↦ norm_mul _ _))
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hlp₁ hlp₂
    have heq_f : ∀ w : ℂ, (∫ τ : ℝ, ‖resolvent (R := ℝ) w τ‖ ^ 2 ∂B) = psbAlphaTilde B w :=
      fun w ↦ integral_congr_ae (ae_of_all _ fun τ ↦ by
        simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_pow])
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa [f₁, f₂, heq_f] using hcs)
  have hβ_sq : ‖β₁₂‖ ^ 2 ≤ psbBeta γ A m₁ * psbBeta γ A m₂ := by
    let g₁ (u : ℝ) : ℝ := ‖(u : ℂ) / (1 + (u : ℂ) * m₁)‖
    let g₂ (u : ℝ) : ℝ := ‖(u : ℂ) / (1 + (u : ℂ) * m₂)‖
    have hlp₁ : MemLp g₁ 2 A := MemLp.of_bound
      (continuous_norm.comp (continuous_div_one_add hm₁.ne')).aestronglyMeasurable |m₁.im|⁻¹
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact norm_div_one_add_le hm₁.ne' u)
    have hlp₂ : MemLp g₂ 2 A := MemLp.of_bound
      (continuous_norm.comp (continuous_div_one_add hm₂.ne')).aestronglyMeasurable |m₂.im|⁻¹
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact norm_div_one_add_le hm₂.ne' u)
    have hnorm : ‖β₁₂‖ ≤ γ * ∫ u : ℝ, g₁ u * g₂ u ∂A := by
      dsimp only [β₁₂]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) hγ
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [g₁, g₂]
      rw [norm_div, norm_div, norm_div, norm_pow, norm_mul, div_mul_div_comm, sq]
    have hcs := mul_le_mul_of_nonneg_left
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hlp₁ hlp₂) (sq_nonneg γ)
    have heq_g : ∀ m : ℂ,
        γ * ∫ u : ℝ, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ^ 2 ∂A = psbBeta γ A m :=
      fun m ↦ congrArg (γ * ·) (integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]))
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    rw [mul_pow]
    exact hcs.trans_eq (by dsimp only [g₁, g₂]; rw [← heq_g m₁, ← heq_g m₂]; ring)
  have hprod_lt : (‖α₁₂‖ * ‖β₁₂‖) ^ 2 < 1 := by
    rw [mul_pow]
    have h1 := mul_le_mul hα_sq hβ_sq (sq_nonneg _)
      (mul_nonneg (psbAlphaTilde_pos hw₁).le (psbAlphaTilde_pos hw₂).le)
    have h2 : psbAlphaTilde B w₁ * psbAlphaTilde B w₂ * (psbBeta γ A m₁ * psbBeta γ A m₂) =
        (psbAlphaTilde B w₁ * psbBeta γ A m₁) * (psbAlphaTilde B w₂ * psbBeta γ A m₂) := by ring
    rw [h2] at h1
    have hnn₁ : 0 ≤ psbAlphaTilde B w₁ * psbBeta γ A m₁ :=
      mul_nonneg (psbAlphaTilde_pos hw₁).le (psbBeta_nonneg hγ A m₁)
    have hnn₂ : 0 ≤ psbAlphaTilde B w₂ * psbBeta γ A m₂ :=
      mul_nonneg (psbAlphaTilde_pos hw₂).le (psbBeta_nonneg hγ A m₂)
    nlinarith
  have hprod_lt1 : ‖α₁₂‖ * ‖β₁₂‖ < 1 := by nlinarith [norm_nonneg α₁₂, norm_nonneg β₁₂]
  have hfp : m₁ - m₂ = (m₁ - m₂) * (β₁₂ * α₁₂) :=
    calc m₁ - m₂ = (w₁ - w₂) * α₁₂ := hres_diff
      _ = (m₁ - m₂) * (β₁₂ * α₁₂) := by rw [hw_diff, mul_assoc]
  have hnm := congrArg norm hfp
  rw [norm_mul, norm_mul, mul_comm ‖β₁₂‖ ‖α₁₂‖] at hnm
  have hzero : ‖m₁ - m₂‖ = 0 := by nlinarith [norm_nonneg (m₁ - m₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private theorem hasDerivAt_psbIntegral {A : Measure ℝ} [IsFiniteMeasure A] {m : ℂ}
    (hm : m.im ≠ 0) :
    HasDerivAt (psbIntegral A)
      (∫ u : ℝ, -(u : ℂ) ^ 2 / (1 + (u : ℂ) * m) ^ 2 ∂A) m := by
  let r : ℝ := |m.im| / 2
  have hr : 0 < r := half_pos (abs_pos.mpr hm)
  have hs : Metric.ball m r ∈ 𝓝 m := Metric.ball_mem_nhds m hr
  have hw_im : ∀ w ∈ Metric.ball m r, r < |w.im| := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 : |w.im - m.im| ≤ ‖w - m‖ := by simpa using Complex.abs_im_le_norm (w - m)
    have h2 := abs_sub_abs_le_abs_sub m.im w.im
    rw [abs_sub_comm] at h1
    linarith [show |m.im| = 2 * r by ring]
  have hmeas : ∀ᶠ w in 𝓝 m, AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * w)) A := by
    filter_upwards [hs] with w hw
    exact (continuous_div_one_add (abs_pos.mp (hr.trans (hw_im w hw)))).aestronglyMeasurable
  have hcont_d : Continuous (fun u : ℝ ↦ -(u : ℂ) ^ 2 / (1 + (u : ℂ) * m) ^ 2) :=
    (Complex.continuous_ofReal.pow 2).neg.div
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2)
      fun u ↦ pow_ne_zero 2 (one_add_ofReal_mul_ne_zero hm u)
  have hbound : ∀ᵐ (u : ℝ) ∂A, ∀ w ∈ Metric.ball m r,
      ‖-(u : ℂ) ^ 2 / (1 + (u : ℂ) * w) ^ 2‖ ≤ (r⁻¹) ^ 2 := by
    refine ae_of_all A fun u w hw ↦ ?_
    have hw_ne : w.im ≠ 0 := abs_pos.mp (hr.trans (hw_im w hw))
    have h1 : ‖-(u : ℂ) ^ 2 / (1 + (u : ℂ) * w) ^ 2‖ = u ^ 2 / ‖1 + (u : ℂ) * w‖ ^ 2 := by
      rw [norm_div, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact (sq_div_norm_sq_one_add_le hw_ne u).trans
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr (hw_im w hw).le) 2)
  have hderiv : ∀ᵐ (u : ℝ) ∂A, ∀ w ∈ Metric.ball m r,
      HasDerivAt (fun w : ℂ ↦ (u : ℂ) / (1 + (u : ℂ) * w))
        (-(u : ℂ) ^ 2 / (1 + (u : ℂ) * w) ^ 2) w := by
    refine ae_of_all A fun u w hw ↦ ?_
    have hw_ne : w.im ≠ 0 := abs_pos.mp (hr.trans (hw_im w hw))
    have hd_den : HasDerivAt (fun w : ℂ ↦ 1 + (u : ℂ) * w) (u : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (u : ℂ) |>.const_add (1 : ℂ)
    have hd_div := (hasDerivAt_const w (u : ℂ)).div hd_den (one_add_ofReal_mul_ne_zero hw_ne u)
    exact hd_div.congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (u : ℝ) ↦ (u : ℂ) / (1 + (u : ℂ) * w))
    (F' := fun (w : ℂ) (u : ℝ) ↦ -(u : ℂ) ^ 2 / (1 + (u : ℂ) * w) ^ 2)
    hs hmeas (integrable_div_one_add hm) hcont_d.aestronglyMeasurable hbound
    (integrable_const ((r⁻¹) ^ 2)) hderiv).2

private theorem hasStrictDerivAt_psbIntegral {A : Measure ℝ} [IsFiniteMeasure A] {m : ℂ}
    (hm : m.im ≠ 0) :
    HasStrictDerivAt (psbIntegral A)
      (∫ u : ℝ, -(u : ℂ) ^ 2 / (1 + (u : ℂ) * m) ^ 2 ∂A) m := by
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hdiff : DifferentiableOn ℂ (psbIntegral A) {w : ℂ | w.im ≠ 0} :=
    fun w hw ↦ (hasDerivAt_psbIntegral hw).differentiableAt.differentiableWithinAt
  have han : AnalyticAt ℂ (psbIntegral A) m := hdiff.analyticAt (hopen.mem_nhds hm)
  exact (hasDerivAt_psbIntegral (A := A) hm).deriv ▸ han.hasStrictDerivAt

private theorem hasStrictDerivAt_resolventTransform_of_im_ne_zero {B : Measure ℝ}
    [IsFiniteMeasure B] {w : ℂ} (hw : w.im ≠ 0) :
    HasStrictDerivAt (resolventTransform B) (∫ τ : ℝ, resolvent (R := ℝ) w τ ^ 2 ∂B) w := by
  have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hdiff : DifferentiableOn ℂ (resolventTransform B) {z : ℂ | z.im ≠ 0} :=
    fun z hz ↦ (MeasureTheory.hasDerivAt_resolventTransform z
      (notMem_image_support_of_im_ne_zero hz)).differentiableAt.differentiableWithinAt
  have han : AnalyticAt ℂ (resolventTransform B) w := hdiff.analyticAt (hopen.mem_nhds hw)
  exact (MeasureTheory.hasDerivAt_resolventTransform (μ := B) w
    (notMem_image_support_of_im_ne_zero hw)).deriv ▸ han.hasStrictDerivAt

private noncomputable def psbImplicitMap (A B : Measure ℝ) (p : (ℂ × ℂ) × ℂ) : ℂ :=
  resolventTransform B (p.1.1 - p.1.2 * psbIntegral A p.2) - p.2

private theorem isInvertible_of_apply_one_ne_zero {L : ℂ →L[ℂ] ℂ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ)
    ?_ ?_
  · ext
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hL]
  · ext
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, inv_mul_cancel₀ hL]

private theorem exists_local_psb_implicit {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {z₀ m₀ : ℂ} (hz₀ : 0 < z₀.im) (hm₀ : 0 < m₀.im)
    (hfix₀ : m₀ = resolventTransform B (psbArg t₀ A z₀ m₀)) :
    ∃ ψ : ℂ × ℂ → ℂ,
      DifferentiableAt ℂ ψ (z₀, (t₀ : ℂ)) ∧
      ψ (z₀, (t₀ : ℂ)) = m₀ ∧
      ∀ᶠ x in 𝓝 (z₀, (t₀ : ℂ)), 0 < (ψ x).im ∧
        ψ x = resolventTransform B (x.1 - x.2 * psbIntegral A (ψ x)) := by
  let u₀ : (ℂ × ℂ) × ℂ := ((z₀, (t₀ : ℂ)), m₀)
  let w₀ : ℂ := psbArg t₀ A z₀ m₀
  have hw₀ : 0 < w₀.im := hz₀.trans_le (im_psbArg_ge ht₀ z₀ hm₀)
  have hlt₀ := (psbAlphaTilde_mul_psbBeta_lt_one ht₀ hz₀ hm₀ hfix₀).1
  let dK : ℂ := ∫ u : ℝ, -(u : ℂ) ^ 2 / (1 + (u : ℂ) * m₀) ^ 2 ∂A
  let dR : ℂ := ∫ τ : ℝ, resolvent (R := ℝ) w₀ τ ^ 2 ∂B
  let f'z := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)
  let f't := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)
  let f'm := ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ
  let f'u₀ : (ℂ × ℂ) × ℂ →L[ℂ] ℂ :=
    dR • (f'z - (u₀.1.2 • (dK • f'm) + psbIntegral A u₀.2 • f't)) - f'm
  have hf_z : HasStrictFDerivAt (fun p : (ℂ × ℂ) × ℂ ↦ p.1.1) f'z u₀ :=
    hasStrictFDerivAt_fst.comp u₀ hasStrictFDerivAt_fst
  have hf_t : HasStrictFDerivAt (fun p : (ℂ × ℂ) × ℂ ↦ p.1.2) f't u₀ :=
    hasStrictFDerivAt_snd.comp u₀ hasStrictFDerivAt_fst
  have hf_K : HasStrictFDerivAt (fun p : (ℂ × ℂ) × ℂ ↦ psbIntegral A p.2) (dK • f'm) u₀ := by
    change HasStrictFDerivAt ((psbIntegral A) ∘ Prod.snd) (dK • f'm) u₀
    exact (hasStrictDerivAt_psbIntegral (A := A) hm₀.ne').comp_hasStrictFDerivAt u₀
      (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := ℂ × ℂ) (F := ℂ) (p := u₀))
  have hf_arg := hf_z.sub (hf_t.mul hf_K)
  have hf_R := (hasStrictDerivAt_resolventTransform_of_im_ne_zero (B := B)
    (w := w₀) hw₀.ne').comp_hasStrictFDerivAt u₀ hf_arg
  have hdf : HasStrictFDerivAt (psbImplicitMap A B) f'u₀ u₀ :=
    hf_R.sub (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := ℂ × ℂ) (F := ℂ) (p := u₀))
  have hdR_le : ‖dR‖ ≤ psbAlphaTilde B w₀ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_pow]
  have hdK_le : ‖-(t₀ : ℂ) * dK‖ ≤ psbBeta t₀ A m₀ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) ht₀
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [norm_div, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hprod_lt : ‖dR * (-(t₀ : ℂ) * dK)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul hdR_le hdK_le (norm_nonneg _) (psbAlphaTilde_pos hw₀).le).trans_lt hlt₀
  have hpart_ne : (f'u₀ ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ) (1 : ℂ) ≠ 0 := by
    intro h0
    have h1 : dR * (-(t₀ : ℂ) * dK) - 1 = 0 := by
      simpa [f'u₀, f'z, f't, f'm, ContinuousLinearMap.comp_apply, u₀, mul_one] using h0
    have hnorm1 : ‖dR * (-(t₀ : ℂ) * dK)‖ = 1 := by
      rw [sub_eq_zero.mp h1, norm_one]
    linarith
  have if₂u := isInvertible_of_apply_one_ne_zero hpart_ne
  let ψ : ℂ × ℂ → ℂ := hdf.implicitFunctionOfProdDomain if₂u
  have hψ_diff : DifferentiableAt ℂ ψ (z₀, (t₀ : ℂ)) :=
    (hdf.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u).differentiableAt
  have hψ_pt : ψ (z₀, (t₀ : ℂ)) = m₀ :=
    (hdf.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u).self_of_nhds.mp rfl
  have hu₀_zero : psbImplicitMap A B u₀ = 0 := sub_eq_zero.mpr hfix₀.symm
  have hψ_im : ∀ᶠ x in 𝓝 (z₀, (t₀ : ℂ)), 0 < (ψ x).im := by
    have hcont : ContinuousAt (fun x : ℂ × ℂ ↦ (ψ x).im) (z₀, (t₀ : ℂ)) :=
      Complex.continuous_im.continuousAt.comp hψ_diff.continuousAt
    exact hcont.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds
      (by simpa [hψ_pt] using hm₀))
  refine ⟨ψ, hψ_diff, hψ_pt, ?_⟩
  filter_upwards [hψ_im, hdf.eventually_apply_implicitFunctionOfProdDomain if₂u] with x hx_im hx_eq
  refine ⟨hx_im, ?_⟩
  rw [hu₀_zero] at hx_eq
  exact (sub_eq_zero.mp hx_eq).symm

private theorem exists_radius_tail_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ 1 - ε < μ.real (Icc (-R) R) ∧ μ.real {x : ℝ | R < |x|} < ε := by
  have hiU : (⋃ n : ℕ, Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    refine ⟨n, ?_, ?_⟩ <;> (push_cast; linarith [(abs_le.mp hn).1, (abs_le.mp hn).2])
  have hmono : Monotone (fun n : ℕ ↦ Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) := by
    intro a b hab x hx
    have hle : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hab 1
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htend_enn : Tendsto (fun n : ℕ ↦ μ (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [hiU, measure_univ] at ht
  have htend : Tendsto (fun n : ℕ ↦ μ.real (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) :=
    ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend_enn).congr fun _ ↦ rfl
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).1 (1 - ε) (by linarith)).exists
  let R : ℝ := ((n + 1 : ℕ) : ℝ)
  have hR : 0 < R := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hcompl : {x : ℝ | R < |x|} = (Icc (-R) R)ᶜ := by
    ext x; simp only [Set.mem_ofPred_eq, mem_compl_iff, mem_Icc, ← abs_le, not_le]
  have hsum : μ.real (Icc (-R) R) + μ.real (Icc (-R) R)ᶜ = 1 := by
    have hu := measureReal_union (μ := μ) (s₁ := Icc (-R) R) (s₂ := (Icc (-R) R)ᶜ)
      disjoint_compl_right measurableSet_Icc.compl
    rw [union_compl_self, probReal_univ] at hu
    exact hu.symm
  exact ⟨R, hR, hn, by rw [hcompl]; linarith⟩

private theorem half_div_sq_le_psbAlphaTilde {B : Measure ℝ} [IsFiniteMeasure B] {R : ℝ}
    (hR : 0 < R) (hB : 1 / 2 ≤ B.real (Icc (-R) R)) {w : ℂ} (hw : w.im ≠ 0) :
    (1 / 2) / (R + ‖w‖) ^ 2 ≤ psbAlphaTilde B w := by
  have hint : Integrable (fun τ : ℝ ↦ (‖(τ : ℂ) - w‖ ^ 2)⁻¹) B := by
    have hcont : Continuous (fun τ : ℝ ↦ (‖(τ : ℂ) - w‖ ^ 2)⁻¹) :=
      ((continuous_norm.comp (Complex.continuous_ofReal.sub continuous_const)).pow 2).inv₀
        fun τ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦
          hw (by simpa using (congrArg Complex.im h).symm))
    refine Integrable.of_bound hcont.aestronglyMeasurable ((|w.im|⁻¹) ^ 2) (ae_of_all _ fun τ ↦ ?_)
    have hres := Complex.norm_resolvent_real_le w τ hw
    rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv] at hres
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hres 2
  have hset_le : ∫ τ in Icc (-R) R, (‖(τ : ℂ) - w‖ ^ 2)⁻¹ ∂B ≤ psbAlphaTilde B w :=
    setIntegral_le_integral hint (ae_of_all _ fun _ ↦ by positivity)
  have hconst_le : ∫ _ in Icc (-R) R, ((R + ‖w‖) ^ 2)⁻¹ ∂B ≤
      ∫ τ in Icc (-R) R, (‖(τ : ℂ) - w‖ ^ 2)⁻¹ ∂B := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top B _)) hint.integrableOn
      measurableSet_Icc fun τ hτ ↦ ?_
    have hτ_ne : ‖(τ : ℂ) - w‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦
      hw (by simpa using (congrArg Complex.im h).symm)
    have hle : ‖(τ : ℂ) - w‖ ≤ R + ‖w‖ := by
      calc ‖(τ : ℂ) - w‖ ≤ ‖(τ : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ = |τ| + ‖w‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ R + ‖w‖ := add_le_add_left (abs_le.mpr hτ) _
    exact inv_anti₀ (sq_pos_of_ne_zero hτ_ne) (pow_le_pow_left₀ (norm_nonneg _) hle 2)
  rw [setIntegral_const, smul_eq_mul] at hconst_le
  have hmul : (1 / 2) * ((R + ‖w‖) ^ 2)⁻¹ ≤ B.real (Icc (-R) R) * ((R + ‖w‖) ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  exact (by rw [div_eq_mul_inv] : (1 / 2) / (R + ‖w‖) ^ 2 = (1 / 2) * ((R + ‖w‖) ^ 2)⁻¹).trans_le
    (hmul.trans (hconst_le.trans hset_le))

private theorem norm_mul_psbIntegral_le_of_norm_le {γ t K δ : ℝ} (ht0 : 0 ≤ t) (htγ : t ≤ γ)
    (hK : 0 < K) (hδ : 0 < δ) {A : Measure ℝ} [IsProbabilityMeasure A]
    (htail : γ * A.real {u : ℝ | K < |u|} ≤ δ ^ 2) {m : ℂ} (hm : m.im ≠ 0)
    (hm_norm : ‖m‖ ≤ 1 / (2 * K)) :
    ‖(t : ℂ) * psbIntegral A m‖ ≤ 2 * γ * K + δ * Real.sqrt (psbBeta t A m) := by
  let S₁ : Set ℝ := {u : ℝ | |u| ≤ K}
  let S₂ : Set ℝ := {u : ℝ | K < |u|}
  have hmS₁ : MeasurableSet S₁ := measurableSet_le continuous_abs.measurable measurable_const
  have hcompl : S₂ = S₁ᶜ := by ext u; simp [S₁, S₂, not_le]
  have hint_norm : Integrable (fun u : ℝ ↦ ‖(u : ℂ) / (1 + (u : ℂ) * m)‖) A :=
    (integrable_div_one_add hm).norm
  have hsplit : ∫ u : ℝ, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A =
      (∫ u in S₁, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A) +
        ∫ u in S₂, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A := by
    rw [hcompl, integral_add_compl hmS₁ hint_norm]
  have hbound_S₁ : ∫ u in S₁, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A ≤ 2 * K := by
    have hle : ∫ u in S₁, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A ≤ ∫ _ in S₁, (2 * K) ∂A := by
      refine setIntegral_mono_on hint_norm.integrableOn
        (integrableOn_const (hs := measure_ne_top A _)) hmS₁ fun u hu ↦ ?_
      have huK : |u| ≤ K := hu
      have h1 : ‖(u : ℂ) * m‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |u| * ‖m‖ ≤ K * (1 / (2 * K)) := mul_le_mul huK hm_norm (norm_nonneg _) hK.le
          _ = 1 / 2 := by field_simp [hK.ne']
      have h2 : 1 / 2 ≤ ‖1 + (u : ℂ) * m‖ := by
        have hsub := norm_sub_norm_le (1 : ℂ) (-(u : ℂ) * m)
        simp only [sub_neg_eq_add, neg_mul, norm_neg, norm_one] at hsub
        linarith
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by linarith)]
      nlinarith
    rw [setIntegral_const, smul_eq_mul] at hle
    have hprob : A.real S₁ ≤ 1 :=
      (measureReal_mono (subset_univ S₁)).trans_eq probReal_univ
    nlinarith
  have hbound_S₂ : t * ∫ u in S₂, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A ≤
      δ * Real.sqrt (psbBeta t A m) := by
    let f : ℝ → ℝ := S₂.indicator (fun _ ↦ (1 : ℝ))
    let g (u : ℝ) : ℝ := ‖(u : ℂ) / (1 + (u : ℂ) * m)‖
    have hmS₂ : MeasurableSet S₂ := hcompl ▸ hmS₁.compl
    have hf_lp : MemLp f 2 A := MemLp.of_bound
      (measurable_const.indicator hmS₂).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
        by_cases hu : u ∈ S₂ <;> simp [f, hu])
    have hg_lp : MemLp g 2 A := MemLp.of_bound
      hint_norm.aestronglyMeasurable |m.im|⁻¹ (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact norm_div_one_add_le hm u)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_lp hg_lp
    have hf_sq : ∫ u : ℝ, f u ^ 2 ∂A = A.real S₂ := by
      have heq : (fun u : ℝ ↦ f u ^ 2) = f := by
        ext u; by_cases hu : u ∈ S₂ <;> simp [f, hu]
      rw [heq]; exact integral_indicator_one hmS₂
    have hg_sq : ∫ u : ℝ, g u ^ 2 ∂A = ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2 ∂A :=
      integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only [g]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs])
    have hfg_eq : ∫ u : ℝ, f u * g u ∂A = ∫ u in S₂, g u ∂A := by
      rw [← integral_indicator hmS₂]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ∈ S₂ <;> simp [f, hu]
    rw [hf_sq, hg_sq, hfg_eq] at hcs
    have hsq : (t * ∫ u in S₂, g u ∂A) ^ 2 ≤ (δ * Real.sqrt (psbBeta t A m)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (psbBeta_nonneg ht0 A m)]
      calc t ^ 2 * (∫ u in S₂, g u ∂A) ^ 2
          ≤ t ^ 2 * (A.real S₂ * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2 ∂A) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg t)
        _ = (t * A.real S₂) * psbBeta t A m := by simp only [psbBeta]; ring
        _ ≤ (γ * A.real S₂) * psbBeta t A m :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right htγ measureReal_nonneg) (psbBeta_nonneg ht0 A m)
        _ ≤ δ ^ 2 * psbBeta t A m :=
            mul_le_mul_of_nonneg_right htail (psbBeta_nonneg ht0 A m)
    exact le_of_sq_le_sq hsq (mul_nonneg hδ.le (Real.sqrt_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  have h1 : t * ‖psbIntegral A m‖ ≤ t * ∫ u : ℝ, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A :=
    mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ht0
  rw [hsplit, mul_add] at h1
  have h2 : t * ∫ u in S₁, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A ≤ 2 * γ * K := by
    calc t * ∫ u in S₁, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A ≤ t * (2 * K) :=
          mul_le_mul_of_nonneg_left hbound_S₁ ht0
      _ ≤ γ * (2 * K) := mul_le_mul_of_nonneg_right htγ (by positivity)
      _ = 2 * γ * K := by ring
  linarith

private theorem psb_arg_sub_norm_bound {γ t R K δ : ℝ} (ht0 : 0 ≤ t) (htγ : t ≤ γ)
    (hR : 0 < R) (hK : 0 < K) (hδ : 0 < δ) {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (hB : 1 / 2 ≤ B.real (Icc (-R) R)) (htail : γ * A.real {u : ℝ | K < |u|} ≤ δ ^ 2)
    {z m : ℂ} (hz : 0 < z.im) (hm : 0 < m.im) (hm_norm : ‖m‖ ≤ 1 / (2 * K))
    (hfix : m = resolventTransform B (psbArg t A z m)) :
    (1 - 2 * δ) * ‖psbArg t A z m - z‖ ≤ 2 * γ * K + 2 * δ * (R + ‖z‖) := by
  set w := psbArg t A z m
  have hw : 0 < w.im := hz.trans_le (im_psbArg_ge ht0 z hm)
  have hlt := (psbAlphaTilde_mul_psbBeta_lt_one ht0 hz hm hfix).1
  have hα_lb := half_div_sq_le_psbAlphaTilde hR hB hw.ne'
  have hβ_nn := psbBeta_nonneg ht0 A m
  have hβ_lt : psbBeta t A m ≤ (2 * (R + ‖w‖)) ^ 2 := by
    have hprod : ((1 / 2) / (R + ‖w‖) ^ 2) * psbBeta t A m ≤ 1 :=
      (mul_le_mul_of_nonneg_right hα_lb hβ_nn).trans hlt.le
    have hpos : 0 < (R + ‖w‖) ^ 2 := sq_pos_of_pos (add_pos_of_pos_of_nonneg hR (norm_nonneg w))
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at hprod
    nlinarith
  have hsqrt_β : Real.sqrt (psbBeta t A m) ≤ 2 * (R + ‖w‖) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hβ_lt⟩
  have hwz_eq : ‖w - z‖ = ‖(t : ℂ) * psbIntegral A m‖ := by
    dsimp only [w, psbArg]; rw [sub_sub_cancel_left, norm_neg]
  have h1 := hwz_eq.trans_le (norm_mul_psbIntegral_le_of_norm_le ht0 htγ hK hδ htail hm.ne' hm_norm)
  have h2 := mul_le_mul_of_nonneg_left hsqrt_β hδ.le
  have hw_tri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
    simpa [add_comm] using norm_le_insert' w z
  nlinarith

private theorem exists_tail_mul_le (γ : ℝ) (hγ : 0 ≤ γ) (A : Measure ℝ) [IsProbabilityMeasure A]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ γ * A.real {u : ℝ | K < |u|} ≤ δ ^ 2 := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · exact ⟨1, zero_lt_one, by simp [sq_nonneg δ]⟩
  · obtain ⟨K, hK, -, htail⟩ := exists_radius_tail_lt A (div_pos (sq_pos_of_pos hδ) hγ_pos)
    exact ⟨K, hK, ((lt_div_iff₀' hγ_pos).mp htail).le⟩

private theorem tendsto_resolventTransform_zero_of_norm_atTop (B : Measure ℝ) [IsFiniteMeasure B]
    {w : ℕ → ℂ} {c : ℝ} (hc : 0 < c) (hw_im : ∀ n, c ≤ (w n).im)
    (hw_norm : Tendsto (fun n ↦ ‖w n‖) atTop atTop) :
    Tendsto (fun n ↦ resolventTransform B (w n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ ∫ τ : ℝ, resolvent (R := ℝ) (w n) τ ∂B)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℂ) ∂B)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ c⁻¹) ?_ ?_
      (integrable_const c⁻¹) ?_
    · exact Eventually.of_forall fun n ↦
        (Complex.continuous_resolvent_real (hc.trans_le (hw_im n)).ne').aestronglyMeasurable
    · refine Eventually.of_forall fun n ↦ ae_of_all _ fun τ ↦ ?_
      have hpos : 0 < (w n).im := hc.trans_le (hw_im n)
      exact (Complex.norm_resolvent_real_le (w n) τ hpos.ne').trans
        (by rw [abs_of_pos hpos]; exact inv_anti₀ hc (hw_im n))
    · refine ae_of_all _ fun τ ↦ ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsub : Tendsto (fun n ↦ ‖(τ : ℂ) - w n‖) atTop atTop := by
        refine tendsto_atTop_mono (fun n ↦ ?_)
          (tendsto_atTop_add_const_right atTop (-‖(τ : ℂ)‖) hw_norm)
        have h := norm_sub_norm_le (w n) (τ : ℂ)
        rw [norm_sub_rev] at h; linarith
      exact (tendsto_inv_atTop_zero.comp hsub).congr fun n ↦ by
        simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
  simpa [resolventTransform_apply] using hlim

private theorem exists_psb_fixedPoint {γ : ℝ} (hγ : 0 ≤ γ) {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {z : ℂ} (hz : 0 < z.im) :
    ∃ m : ℂ, 0 < m.im ∧ m = resolventTransform B (psbArg γ A z m) := by
  let S : Set ℝ := {t ∈ Icc 0 γ | ∃ m : ℂ, 0 < m.im ∧ m = resolventTransform B (psbArg t A z m)}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hγ⟩, resolventTransform B z,
      MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero B) hz, ?_⟩
    simp [psbArg]
  have hS_open_loc : ∀ t₀ ∈ S, ∀ᶠ t in 𝓝 t₀, t ∈ Icc 0 γ → t ∈ S := by
    rintro t₀ ⟨ht₀_mem, m₀, hm₀, hfix₀⟩
    obtain ⟨ψ, -, -, hψ_ev⟩ := exists_local_psb_implicit ht₀_mem.1 hz hm₀ hfix₀
    have hcont : Continuous (fun t : ℝ ↦ (z, (t : ℂ))) :=
      continuous_const.prodMk Complex.continuous_ofReal
    filter_upwards [hcont.continuousAt.eventually hψ_ev] with t ht ht_mem
    exact ⟨ht_mem, ψ (z, (t : ℂ)), ht.1, ht.2⟩
  have hS_closed : IsClosed S := by
    refine IsSeqClosed.isClosed fun tseq tLim htmem httend ↦ ?_
    have htLim_mem : tLim ∈ Icc 0 γ := isClosed_Icc.mem_of_tendsto httend
      (Eventually.of_forall fun n ↦ (htmem n).1)
    choose mseq hmseq_im hmseq_fix using fun n ↦ (htmem n).2
    have hm_bdd : ∀ n, mseq n ∈ Metric.closedBall (0 : ℂ) z.im⁻¹ := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right, hmseq_fix n]
      have hw_im : z.im ≤ (psbArg (tseq n) A z (mseq n)).im :=
        im_psbArg_ge (htmem n).1.1 z (hmseq_im n)
      have hw_pos : 0 < (psbArg (tseq n) A z (mseq n)).im := hz.trans_le hw_im
      have hle := MeasureTheory.norm_resolventTransform_le (μ := B) hw_pos.ne'
      rw [probReal_univ, mul_one, abs_of_pos hw_pos] at hle
      exact hle.trans (inv_anti₀ hz hw_im)
    obtain ⟨mLim, -, φ, hφ_mono, hm_tend⟩ :=
      tendsto_subseq_of_bounded Metric.isBounded_closedBall hm_bdd
    have hmLim_im_nn : 0 ≤ mLim.im := ge_of_tendsto
      (Complex.continuous_im.continuousAt.tendsto.comp hm_tend)
      (Eventually.of_forall fun j ↦ (hmseq_im (φ j)).le)
    have hmLim_im_pos : 0 < mLim.im := by
      rcases hmLim_im_nn.eq_or_lt with him0 | hpos
      · exfalso
        have him_tend0 : Tendsto (fun j ↦ (mseq (φ j)).im) atTop (𝓝 0) := by
          have ht := (Complex.continuous_im.continuousAt.tendsto.comp hm_tend).congr fun _ ↦ rfl
          rwa [← him0] at ht
        obtain ⟨R, hR, hBR, -⟩ := exists_radius_tail_lt B (by norm_num : (0 : ℝ) < 1 / 2)
        have hBR' : 1 / 2 ≤ B.real (Icc (-R) R) := by linarith
        let wseq (j : ℕ) : ℂ := psbArg (tseq (φ j)) A z (mseq (φ j))
        have hw_im_ge : ∀ j, z.im ≤ (wseq j).im :=
          fun j ↦ im_psbArg_ge (htmem (φ j)).1.1 z (hmseq_im (φ j))
        have hα_tend0 : Tendsto (fun j ↦ psbAlphaTilde B (wseq j)) atTop (𝓝 0) := by
          refine squeeze_zero (fun j ↦ (psbAlphaTilde_pos (hz.trans_le (hw_im_ge j))).le)
            (fun j ↦ (psbAlphaTilde_mul_psbBeta_lt_one (htmem (φ j)).1.1 hz
              (hmseq_im (φ j)) (hmseq_fix (φ j))).2) ?_
          simpa using him_tend0.div_const z.im
        have hw_norm_top : Tendsto (fun j ↦ ‖wseq j‖) atTop atTop := by
          rw [Filter.tendsto_atTop]
          intro M
          let ε₀ : ℝ := (1 / 2) / (R + max M 0) ^ 2
          have hε₀ : 0 < ε₀ := by positivity
          filter_upwards [(tendsto_order.mp hα_tend0).2 ε₀ hε₀] with j hj
          by_contra hnot
          push Not at hnot
          have hleM : R + ‖wseq j‖ ≤ R + max M 0 := by
            linarith [hnot.le.trans (le_max_left M 0)]
          have hlb := half_div_sq_le_psbAlphaTilde hR hBR' (hz.trans_le (hw_im_ge j)).ne'
          have h1 : ε₀ ≤ (1 / 2) / (R + ‖wseq j‖) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num)
              (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) hleM 2)
          linarith
        have hm_tend0 : Tendsto (fun j ↦ mseq (φ j)) atTop (𝓝 0) :=
          (tendsto_resolventTransform_zero_of_norm_atTop B hz hw_im_ge hw_norm_top).congr
            fun j ↦ (hmseq_fix (φ j)).symm
        obtain ⟨K, hK, htail⟩ := exists_tail_mul_le γ hγ A (by norm_num : (0 : ℝ) < 1 / 4)
        have hm_small : ∀ᶠ j in atTop, ‖mseq (φ j)‖ ≤ 1 / (2 * K) := by
          have hpos : 0 < 1 / (2 * K) := by positivity
          filter_upwards [(tendsto_order.mp (tendsto_norm_zero.comp hm_tend0)).2 _ hpos] with j hj
          exact hj.le
        let C : ℝ := 4 * γ * K + (R + ‖z‖)
        obtain ⟨j, hj1, hj2⟩ :=
          (hm_small.and (Filter.tendsto_atTop.mp hw_norm_top (‖z‖ + C + 1))).exists
        have hbd := psb_arg_sub_norm_bound (htmem (φ j)).1.1 (htmem (φ j)).1.2 hR hK
          (by norm_num : (0 : ℝ) < 1 / 4) hBR' htail hz (hmseq_im (φ j)) hj1 (hmseq_fix (φ j))
        have htri : ‖wseq j‖ - ‖z‖ ≤ ‖wseq j - z‖ := norm_sub_norm_le (wseq j) z
        dsimp only [wseq, C] at hj2 htri hbd
        linarith
      · exact hpos
    have hK_cont : ContinuousAt (psbIntegral A) mLim :=
      (hasDerivAt_psbIntegral hmLim_im_pos.ne').continuousAt
    have ht_sub : Tendsto (tseq ∘ φ) atTop (𝓝 tLim) := httend.comp hφ_mono.tendsto_atTop
    have hw_tend : Tendsto (fun j ↦ psbArg (tseq (φ j)) A z (mseq (φ j))) atTop
        (𝓝 (psbArg tLim A z mLim)) :=
      tendsto_const_nhds.sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht_sub).mul
        (hK_cont.tendsto.comp hm_tend))
    have hwLim_im : 0 < (psbArg tLim A z mLim).im :=
      hz.trans_le (im_psbArg_ge htLim_mem.1 z hmLim_im_pos)
    have hR_cont : ContinuousAt (resolventTransform B) (psbArg tLim A z mLim) :=
      (MeasureTheory.hasDerivAt_resolventTransform _
        (notMem_image_support_of_im_ne_zero hwLim_im.ne')).continuousAt
    have hfix_lim : mLim = resolventTransform B (psbArg tLim A z mLim) :=
      tendsto_nhds_unique hm_tend
        ((hR_cont.tendsto.comp hw_tend).congr fun j ↦ (hmseq_fix (φ j)).symm)
    exact ⟨htLim_mem, mLim, hmLim_im_pos, hfix_lim⟩
  let U : Set ℝ := interior (S ∪ (Icc 0 γ)ᶜ)
  have hS_sub_U : S ⊆ U := fun t ht ↦ mem_interior_iff_mem_nhds.mpr <| by
    filter_upwards [hS_open_loc t ht] with s hs
    by_cases hs_mem : s ∈ Icc 0 γ
    · exact Or.inl (hs hs_mem)
    · exact Or.inr hs_mem
  have hIcc_sub : Icc 0 γ ⊆ S := by
    by_contra hnot
    obtain ⟨y, hy_Icc, hy_notS⟩ := not_subset.mp hnot
    have hne := isPreconnected_Icc U Sᶜ isOpen_interior hS_closed.isOpen_compl
      (fun x _ ↦ by
        by_cases hx : x ∈ S
        · exact Or.inl (hS_sub_U hx)
        · exact Or.inr hx)
      ⟨0, ⟨le_rfl, hγ⟩, hS_sub_U h0S⟩ ⟨y, hy_Icc, hy_notS⟩
    obtain ⟨x, hx_Icc, hx_U, hx_notS⟩ := hne
    rcases interior_subset hx_U with hxS | hx_notIcc
    · exact hx_notS hxS
    · exact hx_notIcc hx_Icc
  exact (hIcc_sub ⟨hγ, le_rfl⟩).2

/-- Unique upper-half-plane solution `m(z)` (`Im m(z) > 0`) of the Pastur–Silverstein–Bai master
equation `m(z) = m_B(z - γ ∫ u / (1 + u m(z)) dA(u))` for `0 ≤ γ`, Borel probability measures
`A, B` on `ℝ`, and `0 < z.im` (`0` outside that domain). -/
noncomputable def deformedMarchenkoPasturStieltjes (γ : ℝ) (A B : Measure ℝ) (z : ℂ) : ℂ := by
  classical
  exact if h : 0 ≤ γ ∧ IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧ 0 < z.im then
    @Classical.choose _ _ (@exists_psb_fixedPoint γ h.1 A B h.2.1 h.2.2.1 z h.2.2.2)
  else 0

/-- Off-domain default `0` for `deformedMarchenkoPasturStieltjes`. -/
theorem deformedMarchenkoPasturStieltjes_of_not {γ : ℝ} {A B : Measure ℝ} {z : ℂ}
    (h : ¬ (0 ≤ γ ∧ IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧ 0 < z.im)) :
    deformedMarchenkoPasturStieltjes γ A B z = 0 := by
  classical
  simp only [deformedMarchenkoPasturStieltjes, h, ↓reduceDIte]

/-- For `0 ≤ γ`, probability measures `A, B`, and `0 < z.im`,
`0 < (deformedMarchenkoPasturStieltjes γ A B z).im`. -/
theorem im_deformedMarchenkoPasturStieltjes_pos {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    0 < (deformedMarchenkoPasturStieltjes γ A B z).im := by
  classical
  have h : 0 ≤ γ ∧ IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧ 0 < z.im :=
    ⟨hγ, inferInstance, inferInstance, hz⟩
  simp only [deformedMarchenkoPasturStieltjes, h]
  exact (@Classical.choose_spec _
    (fun m : ℂ ↦ 0 < m.im ∧ m = resolventTransform B (psbArg γ A z m))
    (@exists_psb_fixedPoint γ h.1 A B h.2.1 h.2.2.1 z h.2.2.2)).1

/-- **Pastur–Silverstein–Bai fixed-point equation**: for `0 ≤ γ`, probability measures `A, B`, and
`0 < z.im`, `m(z) = m_B(z - γ ∫ u / (1 + u m(z)) dA(u))`. -/
theorem deformedMarchenkoPasturStieltjes_eq {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    deformedMarchenkoPasturStieltjes γ A B z =
      resolventTransform B (z - (γ : ℂ) * ∫ u : ℝ,
        (u : ℂ) / (1 + (u : ℂ) * deformedMarchenkoPasturStieltjes γ A B z) ∂A) := by
  classical
  have h : 0 ≤ γ ∧ IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧ 0 < z.im :=
    ⟨hγ, inferInstance, inferInstance, hz⟩
  have hspec := (@Classical.choose_spec _
    (fun m : ℂ ↦ 0 < m.im ∧ m = resolventTransform B (psbArg γ A z m))
    (@exists_psb_fixedPoint γ h.1 A B h.2.1 h.2.2.1 z h.2.2.2)).2
  have hdef : deformedMarchenkoPasturStieltjes γ A B z =
      @Classical.choose _ _ (@exists_psb_fixedPoint γ h.1 A B h.2.1 h.2.2.1 z h.2.2.2) := by
    unfold deformedMarchenkoPasturStieltjes
    split_ifs
    rfl
  rw [hdef]
  exact hspec

/-- **Uniqueness of the Pastur–Silverstein–Bai solution on `ℂ⁺`**. -/
theorem eq_deformedMarchenkoPasturStieltjes_of_fixedPoint {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {z m : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im)
    (hm : 0 < m.im)
    (hfix : m = resolventTransform B (z - (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * m) ∂A)) :
    m = deformedMarchenkoPasturStieltjes γ A B z :=
  psb_uniqueness hγ hz hm (im_deformedMarchenkoPasturStieltjes_pos hγ hz) hfix
    (deformedMarchenkoPasturStieltjes_eq hγ hz)

/-- **Holomorphicity of `deformedMarchenkoPasturStieltjes`** on the open upper half-plane. -/
theorem differentiableOn_deformedMarchenkoPasturStieltjes {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) :
    DifferentiableOn ℂ (deformedMarchenkoPasturStieltjes γ A B)
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.im := hz₀
  obtain ⟨ψ, hψ_diff, -, hψ_ev⟩ := exists_local_psb_implicit hγ hz₀_pos
    (im_deformedMarchenkoPasturStieltjes_pos (A := A) (B := B) hγ hz₀_pos)
    (deformedMarchenkoPasturStieltjes_eq (A := A) (B := B) hγ hz₀_pos)
  have hslice_diff : DifferentiableAt ℂ (fun z : ℂ ↦ ψ (z, (γ : ℂ))) z₀ :=
    hψ_diff.comp z₀ (differentiableAt_id.prodMk (differentiableAt_const (γ : ℂ)))
  have hslice_cont : Continuous (fun z : ℂ ↦ (z, (γ : ℂ))) :=
    continuous_id.prodMk continuous_const
  have heq : (fun z : ℂ ↦ ψ (z, (γ : ℂ))) =ᶠ[𝓝 z₀] deformedMarchenkoPasturStieltjes γ A B := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz₀,
      hslice_cont.continuousAt.eventually hψ_ev] with z hz hψz
    exact eq_deformedMarchenkoPasturStieltjes_of_fixedPoint hγ hz hψz.1 hψz.2
  exact (hslice_diff.congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-- **Vertical asymptotic at infinity**: `-i y m(i y) → 1` as `y → ∞`. -/
theorem tendsto_neg_I_mul_deformedMarchenkoPasturStieltjes_atTop {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) :
    Tendsto
      (fun y : ℝ ↦ -((y : ℂ) * I) * deformedMarchenkoPasturStieltjes γ A B ((y : ℂ) * I))
      atTop (𝓝 1) := by
  let m (y : ℝ) : ℂ := deformedMarchenkoPasturStieltjes γ A B ((y : ℂ) * I)
  let w (y : ℝ) : ℂ := psbArg γ A ((y : ℂ) * I) (m y)
  obtain ⟨R, hR, hBR, -⟩ := exists_radius_tail_lt B (by norm_num : (0 : ℝ) < 1 / 2)
  have hBR' : 1 / 2 ≤ B.real (Icc (-R) R) := by linarith
  have hw_im_ge : ∀ {y : ℝ}, 0 < y → y ≤ (w y).im := fun {y} hy ↦ by
    have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
    simpa using im_psbArg_ge hγ ((y : ℂ) * I) (im_deformedMarchenkoPasturStieltjes_pos hγ hz)
  have hm_norm : ∀ {y : ℝ}, 0 < y → ‖m y‖ ≤ y⁻¹ := fun {y} hy ↦ by
    have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
    have hfix : m y = resolventTransform B (w y) := deformedMarchenkoPasturStieltjes_eq hγ hz
    have hw_pos : 0 < (w y).im := hy.trans_le (hw_im_ge hy)
    rw [hfix]
    have hle := MeasureTheory.norm_resolventTransform_le (μ := B) hw_pos.ne'
    rw [probReal_univ, mul_one, abs_of_pos hw_pos] at hle
    exact hle.trans (inv_anti₀ hy (hw_im_ge hy))
  have hw_asymp : Tendsto (fun y : ℝ ↦ w y / ((y : ℂ) * I)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min (1 / 4) (ε / 8)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ ε / 8 := min_le_right _ _
    obtain ⟨K, hK, htail⟩ := exists_tail_mul_le γ hγ A hδ
    let C : ℝ := 4 * γ * K + 4 * δ * R
    filter_upwards [eventually_gt_atTop (max (2 * K) (2 * C / ε + 1))] with y hy
    have hyK : 2 * K < y := (le_max_left _ _).trans_lt hy
    have hyC : 2 * C / ε + 1 < y := (le_max_right _ _).trans_lt hy
    have hy_pos : 0 < y := (by positivity : 0 < 2 * K).trans hyK
    have hz : 0 < ((y : ℂ) * I).im := by simpa using hy_pos
    have hm_le : ‖m y‖ ≤ 1 / (2 * K) :=
      (hm_norm hy_pos).trans (by rw [one_div]; exact inv_anti₀ (by positivity) hyK.le)
    have hbd := psb_arg_sub_norm_bound hγ le_rfl hR hK hδ hBR' htail hz
      (im_deformedMarchenkoPasturStieltjes_pos hγ hz) hm_le
      (deformedMarchenkoPasturStieltjes_eq hγ hz)
    have hnorm_yI : ‖(y : ℂ) * I‖ = y := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos, norm_I, mul_one]
    rw [hnorm_yI] at hbd
    have hhalf : (1 / 2) * ‖w y - (y : ℂ) * I‖ ≤ (1 - 2 * δ) * ‖w y - (y : ℂ) * I‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hw_sub_le : ‖w y - (y : ℂ) * I‖ ≤ C + (ε / 2) * y := by
      dsimp only [C]; nlinarith
    have hyI_ne : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne') I_ne_zero
    rw [dist_eq_norm, div_sub_one hyI_ne, norm_div, hnorm_yI, div_lt_iff₀ hy_pos]
    have hCy : C < (ε / 2) * y := by
      have h1 : 2 * C < ε * y := by
        have := (div_lt_iff₀ hε).mp (by linarith : 2 * C / ε < y)
        linarith
      linarith
    linarith
  have hlim : Tendsto
      (fun y : ℝ ↦ ∫ τ : ℝ, -((y : ℂ) * I) * resolvent (R := ℝ) (w y) τ ∂B)
      atTop (𝓝 (∫ _ : ℝ, (1 : ℂ) ∂B)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hw_pos : 0 < (w y).im := hy.trans_le (hw_im_ge hy)
      exact (continuous_const.mul
        (Complex.continuous_resolvent_real hw_pos.ne')).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hw_pos : 0 < (w y).im := hy.trans_le (hw_im_ge hy)
      refine ae_of_all _ fun τ ↦ ?_
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
        norm_I, mul_one]
      have hres : ‖resolvent (R := ℝ) (w y) τ‖ ≤ y⁻¹ := by
        have h1 := Complex.norm_resolvent_real_le (w y) τ hw_pos.ne'
        rw [abs_of_pos hw_pos] at h1
        exact h1.trans (inv_anti₀ hy (hw_im_ge hy))
      exact (mul_le_mul_of_nonneg_left hres hy.le).trans_eq (mul_inv_cancel₀ hy.ne')
    · refine ae_of_all _ fun τ ↦ ?_
      have hτ_zero : Tendsto (fun y : ℝ ↦ (τ : ℂ) / ((y : ℂ) * I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h0 : Tendsto (fun y : ℝ ↦ ‖(τ : ℂ)‖ * y⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.const_mul ‖(τ : ℂ)‖
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hy, norm_I, mul_one, div_eq_mul_inv]
      have hinv := (hw_asymp.sub hτ_zero).inv₀ (by norm_num : (1 : ℂ) - 0 ≠ 0)
      rw [sub_zero, inv_one] at hinv
      refine hinv.congr' (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, div_sub_div_same, inv_div]
      calc (y : ℂ) * I / (w y - (τ : ℂ)) = -((y : ℂ) * I) / ((τ : ℂ) - w y) := by
            rw [← neg_sub (τ : ℂ) (w y), div_neg, neg_div]
        _ = -((y : ℂ) * I) * ((τ : ℂ) - w y)⁻¹ := div_eq_mul_inv _ _
  rw [integral_const, probReal_univ, Complex.real_smul, ofReal_one, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
  have hfix : m y = resolventTransform B (w y) := deformedMarchenkoPasturStieltjes_eq hγ hz
  rw [show deformedMarchenkoPasturStieltjes γ A B ((y : ℂ) * I) = m y from rfl, hfix,
    resolventTransform_apply, ← integral_const_mul]

private theorem existsUnique_deformedMPMeasure {γ : ℝ} (hγ : 0 ≤ γ) (A B : Measure ℝ)
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → resolventTransform μ z = deformedMarchenkoPasturStieltjes γ A B z :=
  existsUnique_isProbabilityMeasure_resolventTransform_eq
    (differentiableOn_deformedMarchenkoPasturStieltjes hγ)
    (fun _ hz ↦ (im_deformedMarchenkoPasturStieltjes_pos hγ hz).le)
    (tendsto_neg_I_mul_deformedMarchenkoPasturStieltjes_atTop hγ)

/-- **Deformed Marchenko–Pastur probability measure** associated with aspect ratio `γ ≥ 0` and
Borel probability measures `A, B` on `ℝ` (`0` outside `0 ≤ γ ∧ IsProbabilityMeasure A ∧
IsProbabilityMeasure B`). -/
noncomputable def deformedMarchenkoPasturMeasure (γ : ℝ) (A B : Measure ℝ) : Measure ℝ := by
  classical
  exact if h : 0 ≤ γ ∧ IsProbabilityMeasure A ∧ IsProbabilityMeasure B then
    @Classical.choose _ _ (@existsUnique_deformedMPMeasure γ h.1 A B h.2.1 h.2.2)
  else 0

/-- Off-domain default `0` for `deformedMarchenkoPasturMeasure`. -/
theorem deformedMarchenkoPasturMeasure_of_not {γ : ℝ} {A B : Measure ℝ}
    (h : ¬ (0 ≤ γ ∧ IsProbabilityMeasure A ∧ IsProbabilityMeasure B)) :
    deformedMarchenkoPasturMeasure γ A B = 0 := by
  classical
  simp only [deformedMarchenkoPasturMeasure, h, ↓reduceDIte]

/-- For `0 ≤ γ` and probability measures `A, B`, `deformedMarchenkoPasturMeasure γ A B` is a Borel
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_deformedMarchenkoPasturMeasure {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) :
    IsProbabilityMeasure (deformedMarchenkoPasturMeasure γ A B) := by
  classical
  have h : 0 ≤ γ ∧ IsProbabilityMeasure A ∧ IsProbabilityMeasure B :=
    ⟨hγ, inferInstance, inferInstance⟩
  simp only [deformedMarchenkoPasturMeasure, h]
  exact (@Classical.choose_spec _ _ (@existsUnique_deformedMPMeasure γ h.1 A B h.2.1 h.2.2)).1.1

/-- On `ℂ⁺`, the resolvent transform of `deformedMarchenkoPasturMeasure γ A B` equals
`deformedMarchenkoPasturStieltjes γ A B`. -/
theorem resolventTransform_deformedMarchenkoPasturMeasure {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (deformedMarchenkoPasturMeasure γ A B) z =
      deformedMarchenkoPasturStieltjes γ A B z := by
  classical
  have h : 0 ≤ γ ∧ IsProbabilityMeasure A ∧ IsProbabilityMeasure B :=
    ⟨hγ, inferInstance, inferInstance⟩
  simp only [deformedMarchenkoPasturMeasure, h]
  exact (@Classical.choose_spec _ _
    (@existsUnique_deformedMPMeasure γ h.1 A B h.2.1 h.2.2)).1.2 z hz

/-- **Pastur–Silverstein–Bai resolvent equation for `deformedMarchenkoPasturMeasure`**: for `0 ≤ γ`,
probability measures `A, B`, and `0 < z.im`, the resolvent transform `m(z)` of
`deformedMarchenkoPasturMeasure γ A B` satisfies
`m(z) = m_B(z - γ ∫ u / (1 + u m(z)) dA(u))`. -/
theorem resolventTransform_deformedMarchenkoPasturMeasure_eq {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (deformedMarchenkoPasturMeasure γ A B) z =
      resolventTransform B (z - (γ : ℂ) * ∫ u : ℝ,
        (u : ℂ) /
          (1 + (u : ℂ) * resolventTransform (deformedMarchenkoPasturMeasure γ A B) z) ∂A) := by
  rw [resolventTransform_deformedMarchenkoPasturMeasure hγ hz]
  exact deformedMarchenkoPasturStieltjes_eq hγ hz

/-- **Uniqueness of the deformed Marchenko–Pastur probability law**: any Borel probability measure
`F` on `ℝ` whose resolvent transform satisfies the Pastur–Silverstein–Bai equation on `ℂ⁺` equals
`deformedMarchenkoPasturMeasure γ A B`. -/
theorem eq_deformedMarchenkoPasturMeasure_of_fixedPoint {γ : ℝ} {A B F : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] [IsProbabilityMeasure F] (hγ : 0 ≤ γ)
    (hfix : ∀ z : ℂ, 0 < z.im →
      resolventTransform F z =
        resolventTransform B (z - (γ : ℂ) * ∫ u : ℝ,
          (u : ℂ) / (1 + (u : ℂ) * resolventTransform F z) ∂A)) :
    F = deformedMarchenkoPasturMeasure γ A B := by
  have := isProbabilityMeasure_deformedMarchenkoPasturMeasure (A := A) (B := B) hγ
  refine Measure.ext_of_resolventTransform fun z hz ↦ ?_
  rw [resolventTransform_deformedMarchenkoPasturMeasure hγ hz]
  exact eq_deformedMarchenkoPasturStieltjes_of_fixedPoint hγ hz
    (MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero F) hz) (hfix z hz)

/-- At aspect ratio `γ = 0`, `deformedMarchenkoPasturMeasure 0 A B` reduces to the baseline law
`B`. -/
@[simp, grind =] theorem deformedMarchenkoPasturMeasure_zero_left (A B : Measure ℝ)
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] :
    deformedMarchenkoPasturMeasure 0 A B = B :=
  (eq_deformedMarchenkoPasturMeasure_of_fixedPoint le_rfl fun z _ ↦ by simp).symm

/-- When `A = Measure.dirac 0`, `deformedMarchenkoPasturMeasure γ (Measure.dirac 0) B` reduces to
the baseline law `B`. -/
theorem deformedMarchenkoPasturMeasure_dirac_zero_left {γ : ℝ} (hγ : 0 ≤ γ) (B : Measure ℝ)
    [IsProbabilityMeasure B] :
    deformedMarchenkoPasturMeasure γ (Measure.dirac 0) B = B :=
  (eq_deformedMarchenkoPasturMeasure_of_fixedPoint hγ fun z _ ↦ by simp).symm

/-- When `B = Measure.dirac 0` and `A` is a compactly supported nonnegative probability measure,
`deformedMarchenkoPasturMeasure γ A (Measure.dirac 0)` coincides with the undeformed companion
Marchenko–Pastur law `generalizedCompanionMPMeasure γ A`. -/
theorem deformedMarchenkoPasturMeasure_dirac_zero_right {γ : ℝ} (hγ : 0 ≤ γ) {A : Measure ℝ}
    (hA : IsCompactNonnegProbMeasure A) :
    deformedMarchenkoPasturMeasure γ A (Measure.dirac 0) = generalizedCompanionMPMeasure γ A := by
  have := hA.isProbabilityMeasure
  have := isProbabilityMeasure_generalizedCompanionMPMeasure hγ hA
  refine (eq_deformedMarchenkoPasturMeasure_of_fixedPoint hγ fun z hz ↦ ?_).symm
  rw [resolventTransform_generalizedCompanionMPMeasure hγ hA hz, resolventTransform_dirac,
    resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
  have hfp := neg_inv_generalizedCompanionMPStieltjes_eq hγ hA hz
  rw [← hfp]
  simp

end DeformedMarchenkoPastur

end ProbabilityTheory
