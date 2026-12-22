/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SakhanenkoQuantile.CramerTilt
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Concentration.KmtQuantileCoupling
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Reflection Invariance, Fourier Density, and Sakhanenko 1D Quantile Inequality

This module establishes reflection invariance (`x ↦ -x`), Fourier-inversion densities and
atomlessness for smooth Sakhanenko sums, and Sakhanenko's one-dimensional quantile-coupling
deviation inequality on the moderate-deviation window.

## Main declarations

* `ProbabilityTheory.HasSakhanenkoCond.neg`, `ProbabilityTheory.IsSakhanenkoSum.neg`,
  `ProbabilityTheory.finsetSumLaw_map_neg`, `ProbabilityTheory.IsSmoothSakhanenkoSum.neg`:
  reflection invariance under `x ↦ -x` for Sakhanenko summands, sum laws, and smooth
  Sakhanenko sums.
* `ProbabilityTheory.IsSmoothSakhanenkoSum.eq_withDensity_charFunDensity_finsetSumLaw`,
  `ProbabilityTheory.IsSmoothSakhanenkoSum.nullSingletonClass_finsetSumLaw`:
  $L^1$ Fourier inversion density and atomlessness of `finsetSumLaw μ` for smooth Sakhanenko
  sums.
* `ProbabilityTheory.IsSmoothSakhanenkoSum.cdf_quantile_finsetSumLaw`,
  `ProbabilityTheory.IsSmoothSakhanenkoSum.cdf_upperQuantile_finsetSumLaw`,
  `ProbabilityTheory.IsSmoothSakhanenkoSum.map_quantile_cdf_gaussianReal_finsetSumLaw`,
  `ProbabilityTheory.IsSmoothSakhanenkoSum.map_upperQuantile_cdf_gaussianReal_finsetSumLaw`:
  exact CDF inversion on `(0, 1)` and inverse-transform coupling from `gaussianReal 0 Bsq`
  to `finsetSumLaw μ` for both the lower and upper quantile functions.
* `ProbabilityTheory.sakhanenko_cdf_eq_dev_of_abs_le_two_mul`,
  `ProbabilityTheory.sakhanenko_median_dev_le`: constant-free Berry–Esseen CDF comparison on
  `|x| ≤ 2 * B` and explicit median deviation bound.
* `ProbabilityTheory.sakhanenko_cdf_eq_dev_le_one`,
  `ProbabilityTheory.sakhanenko_cdf_eq_dev_le`,
  `ProbabilityTheory.sakhanenko_quantile_dev_le`: Sakhanenko's 1D moderate-deviation quantile
  coupling inequality with universal absolute constants independent of `n`, `μ`, `lam`, and `mu`.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Reflection Invariance (`x ↦ -x`) -/

section Reflection

/-- Negating a random variable (`x ↦ -x`) preserves `HasSakhanenkoCond ν lam`. -/
theorem HasSakhanenkoCond.neg {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) :
    HasSakhanenkoCond (ν.map (fun x : ℝ ↦ -x)) lam := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hm : Measurable (fun x : ℝ ↦ -x) := measurable_neg
  have hprob : IsProbabilityMeasure (ν.map (fun x : ℝ ↦ -x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hmean : ∫ y, y ∂(ν.map (fun x : ℝ ↦ -x)) = 0 := by
    rw [integral_map hm.aemeasurable
      (measurable_id' : Measurable fun y : ℝ ↦ y).aestronglyMeasurable,
      integral_neg, h.integral_id, neg_zero]
  have hsq : ∫ y, y ^ 2 ∂(ν.map (fun x : ℝ ↦ -x)) = ∫ x, x ^ 2 ∂ν := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    simp only [neg_sq]
  have hint : Integrable (fun y : ℝ ↦ |y| ^ 3 * Real.exp (lam * |y|))
      (ν.map (fun x : ℝ ↦ -x)) := by
    refine (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr ?_
    simpa only [Function.comp_def, abs_neg] using h.integrable_abs_cube_exp
  have hmom : ∫ y, |y| ^ 3 * Real.exp (lam * |y|) ∂(ν.map (fun x : ℝ ↦ -x)) =
      ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    simp only [abs_neg]
  refine (hasSakhanenkoCond_def _ _).mpr ⟨h.lam_pos, hprob, hmean, ?_, hint, ?_⟩
  · rw [hsq]; exact h.integral_sq_pos
  · rw [hmom, hsq]; exact h.moment_le

/-- Reflecting every coordinate law preserves `IsSakhanenkoSum μ lam`. -/
theorem IsSakhanenkoSum.neg {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ}
    (h : IsSakhanenkoSum μ lam) :
    IsSakhanenkoSum (fun i ↦ (μ i).map (fun x : ℝ ↦ -x)) lam :=
  (isSakhanenkoSum_def _ _).mpr ⟨h.lam_pos, h.n_pos, fun i ↦ (h.cond i).neg⟩

/-- Reflecting the sum law `finsetSumLaw μ` equals the sum law of the reflected marginals. -/
theorem finsetSumLaw_map_neg {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (finsetSumLaw μ).map (fun x : ℝ ↦ -x) =
      finsetSumLaw (fun i ↦ (μ i).map (fun x : ℝ ↦ -x)) := by
  have hneg : (fun x : ℝ ↦ -x) = fun x : ℝ ↦ (-1 : ℝ) * x := by ext x; ring
  rw [hneg, ← IsSakhanenkoSum.finsetSumLaw_smul μ (-1)]

private lemma tilted_map_neg (ν : Measure ℝ) (h : ℝ) :
    (ν.map (fun x : ℝ ↦ -x)).tilted (h * ·) =
      (ν.tilted ((-h) * ·)).map (fun x : ℝ ↦ -x) := by
  have hm : Measurable (fun x : ℝ ↦ -x) := measurable_neg
  have hZ : ∫ y, Real.exp (h * y) ∂(ν.map (fun x : ℝ ↦ -x)) =
      ∫ x, Real.exp ((-h) * x) ∂ν := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mul_neg, neg_mul]
  refine Measure.ext fun s hs ↦ ?_
  rw [tilted_apply' _ _ hs, Measure.map_apply hm hs, tilted_apply' _ _ (hm hs),
    setLIntegral_map hs (by fun_prop) hm, hZ]
  refine setLIntegral_congr_fun (hm hs) fun x _ ↦ ?_
  congr 2; rw [mul_neg, neg_mul]

/-- Reflecting every coordinate law preserves `IsSmoothSakhanenkoSum μ lam mu` with the same
parameters `lam` and `mu`. -/
theorem IsSmoothSakhanenkoSum.neg {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ}
    (h : IsSmoothSakhanenkoSum μ lam mu) :
    IsSmoothSakhanenkoSum (fun i ↦ (μ i).map (fun x : ℝ ↦ -x)) lam mu := by
  obtain ⟨hs, hmu, hcf⟩ := (isSmoothSakhanenkoSum_def _ _ _).mp h
  have _ : ∀ i, IsProbabilityMeasure (μ i) := hs.isProbabilityMeasure_coord
  refine (isSmoothSakhanenkoSum_def _ _ _).mpr ⟨hs.neg, hmu, fun ε hε ht hht ↦ ?_⟩
  have hlaw_neg : finsetSumLaw (fun i ↦ (μ i).map (fun x : ℝ ↦ -x)) =
      (finsetSumLaw μ).map (fun x : ℝ ↦ -x) := (finsetSumLaw_map_neg μ).symm
  have htil_eq :
      (finsetSumLaw (fun i ↦ (μ i).map (fun x : ℝ ↦ -x))).tilted (ht * ·) =
        ((finsetSumLaw μ).tilted ((-ht) * ·)).map (fun x : ℝ ↦ -x) := by
    rw [hlaw_neg, tilted_map_neg]
  have hcf_eq : ∀ t : ℝ,
      charFun ((finsetSumLaw (fun i ↦ (μ i).map (fun x : ℝ ↦ -x))).tilted (ht * ·)) t =
        charFun ((finsetSumLaw μ).tilted ((-ht) * ·)) (-t) := fun t ↦ by
    have hneg : (fun x : ℝ ↦ -x) = fun x : ℝ ↦ (-1 : ℝ) * x := by ext x; ring
    rw [htil_eq, hneg, IsSmoothSakhanenkoSum.charFun_map_mul]
    congr 1; ring
  have hvar_eq : ∫ x, x ^ 2 ∂finsetSumLaw (fun i ↦ (μ i).map (fun x : ℝ ↦ -x)) =
      ∫ x, x ^ 2 ∂finsetSumLaw μ := by
    rw [hlaw_neg, integral_map measurable_neg.aemeasurable (by fun_prop)]
    simp only [neg_sq]
  have hmap_vol : Measure.map (fun t : ℝ ↦ -t) volume = volume := by
    have hneg : (fun t : ℝ ↦ -t) = fun t : ℝ ↦ (-1 : ℝ) * t := by ext t; ring
    rw [hneg, Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hset_meas : MeasurableSet {u : ℝ | ε < |u|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hset_pre : (fun t : ℝ ↦ -t) ⁻¹' {u : ℝ | ε < |u|} = {t : ℝ | ε < |t|} := by
    ext t; simp only [mem_preimage, mem_ofPred_eq, abs_neg]
  have hlint_cov :
      ∫⁻ t in {t : ℝ | ε < |t|},
          ‖charFun ((finsetSumLaw μ).tilted ((-ht) * ·)) (-t)‖ₑ ∂volume =
        ∫⁻ u in {u : ℝ | ε < |u|},
          ‖charFun ((finsetSumLaw μ).tilted ((-ht) * ·)) u‖ₑ ∂volume := by
    have h1 := setLIntegral_map (μ := volume)
      (f := fun u : ℝ ↦ ‖charFun ((finsetSumLaw μ).tilted ((-ht) * ·)) u‖ₑ)
      hset_meas (by fun_prop) measurable_neg
    rw [hmap_vol, hset_pre] at h1
    exact h1.symm
  simp_rw [hcf_eq]
  rw [hlint_cov, hvar_eq]
  exact hcf ε hε (-ht) (by rwa [abs_neg])

end Reflection

/-! ### Fourier Inversion Density and Atomlessness -/

section SmoothDensity

/-- A smooth Sakhanenko sum law `finsetSumLaw μ` admits the continuous bounded Fourier-inversion
density `charFunDensity (finsetSumLaw μ)` with respect to Lebesgue measure. -/
theorem IsSmoothSakhanenkoSum.eq_withDensity_charFunDensity_finsetSumLaw
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) :
    finsetSumLaw μ =
      volume.withDensity fun x ↦ ENNReal.ofReal ((finsetSumLaw μ).charFunDensity x) := by
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  have h0 : |(0 : ℝ)| < lam := by simpa using hs.1.lam_pos
  have hint : Integrable (charFun (finsetSumLaw μ)) volume := by
    have h := hs.integrable_charFun_tilted h0
    have hzero : ((fun x : ℝ ↦ (0 : ℝ) * x) : ℝ → ℝ) = 0 := by ext x; simp
    rwa [hzero, tilted_zero] at h
  exact Measure.eq_withDensity_charFunDensity hint

/-- Every smooth Sakhanenko sum law `finsetSumLaw μ` is atomless (`NullSingletonClass`). -/
theorem IsSmoothSakhanenkoSum.nullSingletonClass_finsetSumLaw
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) :
    NullSingletonClass (finsetSumLaw μ) :=
  ⟨fun x ↦ by
    rw [hs.eq_withDensity_charFunDensity_finsetSumLaw]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- Exact right-inverse property for the lower quantile of a smooth Sakhanenko sum law on
`(0, 1)`. -/
theorem IsSmoothSakhanenkoSum.cdf_quantile_finsetSumLaw
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    cdf (finsetSumLaw μ) ((finsetSumLaw μ).quantile t) = t := by
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  have _ : NullSingletonClass (finsetSumLaw μ) := hs.nullSingletonClass_finsetSumLaw
  exact Measure.cdf_quantile_of_noAtoms (finsetSumLaw μ) ht.1 ht.2

/-- Exact right-inverse property for the upper quantile of a smooth Sakhanenko sum law on
`(0, 1)`. -/
theorem IsSmoothSakhanenkoSum.cdf_upperQuantile_finsetSumLaw
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    cdf (finsetSumLaw μ) ((finsetSumLaw μ).upperQuantile t) = t := by
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  have _ : NullSingletonClass (finsetSumLaw μ) := hs.nullSingletonClass_finsetSumLaw
  refine le_antisymm ?_ (Measure.le_cdf_upperQuantile (finsetSumLaw μ) ht.2)
  rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _))]
  exact Measure.measureReal_Iio_upperQuantile_le (finsetSumLaw μ) ht.1

/-- Pushing the variance-matched centered Gaussian law through
`(finsetSumLaw μ).quantile ∘ cdf (gaussianReal 0 Bsq.toNNReal)` yields `finsetSumLaw μ`. -/
theorem IsSmoothSakhanenkoSum.map_quantile_cdf_gaussianReal_finsetSumLaw
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    (gaussianReal 0 Bsq.toNNReal).map
        (fun y ↦ (finsetSumLaw μ).quantile (cdf (gaussianReal 0 Bsq.toNNReal) y)) =
      finsetSumLaw μ := by
  intro Bsq
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  have hBsq_ne : Bsq.toNNReal ≠ 0 := by
    intro h0
    have hle : Bsq ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith [hs.1.integral_sq_finsetSumLaw_pos]
  exact map_quantile_cdf_gaussianReal (finsetSumLaw μ) hBsq_ne

/-- Pushing the variance-matched centered Gaussian law through
`(finsetSumLaw μ).upperQuantile ∘ cdf (gaussianReal 0 Bsq.toNNReal)` yields `finsetSumLaw μ`. -/
theorem IsSmoothSakhanenkoSum.map_upperQuantile_cdf_gaussianReal_finsetSumLaw
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    (gaussianReal 0 Bsq.toNNReal).map
        (fun y ↦ (finsetSumLaw μ).upperQuantile (cdf (gaussianReal 0 Bsq.toNNReal) y)) =
      finsetSumLaw μ := by
  intro Bsq
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  have hBsq_ne : Bsq.toNNReal ≠ 0 := by
    intro h0
    have hle : Bsq ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith [hs.1.integral_sq_finsetSumLaw_pos]
  exact map_upperQuantile_cdf_gaussianReal (finsetSumLaw μ) hBsq_ne

end SmoothDensity

/-! ### Sakhanenko 1D Quantile Deviation Inequality -/

section QuantileInequality

private lemma gaussianReal_cdf_diff_ge {a b : ℝ} (hab : a ≤ b) (ha : -3 ≤ a) (hb : b ≤ 3) :
    (b - a) / 1000 ≤ cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a := by
  have hderiv : ∀ s ∈ Icc a b,
      HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) t - t / 1000)
        (gaussianPDFReal 0 1 s - 1 / 1000) s := fun s _ ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s).sub
      ((hasDerivAt_id s).div_const 1000)
  have hmono : MonotoneOn (fun t ↦ cdf (gaussianReal 0 1) t - t / 1000) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [(hderiv s (interior_subset hs)).deriv]
    have hs3 : |s| ≤ 3 := abs_le.mpr
      ⟨by linarith [(interior_subset hs).1], by linarith [(interior_subset hs).2]⟩
    linarith [inv_thousand_le_gaussianPDFReal_of_abs_le_three hs3]
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  linarith

private lemma finsetSumLaw_berry_esseen_le_of_pos {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ}
    (hs : IsSakhanenkoSum μ lam) (x : ℝ) :
    let Bsq : ℝ := ∫ z, z ^ 2 ∂finsetSumLaw μ
    let B : ℝ := Real.sqrt Bsq
    |cdf (finsetSumLaw μ) x - cdf (gaussianReal 0 1) (x / B)| ≤
      27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20 / (lam * B) := by
  intro Bsq B
  have hlam : 0 < lam := hs.lam_pos
  have _ : ∀ i, IsProbabilityMeasure (μ i) := hs.isProbabilityMeasure_coord
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.isProbabilityMeasure_sum
  let μ' : Fin n → Measure ℝ := fun i ↦ (μ i).map (fun z : ℝ ↦ lam * z)
  have hs' : IsSakhanenkoSum μ' 1 := by
    simpa only [div_self hlam.ne'] using hs.smul hlam
  have hlaw' : finsetSumLaw μ' = (finsetSumLaw μ).map (fun z : ℝ ↦ lam * z) :=
    IsSakhanenkoSum.finsetSumLaw_smul μ lam
  have hBsq' : ∫ z, z ^ 2 ∂finsetSumLaw μ' = lam ^ 2 * Bsq := by
    rw [hlaw', integral_map (measurable_const_mul lam).aemeasurable (by fun_prop)]
    simp_rw [mul_pow, integral_const_mul]; rfl
  have hB' : Real.sqrt (∫ z, z ^ 2 ∂finsetSumLaw μ') = lam * B := by
    rw [hBsq', Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  have hcdf' : cdf (finsetSumLaw μ') (lam * x) = cdf (finsetSumLaw μ) x := by
    rw [hlaw', Measure.cdf_map (finsetSumLaw μ) (fun z : ℝ ↦ lam * z)
      (measurable_const_mul lam).aemeasurable]
    have hpre : (fun z : ℝ ↦ lam * z) ⁻¹' Iic (lam * x) = Iic x := by
      ext z; simp only [mem_preimage, mem_Iic]
      exact ⟨fun h ↦ le_of_mul_le_mul_left h hlam, fun h ↦ mul_le_mul_of_nonneg_left h hlam.le⟩
    rw [hpre, ← cdf_eq_real]
  have hdiv : (lam * x) / Real.sqrt (∫ z, z ^ 2 ∂finsetSumLaw μ') = x / B := by
    rw [hB', mul_div_mul_left _ _ hlam.ne']
  have hbe := finsetSumLaw_berry_esseen_le hs' (lam * x)
  dsimp only at hbe
  rwa [hcdf', hdiv, hB'] at hbe

/-- Constant-free Berry–Esseen quantile-deviation bound on the central window `|x| ≤ 2 * B`:
whenever `cdf (finsetSumLaw μ) x = cdf (gaussianReal 0 Bsq.toNNReal) y` and
`2000 * Cbe ≤ lam * B`, one has `|x - y| ≤ 1000 * Cbe / lam`. -/
theorem sakhanenko_cdf_eq_dev_of_abs_le_two_mul {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ}
    (hs : IsSakhanenkoSum μ lam) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    let B : ℝ := Real.sqrt Bsq
    let Cbe : ℝ := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20
    2000 * Cbe ≤ lam * B →
    ∀ {x y : ℝ},
      cdf (finsetSumLaw μ) x = cdf (gaussianReal 0 Bsq.toNNReal) y →
      |x| ≤ 2 * B →
      |x - y| ≤ 1000 * Cbe / lam := by
  intro Bsq B Cbe hB_big x y hcdf hx_le
  have hlam : 0 < lam := hs.lam_pos
  have hBsq_pos : 0 < Bsq := hs.integral_sq_finsetSumLaw_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq_pos
  have hBsq_ne : Bsq.toNNReal ≠ 0 := by
    intro h0
    linarith [Real.toNNReal_eq_zero.mp h0]
  have hlamB_pos : 0 < lam * B := mul_pos hlam hB_pos
  have hCbe_le : Cbe / (lam * B) ≤ 1 / 2000 := by
    rw [div_le_iff₀ hlamB_pos]
    linarith
  have hcdf_g : cdf (gaussianReal 0 Bsq.toNNReal) y = cdf (gaussianReal 0 1) (y / B) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hBsq_ne y, sub_zero,
      Real.coe_toNNReal Bsq hBsq_pos.le]
  have hbe := finsetSumLaw_berry_esseen_le_of_pos hs x
  dsimp only at hbe
  rw [hcdf, hcdf_g] at hbe
  have hxB : |x / B| ≤ 2 := by
    rw [abs_div, abs_of_pos hB_pos, div_le_iff₀ hB_pos]
    exact hx_le
  have hxB_lo : -2 ≤ x / B := (abs_le.mp hxB).1
  have hxB_hi : x / B ≤ 2 := (abs_le.mp hxB).2
  have hyB_lo : -3 ≤ y / B := by
    by_contra hlt
    have hy3 : y / B ≤ -3 := (not_le.mp hlt).le
    have hc1 : cdf (gaussianReal 0 1) (y / B) ≤ cdf (gaussianReal 0 1) (-3) :=
      monotone_cdf _ hy3
    have hc2 : cdf (gaussianReal 0 1) (-2) ≤ cdf (gaussianReal 0 1) (x / B) :=
      monotone_cdf _ hxB_lo
    have hdiff := gaussianReal_cdf_diff_ge (by norm_num : (-3 : ℝ) ≤ -2) le_rfl (by norm_num)
    have hsub := (abs_le.mp hbe).1
    linarith
  have hyB_hi : y / B ≤ 3 := by
    by_contra hlt
    have hy3 : 3 ≤ y / B := (not_le.mp hlt).le
    have hc1 : cdf (gaussianReal 0 1) (x / B) ≤ cdf (gaussianReal 0 1) 2 :=
      monotone_cdf _ hxB_hi
    have hc2 : cdf (gaussianReal 0 1) 3 ≤ cdf (gaussianReal 0 1) (y / B) :=
      monotone_cdf _ hy3
    have hdiff := gaussianReal_cdf_diff_ge (by norm_num : (2 : ℝ) ≤ 3) (by norm_num) le_rfl
    have hsub := (abs_le.mp hbe).2
    linarith
  have hdiv_le : |x / B - y / B| / 1000 ≤ Cbe / (lam * B) := by
    rcases le_total (x / B) (y / B) with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      have hdiff := gaussianReal_cdf_diff_ge hxy (by linarith) hyB_hi
      linarith [(abs_le.mp hbe).2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hdiff := gaussianReal_cdf_diff_ge hyx hyB_lo (by linarith)
      linarith [(abs_le.mp hbe).1]
  have habs_eq : |x - y| / B = |x / B - y / B| := by
    rw [← sub_div, abs_div, abs_of_pos hB_pos]
  rw [← habs_eq] at hdiv_le
  have hmul : (|x - y| / B / 1000) * (1000 * B) ≤ (Cbe / (lam * B)) * (1000 * B) :=
    mul_le_mul_of_nonneg_right hdiv_le (by positivity)
  have hL : (|x - y| / B / 1000) * (1000 * B) = |x - y| := by
    field_simp [hB_pos.ne']
  have hR : (Cbe / (lam * B)) * (1000 * B) = 1000 * Cbe / lam := by
    field_simp [hlam.ne', hB_pos.ne']
  linarith

/-- Explicit constant-free median deviation bound for smooth Sakhanenko sums: when
`2000 * Cbe ≤ lam * B`, both `(finsetSumLaw μ).quantile (1 / 2)` and
`(finsetSumLaw μ).upperQuantile (1 / 2)` have absolute value at most `1000 * Cbe / lam`. -/
theorem sakhanenko_median_dev_le {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    let B : ℝ := Real.sqrt Bsq
    let Cbe : ℝ := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20
    2000 * Cbe ≤ lam * B →
    |(finsetSumLaw μ).quantile (1 / 2)| ≤ 1000 * Cbe / lam ∧
      |(finsetSumLaw μ).upperQuantile (1 / 2)| ≤ 1000 * Cbe / lam := by
  intro Bsq B Cbe hB_big
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  have hlam : 0 < lam := hs.1.lam_pos
  have hBsq_pos : 0 < Bsq := hs.1.integral_sq_finsetSumLaw_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq_pos
  have hBsq_ne : Bsq.toNNReal ≠ 0 := by
    intro h0
    linarith [Real.toNNReal_eq_zero.mp h0]
  have hCbe_le : Cbe / (lam * B) ≤ 1 / 2000 := by
    rw [div_le_iff₀ (mul_pos hlam hB_pos)]
    linarith
  have hbe_hi := (abs_le.mp (finsetSumLaw_berry_esseen_le_of_pos hs.1 (2 * B))).1
  have hbe_lo := (abs_le.mp (finsetSumLaw_berry_esseen_le_of_pos hs.1 (-2 * B))).2
  rw [show (2 * B) / B = 2 by field_simp [hB_pos.ne']] at hbe_hi
  rw [show (-2 * B) / B = -2 by field_simp [hB_pos.ne']] at hbe_lo
  have hd_hi := gaussianReal_cdf_diff_ge (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) (by norm_num)
  have hd_lo := gaussianReal_cdf_diff_ge (by norm_num : (-2 : ℝ) ≤ 0) (by norm_num) (by norm_num)
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hd_hi hd_lo
  have hcdf_lt : cdf (finsetSumLaw μ) (-2 * B) < 1 / 2 := by linarith
  have hcdf_gt : 1 / 2 < cdf (finsetSumLaw μ) (2 * B) := by linarith
  obtain ⟨hq_lo, huq_hi⟩ := quantile_sandwich_of_cdf_lt (by norm_num) (by norm_num) hcdf_lt hcdf_gt
  have hqu := Measure.quantile_le_upperQuantile (finsetSumLaw μ) (t := 1 / 2)
    (by norm_num) (by norm_num)
  have hq_abs : |(finsetSumLaw μ).quantile (1 / 2)| ≤ 2 * B :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have huq_abs : |(finsetSumLaw μ).upperQuantile (1 / 2)| ≤ 2 * B :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hg0 : cdf (gaussianReal 0 Bsq.toNNReal) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 hBsq_ne
  have hq_cdf : cdf (finsetSumLaw μ) ((finsetSumLaw μ).quantile (1 / 2)) =
      cdf (gaussianReal 0 Bsq.toNNReal) 0 := by
    rw [hs.cdf_quantile_finsetSumLaw hhalf_mem, hg0]
  have huq_cdf : cdf (finsetSumLaw μ) ((finsetSumLaw μ).upperQuantile (1 / 2)) =
      cdf (gaussianReal 0 Bsq.toNNReal) 0 := by
    rw [hs.cdf_upperQuantile_finsetSumLaw hhalf_mem, hg0]
  have hq_dev := sakhanenko_cdf_eq_dev_of_abs_le_two_mul hs.1 hB_big hq_cdf hq_abs
  have huq_dev := sakhanenko_cdf_eq_dev_of_abs_le_two_mul hs.1 hB_big huq_cdf huq_abs
  simpa only [sub_zero] using And.intro hq_dev huq_dev

private lemma sakhanenko_cdf_eq_dev_le_one_nonneg
    {c₂' C₆ B₀ : ℝ} (hC₆ : 0 < C₆)
    (hrel : ∀ {n : ℕ} {μ : Fin n → Measure ℝ}, IsSakhanenkoSum μ 1 →
      let Bsq := ∫ x, x ^ 2 ∂finsetSumLaw μ
      let B := Real.sqrt Bsq
      B₀ ≤ B → ∀ {x : ℝ}, 0 < x → x ≤ c₂' * Bsq →
        Real.exp (-C₆ * (1 / B + x / Bsq + x ^ 3 / Bsq ^ 2)) * gaussianQ (x / B) ≤
          (finsetSumLaw μ).real (Ioi x) ∧
        (finsetSumLaw μ).real (Ioi x) ≤
          Real.exp (C₆ * (1 / B + x / Bsq + x ^ 3 / Bsq ^ 2)) * gaussianQ (x / B))
    {n : ℕ} {μ : Fin n → Measure ℝ} (hs : IsSakhanenkoSum μ 1) :
    let Cbe := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20
    let c₁ := max (1000 * Cbe) (5 * C₆)
    let c₂ := min c₂' (1 / (4 * c₁))
    let c₃ := max B₀ (max (2000 * Cbe) (4 * c₁))
    let Bsq := ∫ x, x ^ 2 ∂finsetSumLaw μ
    let B := Real.sqrt Bsq
    c₃ ≤ B → ∀ {x y : ℝ}, 0 ≤ x →
      cdf (finsetSumLaw μ) x = cdf (gaussianReal 0 Bsq.toNNReal) y →
      |x| ≤ c₂ * Bsq →
      |x - y| ≤ c₁ * (1 + x ^ 2 / Bsq) := by
  intro Cbe c₁ c₂ c₃ Bsq B hc₃ x y hx0 hcdf hx_bd
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.isProbabilityMeasure_sum
  have hBsq_pos : 0 < Bsq := hs.integral_sq_finsetSumLaw_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq_pos
  have hB_sq : B ^ 2 = Bsq := Real.sq_sqrt hBsq_pos.le
  have hCbe_pos : 0 < Cbe := by dsimp only [Cbe]; positivity
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hc₁_Cbe : 1000 * Cbe ≤ c₁ := le_max_left _ _
  have hc₁_C₆ : 5 * C₆ ≤ c₁ := le_max_right _ _
  have hc₃_B₀ : B₀ ≤ B := (le_max_left _ _).trans hc₃
  have hc₃_Cbe : 2000 * Cbe ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hc₃
  have hc₃_c₁ : 4 * c₁ ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hc₃
  by_cases hx_ctr : x ≤ 2 * B
  · have hctr := sakhanenko_cdf_eq_dev_of_abs_le_two_mul hs (by simpa only [one_mul] using hc₃_Cbe)
      hcdf (by rwa [abs_of_nonneg hx0])
    rw [div_one] at hctr
    have hnn : 0 ≤ x ^ 2 / Bsq := by positivity
    calc |x - y| ≤ 1000 * Cbe := hctr
      _ ≤ c₁ := hc₁_Cbe
      _ ≤ c₁ * (1 + x ^ 2 / Bsq) := by nlinarith
  · have hx_gt : 2 * B < x := lt_of_not_ge hx_ctr
    have hx_pos : 0 < x := by linarith
    have hx_le_c₂' : x ≤ c₂' * Bsq := by
      rw [abs_of_nonneg hx0] at hx_bd
      exact hx_bd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hBsq_pos.le)
    have hx_le_c₁ : x ≤ (1 / (4 * c₁)) * Bsq := by
      rw [abs_of_nonneg hx0] at hx_bd
      exact hx_bd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hBsq_pos.le)
    set δ : ℝ := c₁ * (1 + x ^ 2 / Bsq)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hδ_lt : δ < (3 / 8 : ℝ) * x := by
      have h1 : c₁ < (1 / 8 : ℝ) * x := by linarith
      have h2 : c₁ * (x ^ 2 / Bsq) ≤ (1 / 4 : ℝ) * x := by
        have hdiv : x / Bsq ≤ 1 / (4 * c₁) := (div_le_iff₀ hBsq_pos).mpr hx_le_c₁
        calc c₁ * (x ^ 2 / Bsq) = x * (c₁ * (x / Bsq)) := by ring
          _ ≤ x * (c₁ * (1 / (4 * c₁))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv hc₁_pos.le) hx0
          _ = (1 / 4 : ℝ) * x := by field_simp [hc₁_pos.ne']
      dsimp only [δ]; linarith
    have hBsq_ne : Bsq.toNNReal ≠ 0 := by
      intro h0; linarith [Real.toNNReal_eq_zero.mp h0]
    have htail_eq : (finsetSumLaw μ).real (Ioi x) = gaussianQ (y / B) := by
      have h1 : (finsetSumLaw μ).real (Ioi x) = 1 - cdf (finsetSumLaw μ) x :=
        Measure.measureReal_Ioi_eq_one_sub_cdf (finsetSumLaw μ) x
      have h2 : cdf (gaussianReal 0 Bsq.toNNReal) y = 1 - gaussianQ (y / B) := by
        rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hBsq_ne y, sub_zero,
          Real.coe_toNNReal Bsq hBsq_pos.le, gaussianQ_eq_one_sub_cdf]
        ring
      linarith
    obtain ⟨hlo, hhi⟩ := hrel hs hc₃_B₀ hx_pos hx_le_c₂'
    rw [htail_eq] at hlo hhi
    set Err : ℝ := C₆ * (1 / B + x / Bsq + x ^ 3 / Bsq ^ 2)
    have hlo' : Real.exp (-Err) * gaussianQ (x / B) ≤ gaussianQ (y / B) := by
      simpa only [Err, neg_mul] using hlo
    have h1B_lt : 1 / B < x / Bsq := by
      rw [div_lt_div_iff₀ hB_pos hBsq_pos]
      nlinarith [hB_sq]
    have hsum_pos : 0 < x / Bsq + x ^ 3 / Bsq ^ 2 := by positivity
    have hErr_lt : Err < δ * x / (2 * Bsq) := by
      have h1 : Err ≤ (2 * C₆) * (x / Bsq + x ^ 3 / Bsq ^ 2) := by
        have hsum_le : 1 / B + x / Bsq + x ^ 3 / Bsq ^ 2 ≤ 2 * (x / Bsq + x ^ 3 / Bsq ^ 2) := by
          have hnn3 : 0 ≤ x ^ 3 / Bsq ^ 2 := by positivity
          linarith
        calc Err = C₆ * (1 / B + x / Bsq + x ^ 3 / Bsq ^ 2) := rfl
          _ ≤ C₆ * (2 * (x / Bsq + x ^ 3 / Bsq ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_le hC₆.le
          _ = (2 * C₆) * (x / Bsq + x ^ 3 / Bsq ^ 2) := by ring
      have h2 : (2 * C₆) * (x / Bsq + x ^ 3 / Bsq ^ 2) <
          (c₁ / 2) * (x / Bsq + x ^ 3 / Bsq ^ 2) :=
        mul_lt_mul_of_pos_right (by linarith) hsum_pos
      have h3 : (c₁ / 2) * (x / Bsq + x ^ 3 / Bsq ^ 2) = δ * x / (2 * Bsq) := by
        dsimp only [δ]; field_simp [hBsq_pos.ne']
      linarith
    have hQ_xB_pos : 0 < gaussianQ (x / B) := gaussianQ_pos _
    have hlo_y : x - δ ≤ y := by
      by_contra hlt
      have hy_lt : y < x - δ := lt_of_not_ge hlt
      have hQ_lt : gaussianQ ((x - δ) / B) < gaussianQ (y / B) :=
        strictAnti_gaussianQ (div_lt_div_of_pos_right hy_lt hB_pos)
      have hrat := gaussianQ_le_exp_mul_gaussianQ (v := (x - δ) / B) (w := x / B)
        (div_le_div_of_nonneg_right (by linarith) hB_pos.le)
      have hexp_eq : -(x / B - (x - δ) / B) * (x / B + (x - δ) / B) / 2 =
          -(δ * (2 * x - δ) / (2 * Bsq)) := by
        field_simp [hB_pos.ne']; rw [hB_sq]; ring
      rw [hexp_eq] at hrat
      have hdrop_gt : Err < δ * (2 * x - δ) / (2 * Bsq) := by
        have h2x : x < 2 * x - δ := by linarith
        have hmul : δ * x / (2 * Bsq) < δ * (2 * x - δ) / (2 * Bsq) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2x hδ_pos) (by positivity)
        linarith
      have hprod_lt : Real.exp Err * Real.exp (-(δ * (2 * x - δ) / (2 * Bsq))) < 1 := by
        rw [← Real.exp_add, Real.exp_lt_one_iff]
        linarith
      have hcontra : gaussianQ ((x - δ) / B) < gaussianQ ((x - δ) / B) :=
        calc gaussianQ ((x - δ) / B) < gaussianQ (y / B) := hQ_lt
          _ ≤ Real.exp Err * gaussianQ (x / B) := hhi
          _ ≤ Real.exp Err * (Real.exp (-(δ * (2 * x - δ) / (2 * Bsq))) *
                gaussianQ ((x - δ) / B)) :=
              mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le
          _ = (Real.exp Err * Real.exp (-(δ * (2 * x - δ) / (2 * Bsq)))) *
                gaussianQ ((x - δ) / B) := by ring
          _ < 1 * gaussianQ ((x - δ) / B) :=
              mul_lt_mul_of_pos_right hprod_lt (gaussianQ_pos _)
          _ = gaussianQ ((x - δ) / B) := one_mul _
      exact lt_irrefl _ hcontra
    have hhi_y : y ≤ x + δ := by
      by_contra hlt
      have hy_gt : x + δ < y := lt_of_not_ge hlt
      have hQ_lt : gaussianQ (y / B) < gaussianQ ((x + δ) / B) :=
        strictAnti_gaussianQ (div_lt_div_of_pos_right hy_gt hB_pos)
      have hrat := gaussianQ_le_exp_mul_gaussianQ (v := x / B) (w := (x + δ) / B)
        (div_le_div_of_nonneg_right (by linarith) hB_pos.le)
      have hexp_eq : -((x + δ) / B - x / B) * ((x + δ) / B + x / B) / 2 =
          -(δ * (2 * x + δ) / (2 * Bsq)) := by
        field_simp [hB_pos.ne']; rw [hB_sq]; ring
      rw [hexp_eq] at hrat
      have hdrop_gt : Err < δ * (2 * x + δ) / (2 * Bsq) := by
        have h2x : x < 2 * x + δ := by linarith
        have hmul : δ * x / (2 * Bsq) < δ * (2 * x + δ) / (2 * Bsq) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2x hδ_pos) (by positivity)
        linarith
      have hexp_lt : Real.exp (-(δ * (2 * x + δ) / (2 * Bsq))) < Real.exp (-Err) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hcontra : Real.exp (-Err) * gaussianQ (x / B) <
          Real.exp (-Err) * gaussianQ (x / B) :=
        calc Real.exp (-Err) * gaussianQ (x / B) ≤ gaussianQ (y / B) := hlo'
          _ < gaussianQ ((x + δ) / B) := hQ_lt
          _ ≤ Real.exp (-(δ * (2 * x + δ) / (2 * Bsq))) * gaussianQ (x / B) := hrat
          _ < Real.exp (-Err) * gaussianQ (x / B) :=
              mul_lt_mul_of_pos_right hexp_lt hQ_xB_pos
      exact lt_irrefl _ hcontra
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sakhanenko 1D quantile-coupling inequality at normalized scale `lam = 1`: there exist
universal constants `c₁, c₂, c₃ > 0` such that for any atomless normalized Sakhanenko sum law
with `c₃ ≤ B`, `cdf (finsetSumLaw μ) x = cdf (gaussianReal 0 Bsq.toNNReal) y`, and
`|x| ≤ c₂ * Bsq`, one has `|x - y| ≤ c₁ * (1 + x ^ 2 / Bsq)`. -/
theorem sakhanenko_cdf_eq_dev_le_one :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {n : ℕ} {μ : Fin n → Measure ℝ},
        IsSakhanenkoSum μ 1 → NullSingletonClass (finsetSumLaw μ) →
        let Bsq := ∫ x, x ^ 2 ∂finsetSumLaw μ
        let B := Real.sqrt Bsq
        c₃ ≤ B →
        ∀ {x y : ℝ},
          cdf (finsetSumLaw μ) x = cdf (gaussianReal 0 Bsq.toNNReal) y →
          |x| ≤ c₂ * Bsq →
          |x - y| ≤ c₁ * (1 + x ^ 2 / Bsq) := by
  obtain ⟨c₂', C₆, B₀, hc₂', hC₆, hB₀, hrel⟩ := sakhanenko_cramer_rel_tail_bounds
  let Cbe : ℝ := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20
  let c₁ : ℝ := max (1000 * Cbe) (5 * C₆)
  let c₂ : ℝ := min c₂' (1 / (4 * c₁))
  let c₃ : ℝ := max B₀ (max (2000 * Cbe) (4 * c₁))
  have hCbe_pos : 0 < Cbe := by dsimp only [Cbe]; positivity
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hc₂_pos : 0 < c₂ := lt_min hc₂' (by positivity)
  have hc₃_pos : 0 < c₃ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₁, c₂, c₃, hc₁_pos, hc₂_pos, hc₃_pos, ?_⟩
  intro n μ hs hnull Bsq B hc₃ x y hcdf hx_bd
  rcases le_or_gt 0 x with hx0 | hx0
  · exact sakhanenko_cdf_eq_dev_le_one_nonneg hC₆ hrel hs hc₃ hx0 hcdf hx_bd
  · have _ : ∀ i, IsProbabilityMeasure (μ i) := hs.isProbabilityMeasure_coord
    have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.isProbabilityMeasure_sum
    have hBsq_pos : 0 < Bsq := hs.integral_sq_finsetSumLaw_pos
    have hBsq_ne : Bsq.toNNReal ≠ 0 := by
      intro h0; linarith [Real.toNNReal_eq_zero.mp h0]
    let μ' : Fin n → Measure ℝ := fun i ↦ (μ i).map (fun z : ℝ ↦ -z)
    have hs' : IsSakhanenkoSum μ' 1 := hs.neg
    have hlaw' : finsetSumLaw μ' = (finsetSumLaw μ).map (fun z : ℝ ↦ -z) :=
      (finsetSumLaw_map_neg μ).symm
    have hBsq' : ∫ z, z ^ 2 ∂finsetSumLaw μ' = Bsq := by
      rw [hlaw', integral_map measurable_neg.aemeasurable (by fun_prop)]
      simp only [neg_sq]; rfl
    have hcdf_ref : cdf (finsetSumLaw μ') (-x) = cdf (gaussianReal 0 Bsq.toNNReal) (-y) := by
      have hIio : (finsetSumLaw μ).real (Iio x) = cdf (finsetSumLaw μ) x := by
        rw [cdf_eq_real]
        exact measureReal_congr (Iio_ae_eq_Iic' (measure_singleton x))
      rw [hlaw', cdf_map_neg_eq (finsetSumLaw μ) (-x), neg_neg, hIio,
        cdf_gaussianReal_zero_neg hBsq_ne y, hcdf]
    have hc₃' : c₃ ≤ Real.sqrt (∫ z, z ^ 2 ∂finsetSumLaw μ') := by rwa [hBsq']
    have hcdf'' : cdf (finsetSumLaw μ') (-x) =
        cdf (gaussianReal 0 (∫ z, z ^ 2 ∂finsetSumLaw μ').toNNReal) (-y) := by
      rwa [hBsq']
    have hx_bd' : |-x| ≤ c₂ * ∫ z, z ^ 2 ∂finsetSumLaw μ' := by rwa [abs_neg, hBsq']
    have hres := sakhanenko_cdf_eq_dev_le_one_nonneg hC₆ hrel hs' hc₃'
      (neg_nonneg.mpr hx0.le) hcdf'' hx_bd'
    rw [hBsq', neg_sq] at hres
    rwa [show -x - -y = -(x - y) by ring, abs_neg] at hres

/-- Sakhanenko 1D quantile-coupling inequality at general scale `lam > 0`: there exist universal
constants `c₁, c₂, c₃ > 0` independent of `n, μ, lam` such that for any atomless Sakhanenko sum
law with `c₃ ≤ lam * B`, `cdf (finsetSumLaw μ) x = cdf (gaussianReal 0 Bsq.toNNReal) y`, and
`|x| ≤ c₂ * lam * Bsq`, one has `|x - y| ≤ c₁ / lam * (1 + x ^ 2 / Bsq)`. -/
theorem sakhanenko_cdf_eq_dev_le :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ},
        IsSakhanenkoSum μ lam → NullSingletonClass (finsetSumLaw μ) →
        let Bsq := ∫ x, x ^ 2 ∂finsetSumLaw μ
        let B := Real.sqrt Bsq
        c₃ ≤ lam * B →
        ∀ {x y : ℝ},
          cdf (finsetSumLaw μ) x = cdf (gaussianReal 0 Bsq.toNNReal) y →
          |x| ≤ c₂ * lam * Bsq →
          |x - y| ≤ c₁ / lam * (1 + x ^ 2 / Bsq) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hdev1⟩ := sakhanenko_cdf_eq_dev_le_one
  refine ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, ?_⟩
  intro n μ lam hs hnull Bsq B hc₃_le x y hcdf hx_bd
  have hlam : 0 < lam := hs.lam_pos
  have _ : ∀ i, IsProbabilityMeasure (μ i) := hs.isProbabilityMeasure_coord
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.isProbabilityMeasure_sum
  have hBsq_pos : 0 < Bsq := hs.integral_sq_finsetSumLaw_pos
  have hBsq_ne : Bsq.toNNReal ≠ 0 := by
    intro h0; linarith [Real.toNNReal_eq_zero.mp h0]
  let μ' : Fin n → Measure ℝ := fun i ↦ (μ i).map (fun z : ℝ ↦ lam * z)
  have hs' : IsSakhanenkoSum μ' 1 := by
    simpa only [div_self hlam.ne'] using hs.smul hlam
  have hlaw' : finsetSumLaw μ' = (finsetSumLaw μ).map (fun z : ℝ ↦ lam * z) :=
    IsSakhanenkoSum.finsetSumLaw_smul μ lam
  have hnull' : NullSingletonClass (finsetSumLaw μ') :=
    ⟨fun a ↦ by
      rw [hlaw', Measure.map_apply (measurable_const_mul lam) (measurableSet_singleton a)]
      have hpre : (fun z : ℝ ↦ lam * z) ⁻¹' {a} = {a / lam} := by
        ext z; simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ by field_simp [hlam.ne']; linarith,
          fun h ↦ by rw [h]; field_simp [hlam.ne']⟩
      rw [hpre, measure_singleton]⟩
  have hBsq' : ∫ z, z ^ 2 ∂finsetSumLaw μ' = lam ^ 2 * Bsq := by
    rw [hlaw', integral_map (measurable_const_mul lam).aemeasurable (by fun_prop)]
    simp_rw [mul_pow, integral_const_mul]; rfl
  have hB' : Real.sqrt (∫ z, z ^ 2 ∂finsetSumLaw μ') = lam * B := by
    rw [hBsq', Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  have hBsq'_pos : 0 < (∫ z, z ^ 2 ∂finsetSumLaw μ') := by
    rw [hBsq']; positivity
  have hBsq'_ne : (∫ z, z ^ 2 ∂finsetSumLaw μ').toNNReal ≠ 0 := by
    intro h0; linarith [Real.toNNReal_eq_zero.mp h0]
  have hcdf_lhs : cdf (finsetSumLaw μ') (lam * x) = cdf (finsetSumLaw μ) x := by
    rw [hlaw', Measure.cdf_map (finsetSumLaw μ) (fun z : ℝ ↦ lam * z)
      (measurable_const_mul lam).aemeasurable]
    have hpre : (fun z : ℝ ↦ lam * z) ⁻¹' Iic (lam * x) = Iic x := by
      ext z; simp only [mem_preimage, mem_Iic]
      exact ⟨fun h ↦ le_of_mul_le_mul_left h hlam, fun h ↦ mul_le_mul_of_nonneg_left h hlam.le⟩
    rw [hpre, ← cdf_eq_real]
  have hcdf_rhs : cdf (gaussianReal 0 (∫ z, z ^ 2 ∂finsetSumLaw μ').toNNReal) (lam * y) =
      cdf (gaussianReal 0 Bsq.toNNReal) y := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hBsq'_ne (lam * y),
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hBsq_ne y, sub_zero, sub_zero,
      Real.coe_toNNReal _ hBsq'_pos.le, Real.coe_toNNReal Bsq hBsq_pos.le,
      show Real.sqrt (∫ z, z ^ 2 ∂finsetSumLaw μ') = lam * B from hB',
      mul_div_mul_left y B hlam.ne']
  have hc₃' : c₃ ≤ Real.sqrt (∫ z, z ^ 2 ∂finsetSumLaw μ') := by rwa [hB']
  have hcdf' : cdf (finsetSumLaw μ') (lam * x) =
      cdf (gaussianReal 0 (∫ z, z ^ 2 ∂finsetSumLaw μ').toNNReal) (lam * y) := by
    rw [hcdf_lhs, hcdf_rhs, hcdf]
  have hx_bd' : |lam * x| ≤ c₂ * ∫ z, z ^ 2 ∂finsetSumLaw μ' := by
    rw [abs_mul, abs_of_pos hlam, hBsq']
    calc lam * |x| ≤ lam * (c₂ * lam * Bsq) := mul_le_mul_of_nonneg_left hx_bd hlam.le
      _ = c₂ * (lam ^ 2 * Bsq) := by ring
  have hres := hdev1 hs' hnull' hc₃' hcdf' hx_bd'
  rw [hBsq', show (lam * x) ^ 2 / (lam ^ 2 * Bsq) = x ^ 2 / Bsq by
      field_simp [hlam.ne', hBsq_pos.ne'],
    show lam * x - lam * y = lam * (x - y) by ring, abs_mul, abs_of_pos hlam] at hres
  calc |x - y| = (lam * |x - y|) / lam := by field_simp [hlam.ne']
    _ ≤ (c₁ * (1 + x ^ 2 / Bsq)) / lam := div_le_div_of_nonneg_right hres hlam.le
    _ = c₁ / lam * (1 + x ^ 2 / Bsq) := by ring

/-- **Sakhanenko 1D Quantile Inequality**: there exist universal positive constants `c₁, c₂, c₃`
(independent of `n`, `μ`, `lam`, and `mu`) such that for every smooth Sakhanenko sum
`IsSmoothSakhanenkoSum μ lam mu` satisfying `c₃ ≤ lam * √(∫ x^2 ∂finsetSumLaw μ)` and every
`y : ℝ`, both the lower and upper quantile couplings at `cdf (gaussianReal 0 Bsq) y` satisfy
`|q - y| ≤ c₁ / lam * (1 + q ^ 2 / Bsq)` whenever `|q| ≤ c₂ * lam * Bsq`. -/
theorem sakhanenko_quantile_dev_le :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ},
        IsSmoothSakhanenkoSum μ lam mu →
        let Bsq := ∫ x, x ^ 2 ∂finsetSumLaw μ
        let B := Real.sqrt Bsq
        c₃ ≤ lam * B →
        ∀ (y : ℝ),
          let q := (finsetSumLaw μ).quantile (cdf (gaussianReal 0 Bsq.toNNReal) y)
          let uq := (finsetSumLaw μ).upperQuantile (cdf (gaussianReal 0 Bsq.toNNReal) y)
          (|q| ≤ c₂ * lam * Bsq → |q - y| ≤ c₁ / lam * (1 + q ^ 2 / Bsq)) ∧
          (|uq| ≤ c₂ * lam * Bsq → |uq - y| ≤ c₁ / lam * (1 + uq ^ 2 / Bsq)) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hdev⟩ := sakhanenko_cdf_eq_dev_le
  refine ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, ?_⟩
  intro n μ lam mu hs Bsq B hc₃_le y q uq
  have hnull : NullSingletonClass (finsetSumLaw μ) := hs.nullSingletonClass_finsetSumLaw
  have hBsq_pos : 0 < Bsq := hs.1.integral_sq_finsetSumLaw_pos
  have hBsq_ne : Bsq.toNNReal ≠ 0 := by
    intro h0; linarith [Real.toNNReal_eq_zero.mp h0]
  have ht_mem : cdf (gaussianReal 0 Bsq.toNNReal) y ∈ Ioo 0 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 hBsq_ne y,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 hBsq_ne y⟩
  have hq_cdf : cdf (finsetSumLaw μ) q = cdf (gaussianReal 0 Bsq.toNNReal) y :=
    hs.cdf_quantile_finsetSumLaw ht_mem
  have huq_cdf : cdf (finsetSumLaw μ) uq = cdf (gaussianReal 0 Bsq.toNNReal) y :=
    hs.cdf_upperQuantile_finsetSumLaw ht_mem
  exact ⟨fun hq ↦ hdev hs.1 hnull hc₃_le hq_cdf hq,
    fun huq ↦ hdev hs.1 hnull hc₃_le huq_cdf huq⟩

end QuantileInequality

end ProbabilityTheory
