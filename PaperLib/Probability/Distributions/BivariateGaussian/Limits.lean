module

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bivariate Normal Correlation Limits and Multivariate Gaussian Standardization

This module extends `PaperLib.Probability.Distributions.BivariateGaussian.Basic` with:

1. **Degenerate correlation evaluations and limits**: exact formulas for
   `ProbabilityTheory.bivariateStdGaussianCDF` at `ρ = ±1` (`Φ(min x y)` and
   `max (Φ x + Φ y - 1) 0`), dominated-convergence limits as `ρ → 1⁻` and `ρ → -1⁺`, and
   vanishing of `(1 - ρ ^ 2) * φ₂(x, y; ρ)` as `ρ → ±1`.
2. **General multivariate Gaussian standardization**: for any `W : Ω → EuclideanSpace ℝ ι` with
   `HasLaw W (multivariateGaussian μ S) P` (`S.PosSemidef`) and any coordinates `i, j : ι` with
   positive variances `0 < S i i`, `0 < S j j`, the standardized pair
   `((W i - μ i) / √(S i i), (W j - μ j) / √(S j j))` has law `bivariateStdNormal ρ` with
   `ρ = S i j / (√(S i i) * √(S j j))`, `|ρ| ≤ 1`, yielding exact lower and upper orthant
   probabilities in terms of `bivariateStdGaussianCDF`.
3. **Non-vacuity and sharpness witnesses**: concrete correlated bivariate Gaussian witness on
   `EuclideanSpace ℝ (Fin 2)` and sharpness counterexample for `|ρ| ≤ 1`.

## Main declarations

* `ProbabilityTheory.bivariateStdGaussianCDF_one`,
  `ProbabilityTheory.bivariateStdGaussianCDF_neg_one`: exact joint CDF at `ρ = ±1`.
* `ProbabilityTheory.tendsto_bivariateStdGaussianCDF_one`,
  `ProbabilityTheory.tendsto_bivariateStdGaussianCDF_neg_one`: limits of `Φ₂(x, y; ρ)` as
  `ρ → 1⁻` and `ρ → -1⁺`.
* `ProbabilityTheory.tendsto_one_sub_sq_mul_bivariateStdGaussianPDF_one`,
  `ProbabilityTheory.tendsto_one_sub_sq_mul_bivariateStdGaussianPDF_neg_one`: vanishing of
  `(1 - ρ ^ 2) * φ₂(x, y; ρ)` as `ρ → ±1`.
* `ProbabilityTheory.abs_corr_le_one_of_posSemidef`,
  `ProbabilityTheory.hasLaw_standardized_pair_of_hasLaw_multivariateGaussian`,
  `ProbabilityTheory.measureReal_le_and_le_of_hasLaw_multivariateGaussian`,
  `ProbabilityTheory.measureReal_gt_and_gt_of_hasLaw_multivariateGaussian`: standardization and
  orthant probabilities for multivariate Gaussian vectors.

## References

* Andrew Thompson, Miles McCrory, *Uncertainty propagation through trained multi-layer
  perceptrons: Exact analytical results*, arXiv:2601.16830 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Degenerate Correlation Values and Limits -/

section CorrelationLimits

/-- At `ρ = 1`, `Φ₂(x, y; 1) = Φ(min x y)`. -/
@[simp]
theorem bivariateStdGaussianCDF_one (x y : ℝ) :
    bivariateStdGaussianCDF x y 1 = cdf (gaussianReal 0 1) (min x y) := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  rw [bivariateStdGaussianCDF_def, bivariateStdGaussian_eq_map_prod_gaussianReal h1,
    map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : (fun p : ℝ × ℝ ↦ (p.1, 1 * p.1 + √(1 - (1 : ℝ) ^ 2) * p.2)) ⁻¹'
      (Iic x ×ˢ Iic y) = Iic (min x y) ×ˢ univ := by
    ext p
    simp [le_min_iff]
  rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
    ← cdf_eq_real]

/-- At `ρ = -1`, `Φ₂(x, y; -1) = max (Φ x + Φ y - 1) 0`. -/
@[simp]
theorem bivariateStdGaussianCDF_neg_one (x y : ℝ) :
    bivariateStdGaussianCDF x y (-1) =
      max (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1) 0 := by
  have h1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  rw [bivariateStdGaussianCDF_def, bivariateStdGaussian_eq_map_prod_gaussianReal h1,
    map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : (fun p : ℝ × ℝ ↦ (p.1, -1 * p.1 + √(1 - (-1 : ℝ) ^ 2) * p.2)) ⁻¹'
      (Iic x ×ˢ Iic y) = (Ici (-y) ∩ Iic x) ×ˢ univ := by
    ext p
    simp only [mem_preimage, mem_prod, mem_inter_iff, mem_Iic, mem_Ici, mem_univ, and_true,
      neg_mul, one_mul, even_two, Even.neg_pow, one_pow, sub_self, Real.sqrt_zero, zero_mul,
      add_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  by_cases hxy : -y ≤ x
  · have hmass := measureReal_gaussianReal_eq_cdf_zero_one (m := 0) (v := 1) one_ne_zero
      (l := -y) (r := x) (s := Ici (-y) ∩ Iic x) hxy
      (fun _ h ↦ ⟨h.1.le, h.2.le⟩) (fun _ h ↦ ⟨h.1, h.2⟩)
    simp only [NNReal.coe_one, sub_zero, Real.sqrt_one, div_one,
      cdf_gaussianReal_zero_one_neg] at hmass
    have hnonneg : 0 ≤ (gaussianReal 0 1).real (Ici (-y) ∩ Iic x) := measureReal_nonneg
    have hge : 0 ≤ cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1 := by
      linarith [hnonneg, hmass]
    rw [max_eq_left hge]
    linarith
  · have hemp : (Ici (-y) ∩ Iic x : Set ℝ) = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_Ici, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      linarith
    have hle : cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1 ≤ 0 := by
      have hmono : cdf (gaussianReal 0 1) x ≤ cdf (gaussianReal 0 1) (-y) :=
        (monotone_cdf (gaussianReal 0 1)) (not_le.mp hxy).le
      rw [cdf_gaussianReal_zero_one_neg] at hmono
      linarith
    rw [hemp, measureReal_empty, max_eq_right hle]

private lemma tendsto_bivariateStdGaussianCDF_limit (x y : ℝ) {b : ℝ} (hb : b = 1 ∨ b = -1)
    (F : Filter ℝ) [F.IsCountablyGenerated]
    (hF_lt : ∀ᶠ ρ in F, |ρ| < 1) (hF_tendsto : Tendsto (fun ρ : ℝ ↦ ρ) F (𝓝 b))
    (targetSet : Set ℝ) (htarget_meas : MeasurableSet targetSet)
    (htarget_ae : ∀ᵐ u ∂volume, u ∈ Iic x →
      Tendsto (fun ρ : ℝ ↦ cdf (gaussianReal 0 1) ((y - ρ * u) / √(1 - ρ ^ 2)))
        F (𝓝 (targetSet.indicator (fun _ ↦ (1 : ℝ)) u))) :
    Tendsto (fun ρ : ℝ ↦ bivariateStdGaussianCDF x y ρ) F
      (𝓝 ((gaussianReal 0 1).real (Iic x ∩ targetSet))) := by
  have hcont_sqrt : Tendsto (fun ρ : ℝ ↦ √(1 - ρ ^ 2)) F (𝓝 0) := by
    have h0 : √(1 - b ^ 2) = 0 := by
      rcases hb with rfl | rfl <;> norm_num
    rw [← h0]
    exact (Continuous.tendsto (by fun_prop : Continuous fun ρ : ℝ ↦ √(1 - ρ ^ 2)) b).comp
      hF_tendsto
  let g : ℝ → ℝ → ℝ := fun ρ u ↦
    (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * gaussianPDFReal 0 1 u *
      cdf (gaussianReal 0 1) ((y - ρ * u) / √(1 - ρ ^ 2))
  let G : ℝ → ℝ := fun u ↦
    (Iic x ∩ targetSet).indicator (fun _ ↦ (1 : ℝ)) u * gaussianPDFReal 0 1 u
  have hcdf_eq : ∀ᶠ ρ in F,
      bivariateStdGaussianCDF x y ρ = ∫ u : ℝ, g ρ u := by
    filter_upwards [hF_lt] with ρ hρ
    rw [bivariateStdGaussianCDF_eq_integral_cdf x y hρ, ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Iic x
    · simp [g, hu]
    · simp [g, hu]
  have htarget_eq : (gaussianReal 0 1).real (Iic x ∩ targetSet) = ∫ u : ℝ, G u := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Iic x ∩ targetSet),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg 0 1 _),
      ← integral_indicator (measurableSet_Iic.inter htarget_meas)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Iic x ∩ targetSet
    · simp [G, hu]
    · simp [G, hu]
  have hg_meas : ∀ᶠ ρ in F, AEStronglyMeasurable (g ρ) volume := by
    filter_upwards [hF_lt] with ρ _
    exact (((measurable_const.indicator measurableSet_Iic).mul
      (measurable_gaussianPDFReal 0 1)).mul
      ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable
  have hg_bound : ∀ᶠ ρ in F, ∀ᵐ u ∂volume, ‖g ρ u‖ ≤ gaussianPDFReal 0 1 u := by
    filter_upwards [hF_lt] with ρ _
    refine ae_of_all _ fun u ↦ ?_
    have hnonneg : 0 ≤ g ρ u := by
      have h1 : 0 ≤ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u :=
        indicator_nonneg (fun _ _ ↦ zero_le_one) u
      have h2 : 0 ≤ gaussianPDFReal 0 1 u := gaussianPDFReal_nonneg 0 1 u
      have h3 : 0 ≤ cdf (gaussianReal 0 1) ((y - ρ * u) / √(1 - ρ ^ 2)) := cdf_nonneg _ _
      positivity
    rw [Real.norm_of_nonneg hnonneg]
    dsimp only [g]
    calc
      (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * gaussianPDFReal 0 1 u *
          cdf (gaussianReal 0 1) ((y - ρ * u) / √(1 - ρ ^ 2))
          ≤ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * gaussianPDFReal 0 1 u * 1 := by
        gcongr
        · exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) u)
            (gaussianPDFReal_nonneg 0 1 u)
        · exact cdf_le_one _ _
      _ ≤ 1 * gaussianPDFReal 0 1 u * 1 := by
        gcongr
        · exact gaussianPDFReal_nonneg 0 1 u
        · by_cases hu : u ∈ Iic x <;> simp [hu]
      _ = gaussianPDFReal 0 1 u := by ring
  have hg_lim : ∀ᵐ u ∂volume, Tendsto (fun ρ : ℝ ↦ g ρ u) F (𝓝 (G u)) := by
    filter_upwards [htarget_ae] with u hu
    by_cases hx : u ∈ Iic x
    · have h1 : (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * gaussianPDFReal 0 1 u =
          gaussianPDFReal 0 1 u := by simp [hx]
      have h2 : (Iic x ∩ targetSet).indicator (fun _ ↦ (1 : ℝ)) u =
          targetSet.indicator (fun _ ↦ (1 : ℝ)) u := by
        by_cases ht : u ∈ targetSet
        · simp [hx, ht]
        · simp [hx, ht]
      simp_rw [g, h1]
      dsimp only [G]
      rw [h2, mul_comm (targetSet.indicator (fun _ ↦ (1 : ℝ)) u)]
      exact (hu hx).const_mul (gaussianPDFReal 0 1 u)
    · have h1 : ∀ ρ, g ρ u = 0 := fun ρ ↦ by simp [g, hx]
      have h2 : G u = 0 := by simp [G, hx]
      simp_rw [h1, h2]
      exact tendsto_const_nhds
  rw [htarget_eq]
  exact (tendsto_integral_filter_of_dominated_convergence (gaussianPDFReal 0 1) hg_meas
    hg_bound (integrable_gaussianPDFReal 0 1) hg_lim).congr' (hcdf_eq.mono fun _ h ↦ h.symm)

private lemma tendsto_div_sqrt_one_sub_sq_atTop {F : Filter ℝ} {b : ℝ} (hb : b = 1 ∨ b = -1)
    (hF_ioo : ∀ᶠ ρ in F, ρ ∈ Ioo (-1 : ℝ) 1) (hF_tendsto : Tendsto (fun ρ : ℝ ↦ ρ) F (𝓝 b))
    {num : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hnum : Tendsto num F (𝓝 L)) :
    Tendsto (fun ρ : ℝ ↦ num ρ / √(1 - ρ ^ 2)) F atTop := by
  have hsqrt : Tendsto (fun ρ : ℝ ↦ √(1 - ρ ^ 2)) F (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : √(1 - b ^ 2) = 0 := by
        rcases hb with rfl | rfl <;> norm_num
      rw [← h0]
      exact (Continuous.tendsto (by fun_prop : Continuous fun ρ : ℝ ↦ √(1 - ρ ^ 2)) b).comp
        hF_tendsto
    · filter_upwards [hF_ioo] with ρ hρ
      exact Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  have hinv : Tendsto (fun ρ : ℝ ↦ (L / 2) * (√(1 - ρ ^ 2))⁻¹) F atTop :=
    hsqrt.inv_tendsto_nhdsGT_zero.const_mul_atTop (half_pos hL)
  refine tendsto_atTop_mono' _ ?_ hinv
  have hnum_low : ∀ᶠ ρ in F, L / 2 < num ρ := hnum.eventually (lt_mem_nhds (half_lt_self hL))
  filter_upwards [hnum_low, hF_ioo] with ρ hρ_num hρ_ioo
  have hs_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hρ_ioo.1, hρ_ioo.2])
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hρ_num.le (inv_nonneg.mpr hs_pos.le)

private lemma tendsto_div_sqrt_one_sub_sq_atBot {F : Filter ℝ} {b : ℝ} (hb : b = 1 ∨ b = -1)
    (hF_ioo : ∀ᶠ ρ in F, ρ ∈ Ioo (-1 : ℝ) 1) (hF_tendsto : Tendsto (fun ρ : ℝ ↦ ρ) F (𝓝 b))
    {num : ℝ → ℝ} {L : ℝ} (hL : L < 0) (hnum : Tendsto num F (𝓝 L)) :
    Tendsto (fun ρ : ℝ ↦ num ρ / √(1 - ρ ^ 2)) F atBot := by
  have htop := tendsto_div_sqrt_one_sub_sq_atTop hb hF_ioo hF_tendsto (neg_pos.mpr hL) hnum.neg
  refine tendsto_atBot.mpr fun B ↦ ?_
  filter_upwards [tendsto_atTop.mp htop (-B)] with ρ hρ
  linarith [show (-num ρ) / √(1 - ρ ^ 2) = -(num ρ / √(1 - ρ ^ 2)) by ring]

/-- As `ρ → 1⁻` within `(-1, 1)`, `Φ₂(x, y; ρ) → Φ(min x y)`. -/
theorem tendsto_bivariateStdGaussianCDF_one (x y : ℝ) :
    Tendsto (fun ρ : ℝ ↦ bivariateStdGaussianCDF x y ρ) (𝓝[<] 1)
      (𝓝 (cdf (gaussianReal 0 1) (min x y))) := by
  have hF_ioo : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo (-1 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)
  have hF_lt : ∀ᶠ ρ : ℝ in 𝓝[<] 1, |ρ| < 1 := hF_ioo.mono fun _ h ↦ abs_lt.mpr h
  have hF_tendsto : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htarget_ae : ∀ᵐ u ∂volume, u ∈ Iic x →
      Tendsto (fun ρ : ℝ ↦ cdf (gaussianReal 0 1) ((y - ρ * u) / √(1 - ρ ^ 2)))
        (𝓝[<] 1) (𝓝 ((Iic y).indicator (fun _ ↦ (1 : ℝ)) u)) := by
    have hne : ({y} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
      rw [mem_ae_iff, compl_compl, Real.volume_singleton]
    filter_upwards [hne] with u huy _
    have hnum : Tendsto (fun ρ : ℝ ↦ y - ρ * u) (𝓝[<] 1) (𝓝 (y - u)) := by
      simpa using (tendsto_const_nhds.sub (hF_tendsto.mul_const u))
    rcases lt_or_gt_of_ne huy with huy_lt | huy_gt
    · have hu_mem : u ∈ Iic y := huy_lt.le
      rw [indicator_of_mem hu_mem]
      exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp
        (tendsto_div_sqrt_one_sub_sq_atTop (Or.inl rfl) hF_ioo hF_tendsto
          (sub_pos.mpr huy_lt) hnum)
    · have hu_not : u ∉ Iic y := not_le.mpr huy_gt
      rw [indicator_of_notMem hu_not]
      exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp
        (tendsto_div_sqrt_one_sub_sq_atBot (Or.inl rfl) hF_ioo hF_tendsto
          (sub_neg.mpr huy_gt) hnum)
  have hmain := tendsto_bivariateStdGaussianCDF_limit x y (Or.inl rfl) (𝓝[<] 1) hF_lt
    hF_tendsto (Iic y) measurableSet_Iic htarget_ae
  have hinter : (Iic x ∩ Iic y : Set ℝ) = Iic (min x y) := by
    ext u
    simp [le_min_iff]
  rwa [hinter, ← cdf_eq_real] at hmain

/-- As `ρ → -1⁺` within `(-1, 1)`, `Φ₂(x, y; ρ) → max (Φ x + Φ y - 1) 0`. -/
theorem tendsto_bivariateStdGaussianCDF_neg_one (x y : ℝ) :
    Tendsto (fun ρ : ℝ ↦ bivariateStdGaussianCDF x y ρ) (𝓝[>] (-1))
      (𝓝 (max (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1) 0)) := by
  have hF_ioo : ∀ᶠ ρ : ℝ in 𝓝[>] (-1), ρ ∈ Ioo (-1 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)
  have hF_lt : ∀ᶠ ρ : ℝ in 𝓝[>] (-1), |ρ| < 1 := hF_ioo.mono fun _ h ↦ abs_lt.mpr h
  have hF_tendsto : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] (-1)) (𝓝 (-1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htarget_ae : ∀ᵐ u ∂volume, u ∈ Iic x →
      Tendsto (fun ρ : ℝ ↦ cdf (gaussianReal 0 1) ((y - ρ * u) / √(1 - ρ ^ 2)))
        (𝓝[>] (-1)) (𝓝 ((Ici (-y)).indicator (fun _ ↦ (1 : ℝ)) u)) := by
    have hne : ({-y} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
      rw [mem_ae_iff, compl_compl, Real.volume_singleton]
    filter_upwards [hne] with u huy _
    have hnum : Tendsto (fun ρ : ℝ ↦ y - ρ * u) (𝓝[>] (-1)) (𝓝 (y + u)) := by
      simpa [sub_eq_add_neg, neg_mul, one_mul] using
        (tendsto_const_nhds.sub (hF_tendsto.mul_const u))
    rcases lt_or_gt_of_ne huy with huy_lt | huy_gt
    · have hu_not : u ∉ Ici (-y) := not_le.mpr huy_lt
      rw [indicator_of_notMem hu_not]
      exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp
        (tendsto_div_sqrt_one_sub_sq_atBot (Or.inr rfl) hF_ioo hF_tendsto (by linarith) hnum)
    · have hu_mem : u ∈ Ici (-y) := huy_gt.le
      rw [indicator_of_mem hu_mem]
      exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp
        (tendsto_div_sqrt_one_sub_sq_atTop (Or.inr rfl) hF_ioo hF_tendsto (by linarith) hnum)
  have hmain := tendsto_bivariateStdGaussianCDF_limit x y (Or.inr rfl) (𝓝[>] (-1)) hF_lt
    hF_tendsto (Ici (-y)) measurableSet_Ici htarget_ae
  have heq_target : (gaussianReal 0 1).real (Iic x ∩ Ici (-y)) =
      max (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1) 0 := by
    by_cases hxy : -y ≤ x
    · have hmass := measureReal_gaussianReal_eq_cdf_zero_one (m := 0) (v := 1) one_ne_zero
        (l := -y) (r := x) (s := Iic x ∩ Ici (-y)) hxy
        (fun u hu ↦ ⟨hu.2.le, hu.1.le⟩) (fun u hu ↦ ⟨hu.2, hu.1⟩)
      simp only [NNReal.coe_one, sub_zero, Real.sqrt_one, div_one,
        cdf_gaussianReal_zero_one_neg] at hmass
      have hnonneg : 0 ≤ (gaussianReal 0 1).real (Iic x ∩ Ici (-y)) := measureReal_nonneg
      have hge : 0 ≤ cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1 := by
        linarith [hnonneg, hmass]
      rw [max_eq_left hge]
      linarith
    · have hemp : (Iic x ∩ Ici (-y) : Set ℝ) = ∅ := by
        ext u
        simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        linarith
      have hle : cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1 ≤ 0 := by
        have hmono : cdf (gaussianReal 0 1) x ≤ cdf (gaussianReal 0 1) (-y) :=
          (monotone_cdf (gaussianReal 0 1)) (not_le.mp hxy).le
        rw [cdf_gaussianReal_zero_one_neg] at hmono
        linarith
      rw [hemp, measureReal_empty, max_eq_right hle]
  rwa [heq_target] at hmain

private lemma tendsto_one_sub_sq_mul_bivariateStdGaussianPDF_limit (x y : ℝ) {b : ℝ}
    (hb : b = 1 ∨ b = -1) (F : Filter ℝ) (hF_lt : ∀ᶠ ρ in F, |ρ| < 1)
    (hF_tendsto : Tendsto (fun ρ : ℝ ↦ ρ) F (𝓝 b)) :
    Tendsto (fun ρ : ℝ ↦ (1 - ρ ^ 2) * bivariateStdGaussianPDF x y ρ) F (𝓝 0) := by
  have hbound : ∀ᶠ ρ in F,
      ‖(1 - ρ ^ 2) * bivariateStdGaussianPDF x y ρ‖ ≤ (2 * π)⁻¹ * √(1 - ρ ^ 2) := by
    filter_upwards [hF_lt] with ρ hρ
    have hs2 : 0 < 1 - ρ ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    have hnonneg : 0 ≤ (1 - ρ ^ 2) * bivariateStdGaussianPDF x y ρ :=
      mul_nonneg hs2.le (bivariateStdGaussianPDF_nonneg x y ρ)
    rw [Real.norm_of_nonneg hnonneg, bivariateStdGaussianPDF_of_abs_lt_one hρ]
    have hquad : 0 ≤ x ^ 2 - 2 * ρ * x * y + y ^ 2 := by
      have hid : x ^ 2 - 2 * ρ * x * y + y ^ 2 = (x - ρ * y) ^ 2 + (1 - ρ ^ 2) * y ^ 2 := by
        ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hs2.le (sq_nonneg _))
    have hexp : Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hquad) (by linarith)
    have hsimp : (1 - ρ ^ 2) * ((2 * π * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) =
        (2 * π)⁻¹ * √(1 - ρ ^ 2) *
          Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) := by
      have hs_ne : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs2).ne'
      field_simp
      rw [Real.sq_sqrt hs2.le]
    rw [hsimp]
    exact mul_le_of_le_one_right (by positivity) hexp
  have hlim0 : Tendsto (fun ρ : ℝ ↦ (2 * π)⁻¹ * √(1 - ρ ^ 2)) F (𝓝 0) := by
    have h0 : (2 * π)⁻¹ * √(1 - b ^ 2) = 0 := by
      rcases hb with rfl | rfl <;> norm_num
    rw [← h0]
    exact ((Continuous.tendsto (by fun_prop : Continuous fun ρ : ℝ ↦ √(1 - ρ ^ 2)) b).comp
      hF_tendsto).const_mul (2 * π)⁻¹
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim0 (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)

/-- As `ρ → 1⁻`, `(1 - ρ ^ 2) * φ₂(x, y; ρ) → 0`. -/
theorem tendsto_one_sub_sq_mul_bivariateStdGaussianPDF_one (x y : ℝ) :
    Tendsto (fun ρ : ℝ ↦ (1 - ρ ^ 2) * bivariateStdGaussianPDF x y ρ) (𝓝[<] 1) (𝓝 0) :=
  tendsto_one_sub_sq_mul_bivariateStdGaussianPDF_limit x y (Or.inl rfl) (𝓝[<] 1)
    (Filter.Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) fun _ h ↦ abs_lt.mpr h)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

/-- As `ρ → -1⁺`, `(1 - ρ ^ 2) * φ₂(x, y; ρ) → 0`. -/
theorem tendsto_one_sub_sq_mul_bivariateStdGaussianPDF_neg_one (x y : ℝ) :
    Tendsto (fun ρ : ℝ ↦ (1 - ρ ^ 2) * bivariateStdGaussianPDF x y ρ) (𝓝[>] (-1)) (𝓝 0) :=
  tendsto_one_sub_sq_mul_bivariateStdGaussianPDF_limit x y (Or.inr rfl) (𝓝[>] (-1))
    (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)) fun _ h ↦ abs_lt.mpr h)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

end CorrelationLimits

/-! ### 2. Standardization of Jointly Gaussian Pairs -/

section Standardization

/-- For any positive-semidefinite matrix `S` and indices `i, j` with `0 < S i i` and `0 < S j j`,
the correlation `ρ = S i j / (√(S i i) * √(S j j))` satisfies `|ρ| ≤ 1`. -/
theorem abs_corr_le_one_of_posSemidef {ι : Type*} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i j : ι) (hi : 0 < S i i) (hj : 0 < S j j) :
    |S i j / (√(S i i) * √(S j j))| ≤ 1 := by
  have hsub : (S.submatrix ![i, j] ![i, j]).PosSemidef := hS.submatrix ![i, j]
  have hsymm : S j i = S i j := by simpa using hS.isHermitian.apply i j
  have hmat : S.submatrix ![i, j] ![i, j] = !![S i i, S i j; S i j, S j j] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hsymm]
  have hsub' := (Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) (S i i) (S i j) (S j j)).mp
    (by simpa [hmat] using hsub)
  have hdet : (S i j) ^ 2 ≤ (√(S i i) * √(S j j)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hi.le, Real.sq_sqrt hj.le]
    exact hsub'.2.2
  have hdenom : 0 < √(S i i) * √(S j j) := mul_pos (Real.sqrt_pos.mpr hi) (Real.sqrt_pos.mpr hj)
  rw [abs_div, abs_of_pos hdenom, div_le_one hdenom]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hdet hdenom.le)

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- Standardization of any pair of coordinates `(W i, W j)` with positive variances from a
multivariate Gaussian vector `W ~ N(μ, S)` to `bivariateStdNormal ρ`. -/
theorem hasLaw_standardized_pair_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) (i j : ι)
    (hi : 0 < S i i) (hj : 0 < S j j) :
    HasLaw
      (fun ω ↦ ((W ω i - μ i) / √(S i i), (W ω j - μ j) / √(S j j)))
      (bivariateStdNormal (S i j / (√(S i i) * √(S j j)))) P := by
  let σ₁ : ℝ := √(S i i)
  let σ₂ : ℝ := √(S j j)
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr hi
  have hσ₂ : 0 < σ₂ := Real.sqrt_pos.mpr hj
  let ρ : ℝ := S i j / (σ₁ * σ₂)
  let L : Matrix (Fin 2) ι ℝ := Matrix.of fun a k ↦
    if a = 0 then (if k = i then σ₁⁻¹ else 0) else (if k = j then σ₂⁻¹ else 0)
  let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-μ i / σ₁, -μ j / σ₂]
  have hmean : L.toEuclideanLin μ + b₀ = 0 := by
    ext a
    fin_cases a
    · simp [L, b₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, div_eq_mul_inv]
      ring
    · simp [L, b₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, div_eq_mul_inv]
      ring
  have hsymm : S j i = S i j := by simpa using hS.isHermitian.apply i j
  have hcov : L * S * L.transpose = corrMatrix ρ := by
    rw [corrMatrix_def]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [L, Matrix.mul_apply]
    · field_simp [hσ₁.ne']
      exact (Real.sq_sqrt hi.le).symm
    · simp only [ρ, σ₁, σ₂, div_eq_mul_inv]
      ring
    · simp only [ρ, σ₁, σ₂, hsymm, div_eq_mul_inv]
      ring
    · field_simp [hσ₂.ne']
      exact (Real.sq_sqrt hj.le).symm
  have haff := map_affine_multivariateGaussian μ hS L b₀
  rw [hmean, hcov] at haff
  have hmeas_aff : Measurable (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x + b₀) :=
    Continuous.measurable (by fun_prop)
  have hmeas_proj : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) := by fun_prop
  have hlaw_aff : HasLaw (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x + b₀)
      (multivariateGaussian 0 (corrMatrix ρ)) (multivariateGaussian μ S) :=
    ⟨hmeas_aff.aemeasurable, haff⟩
  have hlaw_proj : HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1))
      (bivariateStdNormal ρ) (multivariateGaussian 0 (corrMatrix ρ)) :=
    ⟨hmeas_proj.aemeasurable, rfl⟩
  refine ((hlaw_proj.comp hlaw_aff).comp hW).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Function.comp_apply]
  ext
  · simp [L, b₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    ring
  · simp [L, b₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    ring

/-- Lower orthant probability `P(W i ≤ x ∧ W j ≤ y)` for a multivariate Gaussian vector. -/
theorem measureReal_le_and_le_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) (i j : ι)
    (hi : 0 < S i i) (hj : 0 < S j j) (x y : ℝ) :
    P.real {ω | W ω i ≤ x ∧ W ω j ≤ y} =
      bivariateStdGaussianCDF ((x - μ i) / √(S i i)) ((y - μ j) / √(S j j))
        (S i j / (√(S i i) * √(S j j))) := by
  have hσ₁ : 0 < √(S i i) := Real.sqrt_pos.mpr hi
  have hσ₂ : 0 < √(S j j) := Real.sqrt_pos.mpr hj
  have hpair := hasLaw_standardized_pair_of_hasLaw_multivariateGaussian hW hS i j hi hj
  have hpre : {ω | W ω i ≤ x ∧ W ω j ≤ y} =
      (fun ω ↦ ((W ω i - μ i) / √(S i i), (W ω j - μ j) / √(S j j))) ⁻¹'
        (Iic ((x - μ i) / √(S i i)) ×ˢ Iic ((y - μ j) / √(S j j))) := by
    ext ω
    simp [div_le_div_iff_of_pos_right, hσ₁, hσ₂]
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hpair.aemeasurable
    (measurableSet_Iic.prod measurableSet_Iic), hpair.map_eq, bivariateStdGaussianCDF_def]

/-- Upper orthant probability `P(x < W i ∧ y < W j)` for a multivariate Gaussian vector. -/
theorem measureReal_gt_and_gt_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) (i j : ι)
    (hi : 0 < S i i) (hj : 0 < S j j) (x y : ℝ) :
    P.real {ω | x < W ω i ∧ y < W ω j} =
      bivariateStdGaussianCDF ((μ i - x) / √(S i i)) ((μ j - y) / √(S j j))
        (S i j / (√(S i i) * √(S j j))) := by
  have hσ₁ : 0 < √(S i i) := Real.sqrt_pos.mpr hi
  have hσ₂ : 0 < √(S j j) := Real.sqrt_pos.mpr hj
  have hρ : |S i j / (√(S i i) * √(S j j))| ≤ 1 :=
    abs_corr_le_one_of_posSemidef hS i j hi hj
  have hpair := hasLaw_standardized_pair_of_hasLaw_multivariateGaussian hW hS i j hi hj
  have hpre : {ω | x < W ω i ∧ y < W ω j} =
      (fun ω ↦ ((W ω i - μ i) / √(S i i), (W ω j - μ j) / √(S j j))) ⁻¹'
        (Ioi ((x - μ i) / √(S i i)) ×ˢ Ioi ((y - μ j) / √(S j j))) := by
    ext ω
    simp [div_lt_div_iff_of_pos_right, hσ₁, hσ₂]
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hpair.aemeasurable
    (measurableSet_Ioi.prod measurableSet_Ioi), hpair.map_eq,
    ← bivariateStdGaussianCDF_eq_measureReal_Ioi _ _ hρ]
  congr 1 <;> ring

end Standardization

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: the correlated `2 × 2` Gaussian matrix with variances `(4, 9)` and
covariance `3` has correlation `ρ = 1 / 2` and positive joint CDF. -/
theorem exists_correlated_bivariateGaussian_witness :
    ∃ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosDef ∧ S 0 1 ≠ 0 ∧
      S 0 1 / (√(S 0 0) * √(S 1 1)) = 1 / 2 ∧
      0 < bivariateStdGaussianCDF (μ 0 / √(S 0 0)) (μ 1 / √(S 1 1))
        (S 0 1 / (√(S 0 0) * √(S 1 1))) := by
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -3]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![4, 3; 3, 9]
  have hS_psd : S.PosSemidef :=
    (Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) 4 3 9).mpr (by norm_num)
  have hS_pd : S.PosDef := by
    refine hS_psd.posDef_iff_det_ne_zero.mpr ?_
    rw [Matrix.det_fin_two]
    norm_num [S]
  have h01 : S 0 1 ≠ 0 := by norm_num [S]
  have hρ : S 0 1 / (√(S 0 0) * √(S 1 1)) = 1 / 2 := by
    simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, h9]
    norm_num
  refine ⟨μ, S, hS_pd, h01, hρ, ?_⟩
  rw [hρ]
  exact bivariateStdGaussianCDF_pos _ _ (by norm_num)

/-- Sharpness witness: for `ρ = 2`, `corrMatrix 2` is not positive semidefinite and
`bivariateStdGaussianPDF` vanishes identically. -/
theorem corrMatrix_two_not_posSemidef :
    ¬ (corrMatrix 2).PosSemidef ∧ ∀ x y : ℝ, bivariateStdGaussianPDF x y 2 = 0 := by
  refine ⟨?_, fun x y ↦ bivariateStdGaussianPDF_of_one_le_abs (by norm_num)⟩
  rw [posSemidef_corrMatrix_iff]
  norm_num

end Witnesses

end ProbabilityTheory
