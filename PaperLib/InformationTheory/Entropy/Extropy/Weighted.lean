module

public import PaperLib.InformationTheory.Entropy.Extropy.Basic
public import PaperLib.Statistics.Survival.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf.Density

/-!
# Weighted, Multivariate, and Dynamic Weighted Extropy

This module develops the measure-theoretic theory of **weighted Lebesgue extropy**,
**bivariate and multivariate extropy**, **bivariate weighted extropy**, **weighted residual and
past extropies**, **dynamic survival extropy**, and the **hazard rate** on the real line:

- `PaperLib.InformationTheory.weightedExtropy`:
  $J^w(\mu) = -\frac{1}{2} \int_{\mathbb{R}} x
  \left(\frac{\mathrm{d}\mu}{\mathrm{d}\lambda}(x)\right)^2 \,\mathrm{d}x$, together with
  null/Dirac vanishing, nonpositivity on $[0, \infty)$, Lebesgue-density and Tonelli
  double-integral representations, affine transformation law
  $J^w((a\cdot + b)_{\#}\mu) = \frac{a}{|a|} J^w(\mu) + \frac{b}{|a|} J(\mu)$, and closed forms for
  uniform and exponential laws;
- `PaperLib.InformationTheory.bivariateExtropy`,
  `PaperLib.InformationTheory.multivariateExtropy`, and
  `PaperLib.InformationTheory.bivariateWeightedExtropy`: product-space extropy and weighted
  extropy with density formulas and factorization on product measures;
- `PaperLib.InformationTheory.weightedResidualExtropy` and
  `PaperLib.InformationTheory.weightedPastExtropy`: weighted extropy of conditional upper- and
  lower-tail measures $\mu[\,\cdot \mid (t, \infty)]$ and $\mu[\,\cdot \mid (-\infty, t)]$, with
  Radon--Nikodym and density integral representations;
- `PaperLib.InformationTheory.dynamicSurvivalExtropy` and
  `PaperLib.InformationTheory.hazardRate`: dynamic survival extropy
  $J_s(X_t) = -\frac{1}{2\overline{F}(t)^2}\int_t^{\infty}\overline{F}(x)^2 \,\mathrm{d}x$,
  hazard rate $r(t) = f(t)/\overline{F}(t)$, and unique determination of a probability density
  measure from its hazard rate almost everywhere.

## Main declarations

- `PaperLib.InformationTheory.weightedExtropy`, `PaperLib.InformationTheory.weightedExtropy_def`
- `PaperLib.InformationTheory.weightedExtropy_eq_of_eq_withDensity`,
  `PaperLib.InformationTheory.weightedExtropy_map_affine`
- `PaperLib.InformationTheory.weightedExtropy_uniformMeasure`,
  `PaperLib.InformationTheory.weightedExtropy_expMeasure`
- `PaperLib.InformationTheory.bivariateExtropy`,
  `PaperLib.InformationTheory.bivariateWeightedExtropy`
- `PaperLib.InformationTheory.multivariateExtropy`
- `PaperLib.InformationTheory.weightedResidualExtropy`,
  `PaperLib.InformationTheory.weightedPastExtropy`
- `PaperLib.InformationTheory.dynamicSurvivalExtropy`, `PaperLib.InformationTheory.hazardRate`
- `PaperLib.InformationTheory.eq_of_hazardRate_ae_eq`

## References

- Shilpa Bansal and Nitin Gupta, *Weighted extropies and past extropy of order statistics and
  k-record values*, *Communications in Statistics - Theory and Methods* (2021),
  DOI `10.1080/03610926.2020.1853773`.
- E. I. Abdul Sathar and R. Dhanya Nair, *On dynamic survival extropy*,
  *Communications in Statistics - Theory and Methods* 50 (2021), 1295–1313,
  DOI `10.1080/03610926.2019.1649426`.
- Moshe Shaked and J. George Shanthikumar, *Stochastic Orders*, Springer, New York, 2007,
  DOI `10.1007/978-0-387-34675-5`.
- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.
* Narayanaswamy Balakrishnan, Francesco Buono, Maria Longobardi, *On Weighted Extropies*,
  arXiv:2008.07826 (2020) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Weighted Lebesgue Extropy on the Real Line -/

section WeightedExtropy

/-- The **weighted Lebesgue extropy**
$J^w(\mu) = -\frac{1}{2} \int_{\mathbb{R}} x
\bigl(\frac{\mathrm{d}\mu}{\mathrm{d}\lambda}(x)\bigr)^2 \,\mathrm{d}x$ of a Borel measure `μ`
on `ℝ`. When `x ↦ x * ((μ.rnDeriv volume x).toReal) ^ 2` is not Lebesgue integrable, the Bochner
integral evaluates to its default value `0`. -/
@[expose] noncomputable def weightedExtropy (μ : Measure ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ x, x * ((μ.rnDeriv volume x).toReal) ^ 2

/-- Definitional unfolding of `weightedExtropy`. -/
theorem weightedExtropy_def (μ : Measure ℝ) :
    weightedExtropy μ = -(1 / 2 : ℝ) * ∫ x, x * ((μ.rnDeriv volume x).toReal) ^ 2 := rfl

/-- Weighted Lebesgue extropy of the zero measure vanishes. -/
@[simp, grind =]
theorem weightedExtropy_zero : weightedExtropy (0 : Measure ℝ) = 0 := by
  rw [weightedExtropy_def]
  have hrn : ((0 : Measure ℝ).rnDeriv volume) =ᵐ[volume] 0 := Measure.rnDeriv_zero volume
  have hsq : (fun x ↦ x * (((0 : Measure ℝ).rnDeriv volume x).toReal) ^ 2) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) :=
    hrn.mono fun x hx ↦ by simp [hx]
  simp [integral_congr_ae hsq]

/-- Weighted Lebesgue extropy of any Dirac point mass vanishes. -/
@[simp, grind =]
theorem weightedExtropy_dirac (a : ℝ) : weightedExtropy (Measure.dirac a) = 0 := by
  rw [weightedExtropy_def]
  have hsing : Measure.dirac a ⟂ₘ (volume : Measure ℝ) :=
    ⟨{a}ᶜ, (measurableSet_singleton a).compl, by simp, by simp⟩
  have hrn : (Measure.dirac a).rnDeriv volume =ᵐ[volume] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular hsing Measure.AbsolutelyContinuous.rfl
  have hsq : (fun x ↦ x * (((Measure.dirac a).rnDeriv volume x).toReal) ^ 2) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) :=
    hrn.mono fun x hx ↦ by simp [hx]
  simp [integral_congr_ae hsq]

/-- Weighted Lebesgue extropy of a measure supported on `[0, ∞)` is nonpositive. -/
theorem weightedExtropy_nonpos_of_measure_Iio_eq_zero {μ : Measure ℝ}
    (h0 : μ (Set.Iio 0) = 0) : weightedExtropy μ ≤ 0 := by
  rw [weightedExtropy_def]
  have hnonneg : 0 ≤ᵐ[volume] fun x ↦ x * ((μ.rnDeriv volume x).toReal) ^ 2 := by
    have hnull : μ.rnDeriv volume =ᵐ[volume.restrict (Set.Iio 0)] 0 := by
      have hmeas_zero : volume.withDensity (μ.rnDeriv volume) (Set.Iio 0) = 0 := by
        rw [← nonpos_iff_eq_zero]
        exact (Measure.withDensity_rnDeriv_le μ volume (Set.Iio 0)).trans h0.le
      rw [withDensity_apply _ measurableSet_Iio, lintegral_eq_zero_iff'
        (Measure.measurable_rnDeriv μ volume).aemeasurable] at hmeas_zero
      exact hmeas_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hnull
    filter_upwards [hnull] with x hx0
    by_cases hx : x < 0
    · simp [hx0 hx]
    · exact mul_nonneg (not_lt.mp hx) (sq_nonneg _)
  have hint : 0 ≤ ∫ x, x * ((μ.rnDeriv volume x).toReal) ^ 2 := integral_nonneg_of_ae hnonneg
  linarith

/-- Lebesgue integrability of `x ↦ x * ((μ.rnDeriv volume x).toReal) ^ 2` matches integrability of
`x ↦ x * f x ^ 2` for a presenting nonnegative density `f`. -/
theorem integrable_mul_sq_rnDeriv_iff_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    Integrable (fun x ↦ x * ((μ.rnDeriv volume x).toReal) ^ 2) volume ↔
      Integrable (fun x ↦ x * f x ^ 2) volume := by
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    hμ ▸ Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal
  refine integrable_congr ?_
  filter_upwards [hrn, hnn] with x hx hfx
  simp [hx, ENNReal.toReal_ofReal hfx]

/-- **Lebesgue-density evaluation of weighted extropy.** When `μ` is presented by a nonnegative
density `f`, its weighted extropy equals `-(1 / 2) * ∫ x, x * f x ^ 2`. -/
theorem weightedExtropy_eq_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    weightedExtropy μ = -(1 / 2 : ℝ) * ∫ x, x * f x ^ 2 := by
  rw [weightedExtropy_def]
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    hμ ▸ Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hrn, hnn] with x hx hfx
  simp [hx, ENNReal.toReal_ofReal hfx]

/-- When `μ` is supported on `[0, ∞)` with nonnegative density `f`, its weighted extropy restricts
to `(0, ∞)`. -/
theorem weightedExtropy_eq_setIntegral_Ioi_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) :
    weightedExtropy μ = -(1 / 2 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), x * f x ^ 2 := by
  rw [weightedExtropy_eq_of_eq_withDensity hμ hfm hnn]
  congr 1
  have hf0 : f =ᵐ[volume.restrict (Set.Iio 0)] 0 := by
    have hwd : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Set.Iio 0) = 0 := hμ ▸ h0
    rw [withDensity_apply _ measurableSet_Iio,
      lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict] at hwd
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hwd ⊢
    filter_upwards [hwd, hnn] with x hx hfx hxi
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hxi)) hfx
  have h_ae : (fun x ↦ x * f x ^ 2) =ᵐ[volume]
      (Set.Ioi (0 : ℝ)).indicator (fun x ↦ x * f x ^ 2) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hf0
    filter_upwards [hf0, (volume : Measure ℝ).ae_ne 0] with x hx0 hne
    by_cases hx : 0 < x
    · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
    · have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp hx) hne
      simp [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx), hx0 hlt]
  rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioi]

/-- **Tonelli double-integral formula for weighted extropy** on `(0, ∞)`. -/
theorem weightedExtropy_eq_tonelli_Ioi {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0)
    (hint : IntegrableOn (fun x ↦ x * f x ^ 2) (Set.Ioi (0 : ℝ)) volume) :
    weightedExtropy μ =
      -(1 / 2 : ℝ) * ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi y, f x ^ 2 := by
  rw [weightedExtropy_eq_setIntegral_Ioi_of_eq_withDensity hμ hfm hnn h0]
  congr 1
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hmeas_sq : AEStronglyMeasurable (fun x ↦ f x ^ 2) ν :=
    (hfm.pow_const 2).aestronglyMeasurable.restrict
  have hprod_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) p) (ν.prod ν) := by
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_lt measurable_snd measurable_fst)
    exact hmeas_sq.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) p) (ν.prod ν) := by
    rw [integrable_prod_iff hprod_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hind : (fun y ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) (x, y)) =
          (Set.Iio x).indicator (fun _ ↦ f x ^ 2) := by
        funext y
        by_cases hyx : y < x <;> simp [hyx]
      rw [hind]
      exact (integrableOn_const (hs := by
        rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo]
        exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Iio
    · have hnorm : (fun x ↦
          ∫ y, ‖({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) (x, y)‖ ∂ν) =ᵐ[ν]
          fun x ↦ x * f x ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
        have hind : (fun y ↦ ‖({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) (x, y)‖) =
            (Set.Iio x).indicator (fun _ ↦ f x ^ 2) := by
          funext y
          by_cases hyx : y < x
          · simp [hyx]
          · simp [hyx]
        rw [hind, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul,
          Measure.real_def, Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi,
          Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.le), sub_zero]
      exact hint.congr hnorm.symm
  have hfub := integral_prod
    (fun p : ℝ × ℝ ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) p) hprod_int
  have hfub_symm := integral_prod_symm
    (fun p : ℝ × ℝ ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) p) hprod_int
  have h1 : (∫ x, ∫ y, ({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) (x, y) ∂ν ∂ν) =
      ∫ x in Set.Ioi (0 : ℝ), x * f x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hind : (fun y ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) (x, y)) =
        (Set.Iio x).indicator (fun _ ↦ f x ^ 2) := by
      funext y
      by_cases hyx : y < x <;> simp [hyx]
    rw [hind, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul,
      Measure.real_def, Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.le), sub_zero]
  have h2 : (∫ y, ∫ x, ({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) (x, y) ∂ν ∂ν) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi y, f x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hind : (fun x ↦ ({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦ f q.1 ^ 2) (x, y)) =
        (Set.Ioi y).indicator (fun x ↦ f x ^ 2) := by
      funext x
      by_cases hyx : y < x <;> simp [hyx]
    rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_left hy.le]
  linarith

private lemma map_volume_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Measure.map (fun x : ℝ ↦ a * x + b) volume = ENNReal.ofReal |a|⁻¹ • volume := by
  have hcomp : (fun x : ℝ ↦ a * x + b) = (· + b) ∘ (a * ·) := rfl
  rw [hcomp, ← Measure.map_map (measurable_add_const b) (measurable_const_mul a),
    Real.map_volume_mul_left ha, abs_inv,
    Measure.map_smul _ (measurable_add_const b).aemeasurable, map_add_right_eq_self]

private lemma rnDeriv_sq_map_affine_ae {μ : Measure ℝ} [SigmaFinite μ] {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) :
    let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha).trans (MeasurableEquiv.addRight b)
    (Measure.map (⇑e) volume = ENNReal.ofReal |a|⁻¹ • volume) ∧
      ((volume : Measure ℝ) = ENNReal.ofReal |a| • Measure.map (⇑e) volume) ∧
      ((fun x ↦ (((μ.map e).rnDeriv volume (e x)).toReal) ^ 2) =ᵐ[volume]
        fun x ↦ |a|⁻¹ ^ 2 * ((μ.rnDeriv volume x).toReal) ^ 2) := by
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha).trans (MeasurableEquiv.addRight b)
  have he : (e : ℝ → ℝ) = fun x ↦ a * x + b := rfl
  have hmap_vol : (volume : Measure ℝ).map e = ENNReal.ofReal |a|⁻¹ • (volume : Measure ℝ) :=
    he ▸ map_volume_affine ha b
  have hvol_eq : (volume : Measure ℝ) = ENNReal.ofReal |a| • (volume : Measure ℝ).map e := by
    rw [hmap_vol, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg a),
      mul_inv_cancel₀ (abs_ne_zero.mpr ha), ENNReal.ofReal_one, one_smul]
  let c : ℝ≥0 := |a|.toNNReal
  have hc_coe : (c : ℝ) = |a| := Real.coe_toNNReal |a| (abs_nonneg a)
  have hc_ne : c ≠ 0 := (Real.toNNReal_pos.mpr (abs_pos.mpr ha)).ne'
  let _ : SigmaFinite (μ.map e) := e.measurableEmbedding.sigmaFinite_map
  let _ : SigmaFinite ((volume : Measure ℝ).map e) := e.measurableEmbedding.sigmaFinite_map
  have hsmul_rn : (μ.map e).rnDeriv volume =ᵐ[(volume : Measure ℝ).map e]
      fun y ↦ (c : ℝ≥0∞)⁻¹ * (μ.map e).rnDeriv ((volume : Measure ℝ).map e) y := by
    have hr := (μ.map e).rnDeriv_smul_right' ((volume : Measure ℝ).map e) hc_ne
    have hcoe : c • (volume : Measure ℝ).map e = (volume : Measure ℝ) := by
      rw [ENNReal.smul_def, ← ENNReal.ofReal_coe_nnreal, hc_coe, ← hvol_eq]
    rw [hcoe] at hr
    filter_upwards [hr] with y hy
    simpa [ENNReal.smul_def, ENNReal.coe_inv hc_ne, smul_eq_mul] using hy
  have hsmul' : ∀ᵐ x ∂(volume : Measure ℝ), (μ.map e).rnDeriv volume (e x) =
      (c : ℝ≥0∞)⁻¹ * (μ.map e).rnDeriv ((volume : Measure ℝ).map e) (e x) :=
    (e.measurableEmbedding.ae_map_iff (p := fun y ↦
      (μ.map e).rnDeriv volume y =
        (c : ℝ≥0∞)⁻¹ * (μ.map e).rnDeriv ((volume : Measure ℝ).map e) y)).mp hsmul_rn
  have hrn_map : ∀ᵐ x ∂(volume : Measure ℝ),
      (μ.map e).rnDeriv ((volume : Measure ℝ).map e) (e x) = μ.rnDeriv volume x :=
    e.measurableEmbedding.rnDeriv_map μ volume
  refine ⟨hmap_vol, hvol_eq, ?_⟩
  filter_upwards [hsmul', hrn_map] with x hx1 hx2
  rw [hx1, hx2, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal, hc_coe, mul_pow]

/-- **Affine transformation law for weighted extropy.** For any `σ`-finite measure `μ` on `ℝ`,
nonzero `a`, and `b : ℝ`, when both `((μ.rnDeriv volume x).toReal) ^ 2` and
`x * ((μ.rnDeriv volume x).toReal) ^ 2` are Lebesgue integrable, pushing forward along
`x ↦ a * x + b` gives `(a / |a|) * weightedExtropy μ + (b / |a|) * extropy μ`. -/
theorem weightedExtropy_map_affine {μ : Measure ℝ} [SigmaFinite μ] {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (hsq : Integrable (fun x ↦ ((μ.rnDeriv volume x).toReal) ^ 2) volume)
    (hw : Integrable (fun x ↦ x * ((μ.rnDeriv volume x).toReal) ^ 2) volume) :
    weightedExtropy (μ.map fun x ↦ a * x + b) =
      (a / |a|) * weightedExtropy μ + (b / |a|) * extropy μ := by
  rw [weightedExtropy_def, weightedExtropy_def, extropy_def]
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha).trans (MeasurableEquiv.addRight b)
  have he : (e : ℝ → ℝ) = fun x ↦ a * x + b := rfl
  obtain ⟨_, hvol_eq, hae⟩ := rnDeriv_sq_map_affine_ae (μ := μ) ha b
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have h_integrand : (fun x ↦ e x * (((μ.map e).rnDeriv volume (e x)).toReal) ^ 2) =ᵐ[volume]
      fun x ↦ (a / |a| ^ 2) * (x * ((μ.rnDeriv volume x).toReal) ^ 2) +
        (b / |a| ^ 2) * ((μ.rnDeriv volume x).toReal) ^ 2 := by
    filter_upwards [hae] with x hx
    rw [hx, he]
    ring
  have hint_eq : ∫ y, y * (((μ.map e).rnDeriv volume y).toReal) ^ 2 =
      ∫ y, y * (((μ.map e).rnDeriv volume y).toReal) ^ 2 ∂(ENNReal.ofReal |a| •
        (volume : Measure ℝ).map e) := by
    rw [← hvol_eq]
  rw [← he, hint_eq, integral_smul_measure, ENNReal.toReal_ofReal ha_pos.le, smul_eq_mul,
    e.measurableEmbedding.integral_map, integral_congr_ae h_integrand,
    integral_add (hw.const_mul _) (hsq.const_mul _), integral_const_mul, integral_const_mul]
  field_simp
  ring

/-- **Signed scale invariance of weighted extropy.** Pushing forward along `x ↦ a * x` (`a ≠ 0`)
multiplies weighted extropy by `a / |a|`; in particular, positive scaling leaves weighted extropy
invariant. -/
theorem weightedExtropy_map_const_mul {μ : Measure ℝ} [SigmaFinite μ] {a : ℝ} (ha : a ≠ 0) :
    weightedExtropy (μ.map (a * ·)) = (a / |a|) * weightedExtropy μ := by
  rw [weightedExtropy_def, weightedExtropy_def]
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha).trans (MeasurableEquiv.addRight 0)
  have he : (e : ℝ → ℝ) = (a * ·) := by funext x; simp [e]
  obtain ⟨_, hvol_eq, hae⟩ := rnDeriv_sq_map_affine_ae (μ := μ) ha 0
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have h_integrand : (fun x ↦ e x * (((μ.map e).rnDeriv volume (e x)).toReal) ^ 2) =ᵐ[volume]
      fun x ↦ (a / |a| ^ 2) * (x * ((μ.rnDeriv volume x).toReal) ^ 2) := by
    filter_upwards [hae] with x hx
    rw [hx, he]
    ring
  have hint_eq : ∫ y, y * (((μ.map e).rnDeriv volume y).toReal) ^ 2 =
      ∫ y, y * (((μ.map e).rnDeriv volume y).toReal) ^ 2 ∂(ENNReal.ofReal |a| •
        (volume : Measure ℝ).map e) := by
    rw [← hvol_eq]
  rw [← he, hint_eq, integral_smul_measure, ENNReal.toReal_ofReal ha_pos.le, smul_eq_mul,
    e.measurableEmbedding.integral_map, integral_congr_ae h_integrand, integral_const_mul]
  field_simp

/-- Translation law for weighted extropy: `J^w((· + b)_# μ) = J^w(μ) + b * J(μ)`. -/
theorem weightedExtropy_map_add_const {μ : Measure ℝ} [SigmaFinite μ] (b : ℝ)
    (hsq : Integrable (fun x ↦ ((μ.rnDeriv volume x).toReal) ^ 2) volume)
    (hw : Integrable (fun x ↦ x * ((μ.rnDeriv volume x).toReal) ^ 2) volume) :
    weightedExtropy (μ.map (· + b)) = weightedExtropy μ + b * extropy μ := by
  have h := weightedExtropy_map_affine (μ := μ) one_ne_zero b hsq hw
  simpa using h

/-- Weighted extropy of the uniform distribution on `(a, b]` (`a < b`) is
`-(b + a) / (4 * (b - a))`. -/
theorem weightedExtropy_uniformMeasure {a b : ℝ} (hab : a < b) :
    weightedExtropy (TauCeti.Probability.uniformMeasure a b) =
      -((b + a) / (4 * (b - a))) := by
  have hμ : TauCeti.Probability.uniformMeasure a b =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal a b x) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    congr 1; funext x
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.uniformPDFReal a b :=
    ae_of_all _ fun x ↦ by
      rw [Pi.zero_apply]
      by_cases hx : x ∈ Set.Ioc a b
      · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
        exact inv_nonneg.mpr (sub_pos.mpr hab).le
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]
  rw [weightedExtropy_eq_of_eq_withDensity hμ
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable hnn]
  have hsq : (fun x ↦ x * TauCeti.Probability.uniformPDFReal a b x ^ 2) =
      Set.indicator (Set.Ioc a b) (fun x ↦ (b - a)⁻¹ ^ 2 * x) := by
    funext x
    by_cases hx : x ∈ Set.Ioc a b
    · simp [hx]; ring
    · simp [hx]
  have hint_id : ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := integral_id
  rw [hsq, integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le hab.le, hint_id]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp
  ring

/-- Weighted extropy of the exponential distribution with rate `r > 0` is `-1 / 8`. -/
theorem weightedExtropy_expMeasure {r : ℝ} (hr : 0 < r) :
    weightedExtropy (expMeasure r) = -(1 / 8 : ℝ) := by
  have hμ : expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := rfl
  have hnn : 0 ≤ᵐ[volume] exponentialPDFReal r :=
    ae_of_all _ (exponentialPDFReal_nonneg hr)
  rw [weightedExtropy_eq_of_eq_withDensity hμ (measurable_exponentialPDFReal r).aemeasurable hnn]
  have hsq : (fun x ↦ x * exponentialPDFReal r x ^ 2) =
      Set.indicator (Set.Ici 0) (fun x ↦ r ^ 2 * (x * Real.exp (-(2 * r) * x))) := by
    funext x
    rw [exponentialPDFReal, gammaPDFReal]
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem hx, ite_eq_left hx, rpow_one, Gamma_one, div_one, sub_self,
        rpow_zero, mul_one, mul_pow, ← exp_natCast_mul]
      have hexp : Real.exp (↑(2 : ℕ) * -(r * x)) = Real.exp (-(2 * r) * x) := by
        congr 1; push_cast; ring
      rw [hexp]
      ring
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx, zero_pow two_ne_zero, mul_zero]
  have hint_xexp : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(2 * r) * x) =
      (2 * r)⁻¹ ^ 2 := by
    have h0 := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 2 * r)
    have h1 : (fun t : ℝ ↦ t ^ ((2 : ℝ) - 1) * Real.exp (-(2 * r * t))) =
        fun x ↦ x * Real.exp (-(2 * r) * x) := by
      funext x
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      ring_nf
    rw [h1] at h0
    rw [h0, show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  rw [hsq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, hint_xexp]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp
  ring

end WeightedExtropy

/-! ### Bivariate and Multivariate Extropy -/

section MultivariateExtropy

/-- The **bivariate Lebesgue extropy**
$J(\mu) = \frac{1}{4} \iint_{\mathbb{R}^2}
\bigl(\frac{\mathrm{d}\mu}{\mathrm{d}\lambda^2}(x, y)\bigr)^2 \,\mathrm{d}x\,\mathrm{d}y$ of a
Borel measure `μ` on `ℝ × ℝ`. -/
@[expose] noncomputable def bivariateExtropy (μ : Measure (ℝ × ℝ)) : ℝ :=
  (1 / 4 : ℝ) * ∫ p, ((μ.rnDeriv (volume.prod volume) p).toReal) ^ 2

/-- Definitional unfolding of `bivariateExtropy`. -/
theorem bivariateExtropy_def (μ : Measure (ℝ × ℝ)) :
    bivariateExtropy μ = (1 / 4 : ℝ) * ∫ p, ((μ.rnDeriv (volume.prod volume) p).toReal) ^ 2 := rfl

/-- Bivariate Lebesgue extropy is always nonnegative. -/
theorem bivariateExtropy_nonneg (μ : Measure (ℝ × ℝ)) : 0 ≤ bivariateExtropy μ := by
  rw [bivariateExtropy_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Bivariate Lebesgue extropy of the zero measure vanishes. -/
@[simp, grind =]
theorem bivariateExtropy_zero : bivariateExtropy (0 : Measure (ℝ × ℝ)) = 0 := by
  rw [bivariateExtropy_def]
  have hrn : ((0 : Measure (ℝ × ℝ)).rnDeriv (volume.prod volume)) =ᵐ[volume] 0 :=
    Measure.rnDeriv_zero _
  have hsq : (fun p ↦ (((0 : Measure (ℝ × ℝ)).rnDeriv (volume.prod volume) p).toReal) ^ 2)
      =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
    hrn.mono fun p hp ↦ by simp [hp]
  rw [integral_congr_ae hsq]
  simp

/-- **Lebesgue-density evaluation of bivariate extropy.** -/
theorem bivariateExtropy_eq_of_eq_withDensity {μ : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hμ : μ = (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f p))
    (hfm : AEMeasurable f (volume.prod volume)) (hnn : 0 ≤ᵐ[volume.prod volume] f) :
    bivariateExtropy μ = (1 / 4 : ℝ) * ∫ p, f p ^ 2 := by
  rw [bivariateExtropy_def]
  have hrn : μ.rnDeriv (volume.prod volume) =ᵐ[volume.prod volume] fun p ↦ ENNReal.ofReal (f p) :=
    hμ ▸ Measure.rnDeriv_withDensity₀ (volume.prod volume) hfm.ennreal_ofReal
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hrn, hnn] with p hp hfp
  simp [hp, ENNReal.toReal_ofReal hfp]

private lemma withDensity_prod_withDensity_ofReal {f g : ℝ → ℝ}
    (hfm : Measurable f) (hnnf : 0 ≤ᵐ[volume] f) (hgm : Measurable g) (hnng : 0 ≤ᵐ[volume] g) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).prod
        (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) =
      (volume.prod volume).withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 * g p.2) := by
  let _ : SigmaFinite (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) :=
    SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.prod_apply hs, withDensity_apply _ hs,
    ← lintegral_indicator hs,
    lintegral_prod _ (Measurable.indicator (by fun_prop) hs).aemeasurable]
  have hinner : ∀ x, (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) (Prod.mk x ⁻¹' s) =
      ∫⁻ y, s.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.2)) (x, y) := by
    intro x
    rw [withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_indicator (measurable_prodMk_left hs)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : (x, y) ∈ s <;> simp [hxy]
  simp_rw [hinner]
  rw [lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal
    (Measurable.lintegral_prod_right' (Measurable.indicator (by fun_prop) hs))]
  refine lintegral_congr_ae ?_
  filter_upwards [hnnf] with x hfx
  dsimp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (by fun_prop :
    Measurable fun y ↦ s.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.2)) (x, y))]
  refine lintegral_congr_ae ?_
  filter_upwards [hnng] with y hgy
  by_cases hxy : (x, y) ∈ s
  · simp [hxy, ENNReal.ofReal_mul hfx]
  · simp [hxy]

/-- **Product factorization of bivariate extropy.** When `μ` and `ν` admit measurable nonnegative
densities `f` and `g`, `bivariateExtropy (μ.prod ν) = extropy μ * extropy ν`. -/
theorem bivariateExtropy_prod {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : Measurable f)
    (hnnf : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (g y)) (hgm : Measurable g)
    (hnng : 0 ≤ᵐ[volume] g) :
    bivariateExtropy (μ.prod ν) = extropy μ * extropy ν := by
  have hprod : μ.prod ν = (volume.prod volume).withDensity
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 * g p.2) := by
    rw [hμ, hν]
    exact withDensity_prod_withDensity_ofReal hfm hnnf hgm hnng
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) :=
    (hfm.comp measurable_fst).mul (hgm.comp measurable_snd)
  have hnn_prod : 0 ≤ᵐ[volume.prod volume] fun p : ℝ × ℝ ↦ f p.1 * g p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hmeas_prod)).mpr ?_
    filter_upwards [hnnf] with x hfx
    filter_upwards [hnng] with y hgy
    exact mul_nonneg hfx hgy
  rw [bivariateExtropy_eq_of_eq_withDensity hprod hmeas_prod.aemeasurable hnn_prod,
    extropy_eq_of_eq_withDensity hμ hfm.aemeasurable hnnf,
    extropy_eq_of_eq_withDensity hν hgm.aemeasurable hnng]
  have hsq : (fun p : ℝ × ℝ ↦ (f p.1 * g p.2) ^ 2) = fun p ↦ f p.1 ^ 2 * g p.2 ^ 2 := by
    funext p; ring
  rw [hsq, Measure.volume_eq_prod, integral_prod_mul (fun x ↦ f x ^ 2) (fun y ↦ g y ^ 2)]
  ring

/-- The **multivariate Lebesgue extropy**
$J(\mu) = \left(-\frac{1}{2}\right)^{|\iota|} \int_{\mathbb{R}^{\iota}}
\bigl(\frac{\mathrm{d}\mu}{\mathrm{d}\lambda^{\iota}}(x)\bigr)^2 \,\mathrm{d}x$ of a Borel
measure `μ` on `ι → ℝ` for any finite index type `ι`. -/
@[expose] noncomputable def multivariateExtropy {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) : ℝ :=
  (-(1 / 2 : ℝ)) ^ Fintype.card ι * ∫ x, ((μ.rnDeriv (Measure.pi fun _ ↦ volume) x).toReal) ^ 2

/-- Definitional unfolding of `multivariateExtropy`. -/
theorem multivariateExtropy_def {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ)) :
    multivariateExtropy μ =
      (-(1 / 2 : ℝ)) ^ Fintype.card ι *
        ∫ x, ((μ.rnDeriv (Measure.pi fun _ ↦ volume) x).toReal) ^ 2 := rfl

/-- Multivariate Lebesgue extropy of the zero measure vanishes. -/
@[simp, grind =]
theorem multivariateExtropy_zero {ι : Type*} [Fintype ι] :
    multivariateExtropy (0 : Measure (ι → ℝ)) = 0 := by
  rw [multivariateExtropy_def]
  have hrn : ((0 : Measure (ι → ℝ)).rnDeriv (Measure.pi fun _ ↦ volume)) =ᵐ[volume] 0 :=
    Measure.rnDeriv_zero _
  have hsq : (fun x ↦ (((0 : Measure (ι → ℝ)).rnDeriv (Measure.pi fun _ ↦ volume) x).toReal) ^ 2)
      =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
    hrn.mono fun x hp ↦ by simp [hp]
  rw [integral_congr_ae hsq]
  simp

/-- **Lebesgue-density evaluation of multivariate extropy.** -/
theorem multivariateExtropy_eq_of_eq_withDensity {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hμ : μ = (Measure.pi fun _ ↦ volume).withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f (Measure.pi fun _ ↦ volume))
    (hnn : 0 ≤ᵐ[Measure.pi fun _ ↦ volume] f) :
    multivariateExtropy μ = (-(1 / 2 : ℝ)) ^ Fintype.card ι * ∫ x, f x ^ 2 := by
  rw [multivariateExtropy_def]
  have hrn : μ.rnDeriv (Measure.pi fun _ ↦ volume) =ᵐ[Measure.pi fun _ ↦ volume]
      fun x ↦ ENNReal.ofReal (f x) :=
    hμ ▸ Measure.rnDeriv_withDensity₀ (Measure.pi fun _ ↦ volume) hfm.ennreal_ofReal
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hrn, hnn] with x hp hfx
  simp [hp, ENNReal.toReal_ofReal hfx]

/-- The **bivariate weighted Lebesgue extropy**
$J^w(\mu) = \frac{1}{4} \iint_{\mathbb{R}^2} x y
\bigl(\frac{\mathrm{d}\mu}{\mathrm{d}\lambda^2}(x, y)\bigr)^2 \,\mathrm{d}x\,\mathrm{d}y$ of a
Borel measure `μ` on `ℝ × ℝ`. -/
@[expose] noncomputable def bivariateWeightedExtropy (μ : Measure (ℝ × ℝ)) : ℝ :=
  (1 / 4 : ℝ) * ∫ p, p.1 * p.2 * ((μ.rnDeriv (volume.prod volume) p).toReal) ^ 2

/-- Definitional unfolding of `bivariateWeightedExtropy`. -/
theorem bivariateWeightedExtropy_def (μ : Measure (ℝ × ℝ)) :
    bivariateWeightedExtropy μ =
      (1 / 4 : ℝ) * ∫ p, p.1 * p.2 * ((μ.rnDeriv (volume.prod volume) p).toReal) ^ 2 := rfl

/-- Bivariate weighted Lebesgue extropy of the zero measure vanishes. -/
@[simp, grind =]
theorem bivariateWeightedExtropy_zero : bivariateWeightedExtropy (0 : Measure (ℝ × ℝ)) = 0 := by
  rw [bivariateWeightedExtropy_def]
  have hrn : ((0 : Measure (ℝ × ℝ)).rnDeriv (volume.prod volume)) =ᵐ[volume] 0 :=
    Measure.rnDeriv_zero _
  have hsq : (fun p : ℝ × ℝ ↦
      p.1 * p.2 * (((0 : Measure (ℝ × ℝ)).rnDeriv (volume.prod volume) p).toReal) ^ 2)
      =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
    hrn.mono fun p hp ↦ by simp [hp]
  rw [integral_congr_ae hsq]
  simp

/-- **Lebesgue-density evaluation of bivariate weighted extropy.** -/
theorem bivariateWeightedExtropy_eq_of_eq_withDensity {μ : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hμ : μ = (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f p))
    (hfm : AEMeasurable f (volume.prod volume)) (hnn : 0 ≤ᵐ[volume.prod volume] f) :
    bivariateWeightedExtropy μ = (1 / 4 : ℝ) * ∫ p, p.1 * p.2 * f p ^ 2 := by
  rw [bivariateWeightedExtropy_def]
  have hrn : μ.rnDeriv (volume.prod volume) =ᵐ[volume.prod volume] fun p ↦ ENNReal.ofReal (f p) :=
    hμ ▸ Measure.rnDeriv_withDensity₀ (volume.prod volume) hfm.ennreal_ofReal
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hrn, hnn] with p hp hfp
  simp [hp, ENNReal.toReal_ofReal hfp]

/-- **Product factorization of bivariate weighted extropy.** When `μ` and `ν` admit measurable
nonnegative densities `f` and `g`,
`bivariateWeightedExtropy (μ.prod ν) = weightedExtropy μ * weightedExtropy ν`. -/
theorem bivariateWeightedExtropy_prod {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : Measurable f)
    (hnnf : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (g y)) (hgm : Measurable g)
    (hnng : 0 ≤ᵐ[volume] g) :
    bivariateWeightedExtropy (μ.prod ν) = weightedExtropy μ * weightedExtropy ν := by
  have hprod : μ.prod ν = (volume.prod volume).withDensity
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 * g p.2) := by
    rw [hμ, hν]
    exact withDensity_prod_withDensity_ofReal hfm hnnf hgm hnng
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) :=
    (hfm.comp measurable_fst).mul (hgm.comp measurable_snd)
  have hnn_prod : 0 ≤ᵐ[volume.prod volume] fun p : ℝ × ℝ ↦ f p.1 * g p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hmeas_prod)).mpr ?_
    filter_upwards [hnnf] with x hfx
    filter_upwards [hnng] with y hgy
    exact mul_nonneg hfx hgy
  rw [bivariateWeightedExtropy_eq_of_eq_withDensity hprod hmeas_prod.aemeasurable hnn_prod,
    weightedExtropy_eq_of_eq_withDensity hμ hfm.aemeasurable hnnf,
    weightedExtropy_eq_of_eq_withDensity hν hgm.aemeasurable hnng]
  have hsq : (fun p : ℝ × ℝ ↦ p.1 * p.2 * (f p.1 * g p.2) ^ 2) =
      fun p ↦ (p.1 * f p.1 ^ 2) * (p.2 * g p.2 ^ 2) := by
    funext p; ring
  rw [hsq, Measure.volume_eq_prod,
    integral_prod_mul (fun x ↦ x * f x ^ 2) (fun y ↦ y * g y ^ 2)]
  ring

end MultivariateExtropy

/-! ### Weighted Residual and Past Extropy, Dynamic Survival Extropy, and Hazard Rate -/

section DynamicWeightedExtropy

/-- The **weighted residual extropy** at time `t` of a real measure `μ`:
$J^w(X_t) = J^w(\mu[\,\cdot \mid (t, \infty)]) =
-\frac{1}{2\overline{F}(t)^2} \int_t^{\infty} x f^2(x)\,\mathrm{d}x$. -/
@[expose] noncomputable def weightedResidualExtropy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  weightedExtropy (ProbabilityTheory.cond μ (Set.Ioi t))

/-- Definitional unfolding of `weightedResidualExtropy`. -/
theorem weightedResidualExtropy_def (μ : Measure ℝ) (t : ℝ) :
    weightedResidualExtropy μ t = weightedExtropy (ProbabilityTheory.cond μ (Set.Ioi t)) := rfl

/-- The **weighted past extropy** at time `t` of a real measure `μ`:
$J^w({}_t X) = J^w(\mu[\,\cdot \mid (-\infty, t)]) =
-\frac{1}{2 F(t)^2} \int_{-\infty}^t x f^2(x)\,\mathrm{d}x$. -/
@[expose] noncomputable def weightedPastExtropy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  weightedExtropy (ProbabilityTheory.cond μ (Set.Iio t))

/-- Definitional unfolding of `weightedPastExtropy`. -/
theorem weightedPastExtropy_def (μ : Measure ℝ) (t : ℝ) :
    weightedPastExtropy μ t = weightedExtropy (ProbabilityTheory.cond μ (Set.Iio t)) := rfl

/-- Weighted residual extropy of the zero measure vanishes. -/
@[simp, grind =]
theorem weightedResidualExtropy_zero (t : ℝ) :
    weightedResidualExtropy (0 : Measure ℝ) t = 0 := by
  simp [weightedResidualExtropy_def, ProbabilityTheory.cond]

/-- Weighted past extropy of the zero measure vanishes. -/
@[simp, grind =]
theorem weightedPastExtropy_zero (t : ℝ) :
    weightedPastExtropy (0 : Measure ℝ) t = 0 := by
  simp [weightedPastExtropy_def, ProbabilityTheory.cond]

/-- For `t ≥ 0`, weighted residual extropy is always nonpositive. -/
theorem weightedResidualExtropy_nonpos_of_nonneg (μ : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    weightedResidualExtropy μ t ≤ 0 := by
  rw [weightedResidualExtropy_def]
  refine weightedExtropy_nonpos_of_measure_Iio_eq_zero ?_
  rw [ProbabilityTheory.cond_apply measurableSet_Ioi]
  have hinter : Set.Ioi t ∩ Set.Iio (0 : ℝ) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Iio, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hxt
    linarith
  simp [hinter]

/-- When `μ` is supported on `[0, ∞)`, weighted past extropy is nonpositive for all `t`. -/
theorem weightedPastExtropy_nonpos_of_measure_Iio_eq_zero {μ : Measure ℝ}
    (h0 : μ (Set.Iio 0) = 0) (t : ℝ) :
    weightedPastExtropy μ t ≤ 0 := by
  rw [weightedPastExtropy_def]
  refine weightedExtropy_nonpos_of_measure_Iio_eq_zero ?_
  rw [ProbabilityTheory.cond_apply measurableSet_Iio]
  have hsub : μ (Set.Iio t ∩ Set.Iio 0) = 0 := measure_mono_null inter_subset_right h0
  rw [hsub, mul_zero]

private lemma ae_mul_sq_rnDeriv_cond_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : μ s ≠ 0) :
    (fun x ↦ x * (((ProbabilityTheory.cond μ s).rnDeriv volume x).toReal) ^ 2) =ᵐ[volume]
      s.indicator (fun x ↦ (μ.real s)⁻¹ ^ 2 * (x * ((μ.rnDeriv volume x).toReal) ^ 2)) := by
  let c : ℝ≥0∞ := (μ s)⁻¹
  have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hμs
  have hc_real : c.toReal = (μ.real s)⁻¹ := by simp [c, measureReal_def]
  have hcond : ProbabilityTheory.cond μ s = c • μ.restrict s := rfl
  have hrn₁ : (ProbabilityTheory.cond μ s).rnDeriv volume =ᵐ[volume]
      c • (μ.restrict s).rnDeriv volume := by
    rw [hcond]
    exact Measure.rnDeriv_smul_left_of_ne_top (μ.restrict s) volume hc_top
  have hrn₂ : (μ.restrict s).rnDeriv volume =ᵐ[volume] s.indicator (μ.rnDeriv volume) :=
    Measure.rnDeriv_restrict μ volume hs
  filter_upwards [hrn₁, hrn₂] with x hx₁ hx₂
  by_cases hxs : x ∈ s
  · have hx_eq : (ProbabilityTheory.cond μ s).rnDeriv volume x = c * μ.rnDeriv volume x := by
      simpa [hx₂, Set.indicator_of_mem hxs, smul_eq_mul] using hx₁
    rw [hx_eq, ENNReal.toReal_mul, hc_real, mul_pow, Set.indicator_of_mem hxs]
    ring
  · have hx_eq : (ProbabilityTheory.cond μ s).rnDeriv volume x = 0 := by
      simpa [hx₂, Set.indicator_of_notMem hxs, smul_eq_mul] using hx₁
    simp [hx_eq, Set.indicator_of_notMem hxs]

/-- **General Radon--Nikodym formula for conditional weighted extropy.** -/
theorem weightedExtropy_cond_eq_integral_rnDeriv {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Set ℝ}
    (hs : MeasurableSet s) :
    weightedExtropy (ProbabilityTheory.cond μ s) =
      -(1 / (2 * μ.real s ^ 2)) * ∫ x in s, x * ((μ.rnDeriv volume x).toReal) ^ 2 := by
  by_cases hμs : μ s = 0
  · simp [cond_eq_zero_of_meas_eq_zero hμs, measureReal_def, hμs]
  · rw [weightedExtropy_def, integral_congr_ae (ae_mul_sq_rnDeriv_cond_eq hs hμs),
      integral_indicator hs, integral_const_mul, ← mul_assoc]
    have hm_ne : μ.real s ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ s)).mpr hμs
    congr 1
    field_simp

/-- **Lebesgue-density formula for weighted residual extropy.** -/
theorem weightedResidualExtropy_eq_integral_of_eq_withDensity {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (t : ℝ) :
    weightedResidualExtropy μ t =
      -(1 / (2 * survivalFun μ t ^ 2)) * ∫ x in Set.Ioi t, x * f x ^ 2 := by
  rw [weightedResidualExtropy_def, weightedExtropy_cond_eq_integral_rnDeriv measurableSet_Ioi,
    survivalFun_eq_measureReal_Ioi μ t]
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    hμ ▸ Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [hrn, hnn] with x hx hfx _
  simp [hx, ENNReal.toReal_ofReal hfx]

/-- **Lebesgue-density formula for weighted past extropy.** -/
theorem weightedPastExtropy_eq_integral_of_eq_withDensity {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (t : ℝ) :
    weightedPastExtropy μ t =
      -(1 / (2 * cdf μ t ^ 2)) * ∫ x in Set.Iio t, x * f x ^ 2 := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have hcdf : μ.real (Set.Iio t) = cdf μ t := by
    rw [Measure.real_def, measure_congr Iio_ae_eq_Iic, ← Measure.real_def,
      ProbabilityTheory.cdf_eq_real]
  rw [weightedPastExtropy_def, weightedExtropy_cond_eq_integral_rnDeriv measurableSet_Iio, hcdf]
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    hμ ▸ Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal
  congr 1
  refine setIntegral_congr_ae measurableSet_Iio ?_
  filter_upwards [hrn, hnn] with x hx hfx _
  simp [hx, ENNReal.toReal_ofReal hfx]

/-- **Interval-integral formula for weighted past extropy** when `μ` is supported on `[0, ∞)` and
`0 ≤ t`. -/
theorem weightedPastExtropy_eq_intervalIntegral_of_eq_withDensity {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    weightedPastExtropy μ t =
      -(1 / (2 * cdf μ t ^ 2)) * ∫ x in (0 : ℝ)..t, x * f x ^ 2 := by
  rw [weightedPastExtropy_eq_integral_of_eq_withDensity hμ hfm hnn t]
  congr 1
  have hf0 : f =ᵐ[volume.restrict (Set.Iio 0)] 0 := by
    have hwd : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Set.Iio 0) = 0 := hμ ▸ h0
    rw [withDensity_apply _ measurableSet_Iio,
      lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict] at hwd
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hwd ⊢
    filter_upwards [hwd, hnn] with x hx hfx hxi
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hxi)) hfx
  have hsplit : Set.Iio t = Set.Iio 0 ∪ Set.Ico 0 t := (Set.Iio_union_Ico_eq_Iio ht).symm
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ico 0 t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
  have hnull_part : ∫ x in Set.Iio (0 : ℝ), x * f x ^ 2 = 0 := by
    have hae : (fun x ↦ x * f x ^ 2) =ᵐ[volume.restrict (Set.Iio 0)] 0 := by
      filter_upwards [hf0] with x hx
      simp [hx]
    simp [integral_congr_ae hae]
  have hint_zero : IntegrableOn (fun x ↦ x * f x ^ 2) (Set.Iio (0 : ℝ)) volume := by
    refine (integrableOn_zero (μ := volume) (s := Set.Iio (0 : ℝ))).congr_fun_ae ?_
    filter_upwards [hf0] with x hx
    simp [hx]
  by_cases hint_ico : IntegrableOn (fun x ↦ x * f x ^ 2) (Set.Ico 0 t) volume
  · rw [hsplit, setIntegral_union hdisj measurableSet_Ico hint_zero hint_ico, hnull_part, zero_add,
      setIntegral_congr_set Ico_ae_eq_Ioc, intervalIntegral.integral_of_le ht]
  · have hnot_iio : ¬ IntegrableOn (fun x ↦ x * f x ^ 2) (Set.Iio t) volume := by
      intro hi
      exact hint_ico (hi.mono_set (by rw [hsplit]; exact subset_union_right))
    have hnot_ioc : ¬ IntegrableOn (fun x ↦ x * f x ^ 2) (Set.Ioc 0 t) volume := by
      rwa [integrableOn_congr_set_ae Ico_ae_eq_Ioc] at hint_ico
    rw [integral_undef hnot_iio, intervalIntegral.integral_of_le ht, integral_undef hnot_ioc]

/-- The **dynamic survival extropy** at time `t` of a real measure `μ`:
$J_s(X_t) = -\frac{1}{2 \overline{F}(t)^2} \int_t^{\infty} \overline{F}(x)^2 \,\mathrm{d}x$. -/
@[expose] noncomputable def dynamicSurvivalExtropy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  -(1 / (2 * survivalFun μ t ^ 2)) * ∫ x in Set.Ioi t, survivalFun μ x ^ 2

/-- Definitional unfolding of `dynamicSurvivalExtropy`. -/
theorem dynamicSurvivalExtropy_def (μ : Measure ℝ) (t : ℝ) :
    dynamicSurvivalExtropy μ t =
      -(1 / (2 * survivalFun μ t ^ 2)) * ∫ x in Set.Ioi t, survivalFun μ x ^ 2 := rfl

/-- Dynamic survival extropy is always nonpositive. -/
theorem dynamicSurvivalExtropy_nonpos (μ : Measure ℝ) (t : ℝ) :
    dynamicSurvivalExtropy μ t ≤ 0 := by
  rw [dynamicSurvivalExtropy_def]
  have h1 : 0 ≤ 1 / (2 * survivalFun μ t ^ 2) := by positivity
  have h2 : 0 ≤ ∫ x in Set.Ioi t, survivalFun μ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith

/-- The **hazard (failure) rate** $r(t) = f(t) / \overline{F}(t)$ associated to a measure `μ`
and density function `f`. -/
@[expose] noncomputable def hazardRate (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t / survivalFun μ t

/-- Definitional unfolding of `hazardRate`. -/
theorem hazardRate_def (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hazardRate μ f t = f t / survivalFun μ t := rfl

/-- Hazard rate is nonnegative wherever `f` is nonnegative. -/
theorem hazardRate_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} {t : ℝ} (hft : 0 ≤ f t) :
    0 ≤ hazardRate μ f t :=
  div_nonneg hft (survivalFun_nonneg μ t)

/-- **Measure uniqueness from hazard rate.** Two probability laws `μ` and `ν` supported on
`[0, ∞)` with nonnegative densities whose hazard rates agree Lebesgue almost everywhere on `(0, ∞)`
are equal. -/
theorem eq_of_hazardRate_ae_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hν0 : ν (Set.Iio 0) = 0)
    (hr : hazardRate μ f =ᵐ[volume.restrict (Set.Ioi 0)] hazardRate ν g) : μ = ν := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have _ : NullSingletonClass ν := by rw [hν]; infer_instance
  have hcont_μ : Continuous (survivalFun μ) :=
    ProbabilityTheory.continuous_survivalFun_of_noAtoms μ
  have hcont_ν : Continuous (survivalFun ν) :=
    ProbabilityTheory.continuous_survivalFun_of_noAtoms ν
  have hS0_μ : survivalFun μ 0 = 1 :=
    ProbabilityTheory.survivalFun_zero_eq_one_of_measure_Iio_eq_zero hμ0
  have hS0_ν : survivalFun ν 0 = 1 :=
    ProbabilityTheory.survivalFun_zero_eq_one_of_measure_Iio_eq_zero hν0
  have h_pos : ∀ s ≥ 0, 0 < survivalFun μ s → 0 < survivalFun ν s →
      survivalFun μ s = survivalFun ν s := by
    intro s hs0 hsμ hsν
    have hint_eq : ∫ y in Set.Ioc 0 s, hazardRate μ f y =
        ∫ y in Set.Ioc 0 s, hazardRate ν g y :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hr)
    have hS_μ := ProbabilityTheory.survivalFun_eq_exp_neg_integral_of_eq_withDensity
      hμ hfm hnn hμ0 hsμ
    have hS_ν := ProbabilityTheory.survivalFun_eq_exp_neg_integral_of_eq_withDensity
      hν hgm gnn hν0 hsν
    rw [hS_μ, hS_ν, intervalIntegral.integral_of_le hs0, intervalIntegral.integral_of_le hs0]
    congr 1
    simpa [hazardRate_def] using hint_eq
  have h_zero_imp : ∀ (μ₁ ν₁ : Measure ℝ) (f₁ g₁ : ℝ → ℝ),
      IsProbabilityMeasure μ₁ → IsProbabilityMeasure ν₁ →
      μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) → AEMeasurable f₁ →
      0 ≤ᵐ[volume] f₁ → μ₁ (Set.Iio 0) = 0 →
      ν₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (g₁ x)) → AEMeasurable g₁ →
      0 ≤ᵐ[volume] g₁ → ν₁ (Set.Iio 0) = 0 →
      Continuous (survivalFun μ₁) → Continuous (survivalFun ν₁) →
      survivalFun μ₁ 0 = 1 → survivalFun ν₁ 0 = 1 →
      (∀ s ≥ 0, 0 < survivalFun μ₁ s → 0 < survivalFun ν₁ s →
        survivalFun μ₁ s = survivalFun ν₁ s) →
      ∀ s ≥ 0, survivalFun μ₁ s = 0 → survivalFun ν₁ s = 0 := by
    intro μ₁ ν₁ f₁ g₁ _ _ _ _ _ _ _ _ _ _ hc1 hc2 h01 h02 heq s hs0 hs1
    by_contra! hne
    have hs2 : 0 < survivalFun ν₁ s := (survivalFun_nonneg ν₁ s).lt_of_ne' hne
    let A : Set ℝ := {x : ℝ | 0 ≤ x ∧ x ≤ s ∧ 0 < survivalFun μ₁ x}
    have hAne : A.Nonempty := ⟨0, le_rfl, hs0, by linarith⟩
    have hAbdd : BddAbove A := ⟨s, fun _ hx ↦ hx.2.1⟩
    let a : ℝ := sSup A
    have ha0 : 0 ≤ a := le_csSup hAbdd ⟨le_rfl, hs0, by linarith⟩
    have has : a ≤ s := csSup_le hAne fun _ hx ↦ hx.2.1
    have hbelow : ∀ x ∈ Set.Ico 0 a, survivalFun μ₁ x = survivalFun ν₁ x := by
      intro x hx
      obtain ⟨y, hyA, hxy⟩ := exists_lt_of_lt_csSup hAne hx.2
      exact heq x hx.1 (hyA.2.2.trans_le (antitone_survivalFun μ₁ hxy.le))
        (hs2.trans_le (antitone_survivalFun ν₁ (hx.2.le.trans has)))
    have ha_pos_lt : 0 < a := by
      by_contra! ha_le0
      have ha_eq0 : a = 0 := le_antisymm ha_le0 ha0
      have hev : ∀ᶠ x in 𝓝 0, (1 / 2 : ℝ) < survivalFun μ₁ x :=
        (hc1.tendsto 0).eventually (eventually_gt_nhds (by linarith))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
      have hs_pos : 0 < s := by
        by_contra! hs_le0
        have : s = 0 := le_antisymm hs_le0 hs0
        linarith [this ▸ hs1]
      let x₀ : ℝ := min (r / 2) s
      have hx₀_pos : 0 < x₀ := lt_min (half_pos hr) hs_pos
      have hdist : dist x₀ 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      have hx₀_half : (1 / 2 : ℝ) < survivalFun μ₁ x₀ := hball hdist
      have hx₀_mem : x₀ ∈ A := ⟨hx₀_pos.le, min_le_right _ _, by linarith⟩
      have := le_csSup hAbdd hx₀_mem
      linarith
    have ha_eq : survivalFun μ₁ a = survivalFun ν₁ a := by
      refine tendsto_nhds_unique
        ((hc1.tendsto a).mono_left (nhdsWithin_le_nhds (s := Set.Iio a))) ?_
      refine ((hc2.tendsto a).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio a))).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ha_pos_lt] with x hx
      exact (hbelow x ⟨hx.1.le, hx.2⟩).symm
    have hμ_a0 : survivalFun μ₁ a = 0 := by
      rcases has.eq_or_lt with has_eq | hlt
      · rw [has_eq]; exact hs1
      · refine tendsto_nhds_unique
          (((hc1.tendsto a).mono_left (nhdsWithin_le_nhds (s := Set.Ioi a))).congr' ?_)
          tendsto_const_nhds
        filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
        by_contra hy0
        have hyA : y ∈ A := ⟨ha0.trans hy.1.le, hy.2.le,
          (survivalFun_nonneg μ₁ y).lt_of_ne' hy0⟩
        exact (not_le_of_gt hy.1) (le_csSup hAbdd hyA)
    have hν_pos : 0 < survivalFun ν₁ a := hs2.trans_le (antitone_survivalFun ν₁ has)
    linarith
  refine (ProbabilityTheory.survivalFun_eq_iff μ ν).mp fun s ↦ ?_
  by_cases hs : 0 ≤ s
  · rcases (survivalFun_nonneg μ s).eq_or_lt with hSμ0 | hμpos
    · exact hSμ0.symm.trans (h_zero_imp μ ν f g ‹_› ‹_› hμ hfm hnn hμ0 hν hgm gnn hν0
        hcont_μ hcont_ν hS0_μ hS0_ν h_pos s hs hSμ0.symm).symm
    · rcases (survivalFun_nonneg ν s).eq_or_lt with hSν0 | hνpos
      · have := h_zero_imp ν μ g f ‹_› ‹_› hν hgm gnn hν0 hμ hfm hnn hμ0
          hcont_ν hcont_μ hS0_ν hS0_μ (fun t ht h1 h2 ↦ (h_pos t ht h2 h1).symm) s hs hSν0.symm
        linarith
      · exact h_pos s hs hμpos hνpos
  · push Not at hs
    have h1 : survivalFun μ s = 1 :=
      ProbabilityTheory.survivalFun_eq_one_of_measure_Iic_eq_zero
        (measure_mono_null (Set.Iic_subset_Iio.mpr hs) hμ0)
    have h2 : survivalFun ν s = 1 :=
      ProbabilityTheory.survivalFun_eq_one_of_measure_Iic_eq_zero
        (measure_mono_null (Set.Iic_subset_Iio.mpr hs) hν0)
    rw [h1, h2]

end DynamicWeightedExtropy

end PaperLib.InformationTheory
