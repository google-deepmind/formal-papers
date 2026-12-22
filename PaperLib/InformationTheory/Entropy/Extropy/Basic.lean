module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Lebesgue Extropy on the Real Line

This module defines Lebesgue **extropy** `PaperLib.InformationTheory.extropy` of a Borel measure
on `ℝ` as
$J(\mu) = -\frac{1}{2} \int_{\mathbb{R}} \left(\frac{\mathrm{d}\mu}{\mathrm{d}\lambda}(x)\right)^2
\,\mathrm{d}\lambda(x)$, the complementary dual of differential entropy introduced by Lad,
Sanfilippo, and Agrò (2015), and establishes its foundational properties:

- `extropy_def`, `extropy_nonpos`, `@[simp, grind =] extropy_zero`,
  `@[simp, grind =] extropy_dirac`;
- `extropy_eq_of_eq_withDensity` and `integrable_sq_rnDeriv_iff_of_eq_withDensity` (Lebesgue density
  evaluation);
- `integrable_sq_rnDeriv_map_affine`, `extropy_map_affine`, `extropy_map_add_const`,
  `extropy_map_const_mul` (location invariance and scaling law for invertible affine pushforwards);
- `extropy_uniformMeasure`, `extropy_expMeasure` (closed forms for uniform and exponential laws).

## Main declarations

- `PaperLib.InformationTheory.extropy`
- `PaperLib.InformationTheory.extropy_eq_of_eq_withDensity`
- `PaperLib.InformationTheory.extropy_map_affine`
- `PaperLib.InformationTheory.extropy_uniformMeasure`
- `PaperLib.InformationTheory.extropy_expMeasure`

## References

- Frank Lad, Giuseppe Sanfilippo, and Gianna Agrò, *Extropy: Complementary Dual of Entropy*,
  *Statistical Science* 30 (2015), 40–58, DOI `10.1214/14-sts430`.
- Moshe Shaked and J. George Shanthikumar, *Stochastic Orders*, Springer, New York, 2007,
  DOI `10.1007/978-0-387-34675-5`.
- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.
* Osman Kamari, Francesco Buono, *On extropy of past lifetime distribution*, arXiv:2009.02056
  (2020) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

/-- The **Lebesgue extropy** $J(\mu) = -\frac{1}{2} \int_{\mathbb{R}}
\bigl(\frac{\mathrm{d}\mu}{\mathrm{d}\lambda}(x)\bigr)^2 \,\mathrm{d}x$ of a Borel measure `μ` on
`ℝ`. If the square of the Radon--Nikodym derivative is not Lebesgue integrable, the Bochner
integral takes its default value `0`. -/
@[expose] noncomputable def extropy (μ : Measure ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ x, ((μ.rnDeriv volume x).toReal) ^ 2

/-- Definitional unfolding of `extropy`. -/
theorem extropy_def (μ : Measure ℝ) :
    extropy μ = -(1 / 2 : ℝ) * ∫ x, ((μ.rnDeriv volume x).toReal) ^ 2 := rfl

/-- Lebesgue extropy is always nonpositive. -/
theorem extropy_nonpos (μ : Measure ℝ) : extropy μ ≤ 0 := by
  rw [extropy_def]
  have hint : 0 ≤ ∫ x, ((μ.rnDeriv volume x).toReal) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Lebesgue extropy of the zero measure vanishes. -/
@[simp, grind =]
theorem extropy_zero : extropy (0 : Measure ℝ) = 0 := by
  rw [extropy_def]
  have hrn : ((0 : Measure ℝ).rnDeriv volume) =ᵐ[volume] 0 := Measure.rnDeriv_zero volume
  have hsq : (fun x ↦ (((0 : Measure ℝ).rnDeriv volume x).toReal) ^ 2) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) :=
    hrn.mono fun x hx ↦ by simp [hx]
  rw [integral_congr_ae hsq, integral_zero, mul_zero]

/-- Lebesgue extropy of any Dirac point mass vanishes. -/
@[simp, grind =]
theorem extropy_dirac (a : ℝ) : extropy (Measure.dirac a) = 0 := by
  rw [extropy_def]
  have hsing : Measure.dirac a ⟂ₘ (volume : Measure ℝ) :=
    ⟨{a}ᶜ, (measurableSet_singleton a).compl, by simp, by simp⟩
  have hrn : (Measure.dirac a).rnDeriv volume =ᵐ[volume] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular hsing Measure.AbsolutelyContinuous.rfl
  have hsq : (fun x ↦ (((Measure.dirac a).rnDeriv volume x).toReal) ^ 2) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) :=
    hrn.mono fun x hx ↦ by simp [hx]
  rw [integral_congr_ae hsq, integral_zero, mul_zero]

/-- Square-integrability of the Radon--Nikodym derivative matches square-integrability of a
presenting nonnegative Lebesgue density `f`. -/
theorem integrable_sq_rnDeriv_iff_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    Integrable (fun x ↦ ((μ.rnDeriv volume x).toReal) ^ 2) volume ↔
      Integrable (fun x ↦ f x ^ 2) volume := by
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    hμ ▸ Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal
  refine integrable_congr ?_
  filter_upwards [hrn, hnn] with x hx hfx
  simp [hx, ENNReal.toReal_ofReal hfx]

/-- **Lebesgue-density evaluation of extropy.** When `μ` is presented by a nonnegative density `f`,
its extropy equals `-(1 / 2) * ∫ x, f x ^ 2`. -/
theorem extropy_eq_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    extropy μ = -(1 / 2 : ℝ) * ∫ x, f x ^ 2 := by
  rw [extropy_def]
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    hμ ▸ Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hrn, hnn] with x hx hfx
  simp [hx, ENNReal.toReal_ofReal hfx]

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

/-- Affine pushforward along `x ↦ a * x + b` (`a ≠ 0`) preserves square-integrability of the
Lebesgue Radon--Nikodym derivative. -/
theorem integrable_sq_rnDeriv_map_affine {μ : Measure ℝ} [SigmaFinite μ] {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) :
    Integrable (fun y ↦ (((μ.map fun x ↦ a * x + b).rnDeriv volume y).toReal) ^ 2) volume ↔
      Integrable (fun x ↦ ((μ.rnDeriv volume x).toReal) ^ 2) volume := by
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha).trans (MeasurableEquiv.addRight b)
  have he : (e : ℝ → ℝ) = fun x ↦ a * x + b := rfl
  obtain ⟨hmap_vol, _, hae⟩ := rnDeriv_sq_map_affine_ae (μ := μ) ha b
  have h_vol_int := e.measurableEmbedding.integrable_map_iff
    (g := fun y ↦ (((μ.map e).rnDeriv volume y).toReal) ^ 2) (μ := volume)
  have h_smul : Integrable (fun y ↦ (((μ.map e).rnDeriv volume y).toReal) ^ 2)
      ((volume : Measure ℝ).map e) ↔
      Integrable (fun y ↦ (((μ.map e).rnDeriv volume y).toReal) ^ 2) volume := by
    rw [hmap_vol, integrable_smul_measure
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr ha))).ne' ENNReal.ofReal_lt_top.ne]
  have h_comp : Integrable (fun y ↦ (((μ.map e).rnDeriv volume y).toReal) ^ 2) volume ↔
      Integrable (fun x ↦ (((μ.map e).rnDeriv volume (e x)).toReal) ^ 2) volume := by
    simpa [Function.comp_def] using h_smul.symm.trans h_vol_int
  have hunit : IsUnit (|a|⁻¹ ^ 2) :=
    isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero (abs_ne_zero.mpr ha)))
  rw [← he, h_comp, integrable_congr hae]
  exact integrable_const_mul_iff hunit _

/-- **Affine scaling of extropy.** For any `σ`-finite measure `μ` on `ℝ`, nonzero `a`, and `b : ℝ`,
pushing forward along `x ↦ a * x + b` scales extropy by `|a|⁻¹`. -/
theorem extropy_map_affine {μ : Measure ℝ} [SigmaFinite μ] {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    extropy (μ.map fun x ↦ a * x + b) = extropy μ / |a| := by
  rw [extropy_def, extropy_def]
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha).trans (MeasurableEquiv.addRight b)
  have he : (e : ℝ → ℝ) = fun x ↦ a * x + b := rfl
  obtain ⟨_, hvol_eq, hae⟩ := rnDeriv_sq_map_affine_ae (μ := μ) ha b
  have hint_eq : ∫ y, (((μ.map e).rnDeriv volume y).toReal) ^ 2 =
      ∫ y, (((μ.map e).rnDeriv volume y).toReal) ^ 2 ∂(ENNReal.ofReal |a| •
        (volume : Measure ℝ).map e) := by
    rw [← hvol_eq]
  rw [← he, hint_eq, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg a), smul_eq_mul,
    e.measurableEmbedding.integral_map, integral_congr_ae hae, integral_const_mul]
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  field_simp

/-- Translation invariance of Lebesgue extropy. -/
theorem extropy_map_add_const (μ : Measure ℝ) [SigmaFinite μ] (b : ℝ) :
    extropy (μ.map (· + b)) = extropy μ := by
  have h := extropy_map_affine (μ := μ) one_ne_zero b
  simpa using h

/-- Positive and negative scaling of Lebesgue extropy: multiplying by `a ≠ 0` divides extropy by
`|a|`. -/
theorem extropy_map_const_mul {μ : Measure ℝ} [SigmaFinite μ] {a : ℝ} (ha : a ≠ 0) :
    extropy (μ.map (a * ·)) = extropy μ / |a| := by
  simpa using extropy_map_affine (μ := μ) ha 0

/-- Extropy of the uniform distribution on `(a, b]` (`a < b`) is `-1 / (2 * (b - a))`. -/
theorem extropy_uniformMeasure {a b : ℝ} (hab : a < b) :
    extropy (TauCeti.Probability.uniformMeasure a b) = -(1 / (2 * (b - a))) := by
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
  rw [extropy_eq_of_eq_withDensity hμ
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable hnn]
  have hsq : (fun x ↦ TauCeti.Probability.uniformPDFReal a b x ^ 2) =
      Set.indicator (Set.Ioc a b) (fun _ ↦ (b - a)⁻¹ ^ 2) := by
    funext x
    by_cases hx : x ∈ Set.Ioc a b
    · simp [hx]
    · simp [hx]
  rw [hsq, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hab.le]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp

/-- Extropy of the exponential distribution with rate `r > 0` is `-r / 4`. -/
theorem extropy_expMeasure {r : ℝ} (hr : 0 < r) :
    extropy (expMeasure r) = -(r / 4) := by
  have hμ : expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := rfl
  have hnn : 0 ≤ᵐ[volume] exponentialPDFReal r :=
    ae_of_all _ (exponentialPDFReal_nonneg hr)
  rw [extropy_eq_of_eq_withDensity hμ (measurable_exponentialPDFReal r).aemeasurable hnn]
  have hsq : (fun x ↦ exponentialPDFReal r x ^ 2) =
      Set.indicator (Set.Ici 0) (fun x ↦ r ^ 2 * Real.exp (-(2 * r * x))) := by
    funext x
    rw [exponentialPDFReal, gammaPDFReal]
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem hx, ite_eq_left hx, rpow_one, Gamma_one, div_one, sub_self,
        rpow_zero, mul_one, mul_pow, ← exp_natCast_mul]
      congr 2; push_cast; ring
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx, zero_pow two_ne_zero]
  have hint_exp : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(2 * r) * x) = (2 * r)⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith : -(2 * r) < 0) (0 : ℝ), mul_zero, Real.exp_zero,
      neg_div_neg_eq, inv_eq_one_div]
  have hint : ∫ x, exponentialPDFReal r x ^ 2 = r / 2 := by
    rw [hsq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [show -(2 * r * x) = -(2 * r) * x from by ring],
      integral_const_mul, hint_exp]
    field_simp
  rw [hint]
  ring

end PaperLib.InformationTheory
