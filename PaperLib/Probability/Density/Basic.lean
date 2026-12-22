module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Density
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Essential Density Suprema and Density Bounds

This module defines the extended-nonnegative essential supremum `ProbabilityTheory.densityEssSup`
and real-valued essential supremum `ProbabilityTheory.densityMax` of the Lebesgue Radon–Nikodym
derivative $\frac{d\mu}{d\lambda}$ of a Borel measure $\mu$ on $\mathbb{R}$, and develops their
core measure-theoretic, probabilistic, and Fourier-analytic API.

## Main declarations

* `ProbabilityTheory.densityEssSup`, `ProbabilityTheory.densityEssSup_def`,
  `ProbabilityTheory.densityMax`, `ProbabilityTheory.densityMax_def`: extended-nonnegative and
  real-valued essential suprema of the Lebesgue Radon–Nikodym derivative of a measure on `ℝ`.
* `ProbabilityTheory.densityMax_nonneg`, `ProbabilityTheory.ofReal_densityMax`,
  `ProbabilityTheory.ae_rnDeriv_le_densityEssSup`,
  `ProbabilityTheory.densityEssSup_le_of_ae_rnDeriv_le`,
  `ProbabilityTheory.densityEssSup_eq_zero_iff`,
  `ProbabilityTheory.densityEssSup_eq_zero_of_mutuallySingular`,
  `ProbabilityTheory.densityEssSup_zero`, `ProbabilityTheory.densityMax_zero`,
  `ProbabilityTheory.densityEssSup_dirac`, `ProbabilityTheory.densityMax_dirac`,
  `ProbabilityTheory.densityEssSup_le_of_le_smul`, `ProbabilityTheory.densityMax_le_of_le_smul`,
  `ProbabilityTheory.le_smul_densityEssSup`, `ProbabilityTheory.measure_le_densityEssSup_mul`,
  `ProbabilityTheory.measureReal_le_densityMax_mul`,
  `ProbabilityTheory.densityEssSup_map_add_const`,
  `ProbabilityTheory.densityMax_map_add_const`,
  `ProbabilityTheory.densityEssSup_map_const_mul`,
  `ProbabilityTheory.densityMax_map_const_mul`,
  `ProbabilityTheory.densityEssSup_map_mul_const`,
  `ProbabilityTheory.densityMax_map_mul_const`: order, nullity, domination, translation, and
  scaling-invariance properties.
* `ProbabilityTheory.densityEssSup_eq_essSup_pdf`,
  `ProbabilityTheory.densityEssSup_withDensity`,
  `ProbabilityTheory.densityEssSup_withDensity_ofReal`,
  `ProbabilityTheory.densityEssSup_withDensity_ofReal_le`,
  `ProbabilityTheory.densityMax_withDensity_ofReal_le`: bridges to `MeasureTheory.pdf` and
  `MeasureTheory.Measure.withDensity`.
* `ProbabilityTheory.densityEssSup_withDensity_of_continuousOn_Ioi`,
  `ProbabilityTheory.densityEssSup_withDensity_of_continuousOn_Ioi_ne_top`,
  `ProbabilityTheory.densityMax_withDensity_of_continuousOn_Ioi`,
  `ProbabilityTheory.densityEssSup_withDensity_of_continuous`,
  `ProbabilityTheory.densityEssSup_withDensity_of_continuous_ne_top`,
  `ProbabilityTheory.densityMax_withDensity_of_continuous`: exact identification of essential
  density suprema with pointwise suprema for continuous and half-line-continuous densities.
* `ProbabilityTheory.densityEssSup_pos_of_hasPDF`,
  `ProbabilityTheory.evariance_ne_zero_of_hasPDF`,
  `ProbabilityTheory.variance_pos_of_hasPDF`: strict positivity of essential density supremum and
  variance for probability laws admitting a Lebesgue density.
* `ProbabilityTheory.densityEssSup_eq_iSup_charFunDensity`,
  `ProbabilityTheory.densityEssSup_ne_top_of_integrable_charFun`,
  `ProbabilityTheory.densityMax_eq_sSup_charFunDensity`,
  `ProbabilityTheory.densityMax_le_of_integrable_charFun`: Fourier-inversion formula and $L^1$
  characteristic-function upper bound.
* `ProbabilityTheory.densityEssSup_uniformMeasure`,
  `ProbabilityTheory.densityMax_uniformMeasure`,
  `ProbabilityTheory.densityMax_uniformMeasure_zero_two`,
  `ProbabilityTheory.densityEssSup_dirac_zero`: uniform-law evaluations and positive/negative
  benchmark witnesses.

## References

* Sergey G. Bobkov, Alexey A. Naumov, Vladimir V. Ulyanov, *Two-sided inequalities for the
  density function's maximum of weighted sum of chi-square variables*, arXiv:2012.10747 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Definitions and basic properties -/

/-- Extended-nonnegative essential supremum of the Lebesgue Radon–Nikodym derivative of a Borel
measure `μ` on `ℝ`. -/
noncomputable def densityEssSup (μ : Measure ℝ) : ℝ≥0∞ :=
  essSup (μ.rnDeriv volume) volume

/-- Unfolding formula for `ProbabilityTheory.densityEssSup`. -/
theorem densityEssSup_def (μ : Measure ℝ) :
    densityEssSup μ = essSup (μ.rnDeriv volume) volume :=
  rfl

/-- Real-valued essential supremum of the Lebesgue density of a Borel measure `μ` on `ℝ`, defined
as `(densityEssSup μ).toReal`. Returns `0` when `densityEssSup μ = ⊤`. -/
noncomputable def densityMax (μ : Measure ℝ) : ℝ :=
  (densityEssSup μ).toReal

/-- Unfolding formula for `ProbabilityTheory.densityMax`. -/
theorem densityMax_def (μ : Measure ℝ) :
    densityMax μ = (densityEssSup μ).toReal :=
  rfl

/-- The real-valued essential density supremum `ProbabilityTheory.densityMax` is always
nonnegative. -/
@[simp]
theorem densityMax_nonneg (μ : Measure ℝ) : 0 ≤ densityMax μ :=
  ENNReal.toReal_nonneg

/-- When `densityEssSup μ` is finite, embedding `densityMax μ` into `ℝ≥0∞` recovers
`densityEssSup μ`. -/
theorem ofReal_densityMax {μ : Measure ℝ} (hμ : densityEssSup μ ≠ ⊤) :
    ENNReal.ofReal (densityMax μ) = densityEssSup μ :=
  ENNReal.ofReal_toReal hμ

/-- The Lebesgue Radon–Nikodym derivative of `μ` is bounded above by `densityEssSup μ` almost
everywhere with respect to Lebesgue measure. -/
theorem ae_rnDeriv_le_densityEssSup (μ : Measure ℝ) :
    ∀ᵐ x ∂volume, μ.rnDeriv volume x ≤ densityEssSup μ :=
  ENNReal.ae_le_essSup (μ.rnDeriv volume)

/-- An almost-everywhere upper bound on `μ.rnDeriv volume` yields an upper bound on
`densityEssSup μ`. -/
theorem densityEssSup_le_of_ae_rnDeriv_le {μ : Measure ℝ} {c : ℝ≥0∞}
    (h : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ c) :
    densityEssSup μ ≤ c :=
  essSup_le_of_ae_le c h

/-- `densityEssSup μ = 0` if and only if the Lebesgue Radon–Nikodym derivative of `μ` vanishes
almost everywhere. -/
@[simp]
theorem densityEssSup_eq_zero_iff (μ : Measure ℝ) :
    densityEssSup μ = 0 ↔ μ.rnDeriv volume =ᵐ[volume] 0 :=
  ENNReal.essSup_eq_zero_iff

/-- Any Borel measure on `ℝ` mutually singular with Lebesgue measure has `densityEssSup μ = 0`. -/
theorem densityEssSup_eq_zero_of_mutuallySingular {μ : Measure ℝ} (hμ : μ ⟂ₘ volume) :
    densityEssSup μ = 0 := by
  rw [densityEssSup_eq_zero_iff]
  have hle : μ.rnDeriv volume ≤ᵐ[volume] 0 := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv volume)
      fun s _ _ ↦ ?_
    have hmem : ∀ᵐ x ∂(volume.restrict s), x ∈ hμ.nullSet := by
      rw [ae_iff]
      exact le_antisymm (le_trans (Measure.restrict_apply_le _ _) hμ.measure_compl_nullSet.le)
        zero_le
    calc
      ∫⁻ x in s, μ.rnDeriv volume x ∂volume
          = ∫⁻ x in s ∩ hμ.nullSet, μ.rnDeriv volume x ∂volume := by
            rw [Set.inter_comm, ← Measure.restrict_restrict hμ.measurableSet_nullSet,
              Measure.restrict_eq_self_of_ae_mem hmem]
      _ ≤ μ (s ∩ hμ.nullSet) := Measure.setLIntegral_rnDeriv_le _
      _ ≤ μ hμ.nullSet := measure_mono inter_subset_right
      _ = 0 := hμ.measure_nullSet
      _ = ∫⁻ _ in s, (0 : ℝ≥0∞) ∂volume := by simp
  filter_upwards [hle] with x hx
  exact le_antisymm hx zero_le

/-- The essential density supremum of the zero measure is `0`. -/
@[simp]
theorem densityEssSup_zero : densityEssSup 0 = 0 := by
  rw [densityEssSup_eq_zero_iff]
  exact Measure.rnDeriv_zero volume

/-- The real essential density supremum of the zero measure is `0`. -/
@[simp]
theorem densityMax_zero : densityMax 0 = 0 := by
  rw [densityMax_def, densityEssSup_zero, ENNReal.toReal_zero]

/-- Any Dirac mass on `ℝ` is singular with respect to Lebesgue measure and therefore has
`densityEssSup (Measure.dirac x) = 0`. -/
@[simp]
theorem densityEssSup_dirac (x : ℝ) : densityEssSup (Measure.dirac x) = 0 :=
  densityEssSup_eq_zero_of_mutuallySingular (mutuallySingular_dirac x volume)

/-- Any Dirac mass on `ℝ` has `densityMax (Measure.dirac x) = 0`. -/
@[simp]
theorem densityMax_dirac (x : ℝ) : densityMax (Measure.dirac x) = 0 := by
  rw [densityMax_def, densityEssSup_dirac, ENNReal.toReal_zero]

/-- If `μ ≤ c • volume`, then `densityEssSup μ ≤ c`. -/
theorem densityEssSup_le_of_le_smul {μ : Measure ℝ} {c : ℝ≥0∞} (hμ : μ ≤ c • volume) :
    densityEssSup μ ≤ c := by
  refine densityEssSup_le_of_ae_rnDeriv_le ?_
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv volume)
    fun s _ _ ↦ ?_
  calc
    ∫⁻ x in s, μ.rnDeriv volume x ∂volume ≤ μ s := Measure.setLIntegral_rnDeriv_le s
    _ ≤ (c • volume) s := hμ s
    _ = ∫⁻ _ in s, c ∂volume := by simp [smul_eq_mul]

/-- If `μ ≤ ENNReal.ofReal M • volume` with `0 ≤ M`, then `densityMax μ ≤ M`. -/
theorem densityMax_le_of_le_smul {μ : Measure ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hμ : μ ≤ ENNReal.ofReal M • volume) :
    densityMax μ ≤ M := by
  rw [densityMax_def]
  calc
    (densityEssSup μ).toReal ≤ (ENNReal.ofReal M).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (densityEssSup_le_of_le_smul hμ)
    _ = M := ENNReal.toReal_ofReal hM

/-- A measure absolutely continuous with respect to Lebesgue measure is dominated by
`densityEssSup μ • volume`. -/
theorem le_smul_densityEssSup {μ : Measure ℝ} [μ.HaveLebesgueDecomposition volume]
    (hμ : μ ≪ volume) :
    μ ≤ densityEssSup μ • volume := by
  calc
    μ = volume.withDensity (μ.rnDeriv volume) := (Measure.withDensity_rnDeriv_eq μ volume hμ).symm
    _ ≤ volume.withDensity (fun _ ↦ densityEssSup μ) :=
        withDensity_mono (ae_rnDeriv_le_densityEssSup μ)
    _ = densityEssSup μ • volume := withDensity_const (densityEssSup μ)

/-- Every measurable or arbitrary set `s` satisfies `μ s ≤ densityEssSup μ * volume s` whenever
`μ ≪ volume` and `μ` has a Lebesgue decomposition with respect to `volume`. -/
theorem measure_le_densityEssSup_mul {μ : Measure ℝ} [μ.HaveLebesgueDecomposition volume]
    (hμ : μ ≪ volume) (s : Set ℝ) :
    μ s ≤ densityEssSup μ * volume s := by
  simpa [smul_apply, smul_eq_mul] using le_smul_densityEssSup hμ s

/-- Every finite-Lebesgue-measure set `s` satisfies `μ.real s ≤ densityMax μ * volume.real s`
whenever `μ ≪ volume`, `μ` has a Lebesgue decomposition, and `densityEssSup μ ≠ ⊤`. -/
theorem measureReal_le_densityMax_mul {μ : Measure ℝ} [μ.HaveLebesgueDecomposition volume]
    (hμ : μ ≪ volume) (hfin : densityEssSup μ ≠ ⊤) {s : Set ℝ} (hs : volume s ≠ ⊤) :
    μ.real s ≤ densityMax μ * volume.real s := by
  rw [Measure.real, Measure.real, densityMax_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hfin hs) (measure_le_densityEssSup_mul hμ s)

/-- Translating an s-finite Borel measure on `ℝ` preserves its essential density supremum. -/
theorem densityEssSup_map_add_const (μ : Measure ℝ) [SFinite μ] (c : ℝ) :
    densityEssSup (μ.map (· + c)) = densityEssSup μ := by
  have hmap : (fun x : ℝ ↦ x + c) = fun x ↦ c + ContinuousLinearEquiv.refl ℝ ℝ x := by
    ext x
    simp [add_comm]
  have hdet : (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →ₗ[ℝ] ℝ) = LinearMap.id := rfl
  have happly : ∀ x : ℝ, (ContinuousLinearEquiv.refl ℝ ℝ).symm x = x := fun _ ↦ rfl
  have hrn : (μ.map (· + c)).rnDeriv volume =ᵐ[volume] fun y ↦ μ.rnDeriv volume (y + (-c)) := by
    have hraw := Measure.rnDeriv_map_affine (volume : Measure ℝ)
      (ContinuousLinearEquiv.refl ℝ ℝ) c μ
    rw [← hmap] at hraw
    filter_upwards [hraw] with y hy
    simpa [hdet, happly, sub_eq_add_neg] using hy
  rw [densityEssSup_def, essSup_congr_ae hrn]
  have hmeas : Measurable (μ.rnDeriv volume) := Measure.measurable_rnDeriv μ volume
  have hsub : Measurable (fun x : ℝ ↦ x + (-c)) := measurable_id.add_const (-c)
  change essSup ((μ.rnDeriv volume) ∘ fun y ↦ y + (-c)) volume = _
  rw [← essSup_map_measure_of_measurable hmeas hsub.aemeasurable,
    map_add_right_eq_self volume (-c), densityEssSup_def]

/-- Translating an s-finite Borel measure on `ℝ` preserves its real essential density supremum. -/
theorem densityMax_map_add_const (μ : Measure ℝ) [SFinite μ] (c : ℝ) :
    densityMax (μ.map (· + c)) = densityMax μ := by
  rw [densityMax_def, densityEssSup_map_add_const, densityMax_def]

/-- Rescaling an s-finite Borel measure on `ℝ` by `c` scales its essential density supremum by
`ENNReal.ofReal |c|⁻¹` (with both sides equal to `0` when `c = 0`, where the pushforward is
concentrated at `0`). -/
theorem densityEssSup_map_const_mul (μ : Measure ℝ) [SFinite μ] (c : ℝ) :
    densityEssSup (μ.map (c * ·)) = ENNReal.ofReal |c|⁻¹ * densityEssSup μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hsing : μ.map ((0 : ℝ) * ·) ⟂ₘ volume := by
      refine ⟨{0}ᶜ, (measurableSet_singleton 0).compl, ?_, ?_⟩
      · rw [Measure.map_apply (measurable_const_mul 0) (measurableSet_singleton 0).compl]
        have hpre : ((0 : ℝ) * ·) ⁻¹' {0}ᶜ = ∅ := by
          ext x
          simp
        rw [hpre, measure_empty]
      · simp
    rw [densityEssSup_eq_zero_of_mutuallySingular hsing]
    simp
  · let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
    have hA : (fun x : ℝ ↦ c * x) = fun x ↦ 0 + A x := by
      ext x
      simp [A]
    have hAlin : (A : ℝ →ₗ[ℝ] ℝ) = c • LinearMap.id := by
      ext
      simp [A]
    have hdet : LinearMap.det (A : ℝ →ₗ[ℝ] ℝ) = c := by
      rw [hAlin, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
    have hAsymm : ∀ y : ℝ, A.symm y = c⁻¹ * y := fun y ↦ by
      have h := A.apply_symm_apply y
      simp only [A, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0,
        smul_eq_mul] at h
      exact (eq_inv_mul_iff_mul_eq₀ hc).mpr h
    have hrn : (μ.map (c * ·)).rnDeriv volume =ᵐ[volume]
        fun y ↦ ENNReal.ofReal |c|⁻¹ * μ.rnDeriv volume (c⁻¹ * y) := by
      have hraw := Measure.rnDeriv_map_affine (volume : Measure ℝ) A 0 μ
      rw [← hA] at hraw
      filter_upwards [hraw] with y hy
      simpa [hdet, hAsymm, abs_inv] using hy
    rw [densityEssSup_def, essSup_congr_ae hrn, ENNReal.essSup_const_mul]
    have hmeas : Measurable (μ.rnDeriv volume) := Measure.measurable_rnDeriv μ volume
    have hinv_meas : Measurable (fun y : ℝ ↦ c⁻¹ * y) := measurable_const_mul c⁻¹
    have hvol : (volume : Measure ℝ).map (c⁻¹ * ·) = ENNReal.ofReal |c| • volume := by
      simpa [smul_eq_mul] using Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hc)
    have hne : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
    change ENNReal.ofReal |c|⁻¹ * essSup ((μ.rnDeriv volume) ∘ fun y ↦ c⁻¹ * y) volume = _
    rw [← essSup_map_measure_of_measurable hmeas hinv_meas.aemeasurable, hvol,
      essSup_ennreal_smul_measure hne, densityEssSup_def]

/-- Rescaling an s-finite Borel measure on `ℝ` by `c` scales its real essential density supremum
by `|c|⁻¹` (with both sides equal to `0` when `c = 0` or `densityEssSup μ = ⊤`). -/
theorem densityMax_map_const_mul (μ : Measure ℝ) [SFinite μ] (c : ℝ) :
    densityMax (μ.map (c * ·)) = |c|⁻¹ * densityMax μ := by
  rw [densityMax_def, densityEssSup_map_const_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg c)), densityMax_def]

/-- Right-scaling an s-finite Borel measure on `ℝ` by `c` scales its essential density supremum
by `ENNReal.ofReal |c|⁻¹` (with both sides equal to `0` when `c = 0`). -/
theorem densityEssSup_map_mul_const (μ : Measure ℝ) [SFinite μ] (c : ℝ) :
    densityEssSup (μ.map (· * c)) = ENNReal.ofReal |c|⁻¹ * densityEssSup μ := by
  have hfn : (fun x : ℝ ↦ x * c) = fun x ↦ c * x := funext fun x ↦ mul_comm x c
  rw [hfn, densityEssSup_map_const_mul]

/-- Right-scaling an s-finite Borel measure on `ℝ` by `c` scales its real essential density
supremum by `|c|⁻¹` (with both sides equal to `0` when `c = 0` or `densityEssSup μ = ⊤`). -/
theorem densityMax_map_mul_const (μ : Measure ℝ) [SFinite μ] (c : ℝ) :
    densityMax (μ.map (· * c)) = |c|⁻¹ * densityMax μ := by
  have hfn : (fun x : ℝ ↦ x * c) = fun x ↦ c * x := funext fun x ↦ mul_comm x c
  rw [hfn, densityMax_map_const_mul]

/-! ### Bridges to `pdf` and `withDensity` -/

/-- The essential density supremum of the law `P.map X` equals the essential supremum of
Mathlib's `pdf X P volume`. -/
theorem densityEssSup_eq_essSup_pdf {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) :
    densityEssSup (P.map X) = essSup (pdf X P volume) volume := by
  rw [densityEssSup_def, pdf_def]

/-- The essential density supremum of `volume.withDensity f` equals `essSup f volume` for any
Lebesgue a.e. measurable `f : ℝ → ℝ≥0∞`. -/
theorem densityEssSup_withDensity {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    densityEssSup (volume.withDensity f) = essSup f volume := by
  rw [densityEssSup_def, essSup_congr_ae (Measure.rnDeriv_withDensity₀ volume hf)]

/-- The essential density supremum of `volume.withDensity (fun x ↦ ENNReal.ofReal (p x))` equals
`essSup (fun x ↦ ENNReal.ofReal (p x)) volume` for any Lebesgue a.e. measurable `p : ℝ → ℝ`. -/
theorem densityEssSup_withDensity_ofReal {p : ℝ → ℝ} (hp : AEMeasurable p volume) :
    densityEssSup (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      essSup (fun x ↦ ENNReal.ofReal (p x)) volume :=
  densityEssSup_withDensity hp.ennreal_ofReal

/-- An almost-everywhere upper bound `p ≤ M` implies `densityEssSup ≤ ENNReal.ofReal M` for the
weighted measure `volume.withDensity (fun x ↦ ENNReal.ofReal (p x))`. -/
theorem densityEssSup_withDensity_ofReal_le {p : ℝ → ℝ} {M : ℝ}
    (hp_le : ∀ᵐ x ∂volume, p x ≤ M) :
    densityEssSup (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≤ ENNReal.ofReal M := by
  have hle : (fun x ↦ ENNReal.ofReal (p x)) ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M :=
    hp_le.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx
  exact densityEssSup_le_of_le_smul
    ((withDensity_mono hle).trans_eq (withDensity_const (ENNReal.ofReal M)))

/-- An almost-everywhere upper bound `p ≤ M` with `0 ≤ M` implies `densityMax ≤ M` for the
weighted measure `volume.withDensity (fun x ↦ ENNReal.ofReal (p x))`. -/
theorem densityMax_withDensity_ofReal_le {p : ℝ → ℝ} {M : ℝ}
    (hp_le : ∀ᵐ x ∂volume, p x ≤ M) (hM : 0 ≤ M) :
    densityMax (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≤ M := by
  rw [densityMax_def]
  calc
    (densityEssSup (volume.withDensity fun x ↦ ENNReal.ofReal (p x))).toReal
        ≤ (ENNReal.ofReal M).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (densityEssSup_withDensity_ofReal_le hp_le)
    _ = M := ENNReal.toReal_ofReal hM

/-! ### Continuous and half-line-continuous densities -/

private lemma essSup_coe_eq_iSup_of_continuousOn_Ioi {q : ℝ → ℝ≥0}
    (hq_cont : ContinuousOn q (Set.Ioi 0)) (hq_zero : ∀ x ≤ 0, q x = 0) :
    essSup (fun x ↦ (q x : ℝ≥0∞)) volume = ⨆ x ∈ Set.Ioi (0 : ℝ), (q x : ℝ≥0∞) := by
  have hi : (⨆ x : ℝ, (q x : ℝ≥0∞)) = ⨆ x ∈ Set.Ioi (0 : ℝ), (q x : ℝ≥0∞) := by
    refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun x _ ↦ le_iSup (fun y ↦ (q y : ℝ≥0∞)) x)
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · exact le_biSup (fun x ↦ (q x : ℝ≥0∞)) hx
    · have hq0 : q x = 0 := hq_zero x (not_lt.mp hx)
      simp [hq0]
  rw [← hi]
  refine (iSup_eq_essSup fun x a ha ↦ ?_).symm
  have hx : x ∈ Set.Ioi (0 : ℝ) := by
    by_contra hnx
    have hq0 : q x = 0 := hq_zero x (not_lt.mp hnx)
    simp [hq0] at ha
  have hcont : ContinuousOn (fun y : ℝ ↦ (q y : ℝ≥0∞)) (Set.Ioi 0) :=
    ENNReal.continuous_coe.comp_continuousOn hq_cont
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ∩ (fun y : ℝ ↦ (q y : ℝ≥0∞)) ⁻¹' Set.Ioi a) :=
    hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have hne : (Set.Ioi (0 : ℝ) ∩ (fun y : ℝ ↦ (q y : ℝ≥0∞)) ⁻¹' Set.Ioi a).Nonempty :=
    ⟨x, hx, ha⟩
  exact fun hzero ↦ hopen.measure_ne_zero volume hne (measure_mono_null inter_subset_right hzero)

/-- For a nonnegative density `p` continuous on `(0, ∞)` and vanishing on `(-∞, 0]`, the
essential density supremum equals the pointwise supremum over `(0, ∞)` in `ℝ≥0∞`. -/
theorem densityEssSup_withDensity_of_continuousOn_Ioi {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Ioi 0)) (hp_nn : ∀ x, 0 ≤ p x) (hp_zero : ∀ x ≤ 0, p x = 0) :
    densityEssSup (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      ⨆ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (p x) := by
  let q : ℝ → ℝ≥0 := fun x ↦ ⟨p x, hp_nn x⟩
  have hq_eq (x : ℝ) : ENNReal.ofReal (p x) = (q x : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (hp_nn x)
  have hq_cont : ContinuousOn q (Set.Ioi 0) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hp_cont).nnRealMk fun _ ↦ hp_nn _)
  have hq_zero : ∀ x ≤ 0, q x = 0 := fun x hx ↦ NNReal.eq (hp_zero x hx)
  have hq_meas : Measurable fun x ↦ (q x : ℝ≥0∞) := by
    have hpiece : (fun x ↦ (q x : ℝ≥0∞)) = (Set.Ioi (0 : ℝ)).piecewise
        (fun x ↦ (q x : ℝ≥0∞)) 0 := by
      ext x
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · simp [Set.piecewise_eq_of_mem, hx]
      · simp [Set.piecewise_eq_of_notMem, hx, hq_zero x (not_lt.mp hx)]
    rw [hpiece]
    exact ContinuousOn.measurable_piecewise (ENNReal.continuous_coe.comp_continuousOn hq_cont)
      continuous_zero.continuousOn measurableSet_Ioi
  simp_rw [hq_eq]
  rw [densityEssSup_withDensity hq_meas.aemeasurable]
  exact essSup_coe_eq_iSup_of_continuousOn_Ioi hq_cont hq_zero

/-- If `p` vanishes on `(-∞, 0]` and is bounded above on `(0, ∞)`, then the essential density
supremum of `volume.withDensity (fun x ↦ ENNReal.ofReal (p x))` is finite. -/
theorem densityEssSup_withDensity_of_continuousOn_Ioi_ne_top {p : ℝ → ℝ}
    (hp_zero : ∀ x ≤ 0, p x = 0) (hp_bdd : BddAbove (p '' Set.Ioi 0)) :
    densityEssSup (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≠ ⊤ := by
  let M := max 0 (sSup (p '' Set.Ioi 0))
  have hle : ∀ x : ℝ, p x ≤ M := by
    intro x
    by_cases hx : 0 < x
    · exact (le_csSup hp_bdd ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · rw [hp_zero x (not_lt.mp hx)]
      exact le_max_left _ _
  exact (lt_of_le_of_lt (densityEssSup_withDensity_ofReal_le (Filter.Eventually.of_forall hle))
    ENNReal.ofReal_lt_top).ne

/-- For a bounded nonnegative density `p` continuous on `(0, ∞)` and vanishing on `(-∞, 0]`, the
real essential density supremum equals `sSup (p '' Set.Ioi 0)`. -/
theorem densityMax_withDensity_of_continuousOn_Ioi {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Ioi 0)) (hp_nn : ∀ x, 0 ≤ p x) (hp_zero : ∀ x ≤ 0, p x = 0)
    (hp_bdd : BddAbove (p '' Set.Ioi 0)) :
    densityMax (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) = sSup (p '' Set.Ioi 0) := by
  have hne : (p '' Set.Ioi 0).Nonempty := ⟨p 1, 1, zero_lt_one, rfl⟩
  have hM_nn : 0 ≤ sSup (p '' Set.Ioi 0) :=
    (hp_nn 1).trans (le_csSup hp_bdd ⟨1, zero_lt_one, rfl⟩)
  have hle_all : ∀ x : ℝ, p x ≤ sSup (p '' Set.Ioi 0) := by
    intro x
    by_cases hx : 0 < x
    · exact le_csSup hp_bdd ⟨x, hx, rfl⟩
    · rw [hp_zero x (not_lt.mp hx)]
      exact hM_nn
  have hfin : densityEssSup (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≠ ⊤ :=
    densityEssSup_withDensity_of_continuousOn_Ioi_ne_top hp_zero hp_bdd
  refine le_antisymm
    (densityMax_withDensity_ofReal_le (Filter.Eventually.of_forall hle_all) hM_nn)
    (csSup_le hne ?_)
  rintro y ⟨x, hx, rfl⟩
  rw [densityMax_def, densityEssSup_withDensity_of_continuousOn_Ioi hp_cont hp_nn hp_zero]
  have hle_iSup : ENNReal.ofReal (p x) ≤ ⨆ z ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (p z) :=
    le_biSup (fun z ↦ ENNReal.ofReal (p z)) hx
  have hfin' : (⨆ z ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (p z)) ≠ ⊤ := by
    rwa [← densityEssSup_withDensity_of_continuousOn_Ioi hp_cont hp_nn hp_zero]
  calc
    p x = (ENNReal.ofReal (p x)).toReal := (ENNReal.toReal_ofReal (hp_nn x)).symm
    _ ≤ (⨆ z ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (p z)).toReal :=
        ENNReal.toReal_mono hfin' hle_iSup

private lemma essSup_coe_eq_iSup_of_continuous {q : ℝ → ℝ≥0} (hq_cont : Continuous q) :
    essSup (fun x ↦ (q x : ℝ≥0∞)) volume = ⨆ x : ℝ, (q x : ℝ≥0∞) := by
  refine (iSup_eq_essSup fun x a ha ↦ ?_).symm
  have hcont : Continuous fun y : ℝ ↦ (q y : ℝ≥0∞) := ENNReal.continuous_coe.comp hq_cont
  exact (isOpen_Ioi.preimage hcont).measure_ne_zero volume ⟨x, ha⟩

/-- For a continuous nonnegative density `p : ℝ → ℝ`, the essential density supremum of
`volume.withDensity (fun x ↦ ENNReal.ofReal (p x))` equals `⨆ x : ℝ, ENNReal.ofReal (p x)`. -/
theorem densityEssSup_withDensity_of_continuous {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_nn : ∀ x, 0 ≤ p x) :
    densityEssSup (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      ⨆ x : ℝ, ENNReal.ofReal (p x) := by
  let q : ℝ → ℝ≥0 := fun x ↦ ⟨p x, hp_nn x⟩
  have hq_eq : (fun x ↦ ENNReal.ofReal (p x)) = fun x ↦ (q x : ℝ≥0∞) :=
    funext fun x ↦ ENNReal.ofReal_eq_coe_nnreal (hp_nn x)
  have hq_cont : Continuous q := hp_cont.nnRealMk hp_nn
  have hq_meas : AEMeasurable (fun x ↦ (q x : ℝ≥0∞)) volume :=
    (ENNReal.continuous_coe.comp hq_cont).measurable.aemeasurable
  simp_rw [hq_eq]
  rw [densityEssSup_withDensity hq_meas]
  exact essSup_coe_eq_iSup_of_continuous hq_cont

/-- If `p : ℝ → ℝ` is bounded above, then the essential density supremum of
`volume.withDensity (fun x ↦ ENNReal.ofReal (p x))` is finite. -/
theorem densityEssSup_withDensity_of_continuous_ne_top {p : ℝ → ℝ}
    (hp_bdd : BddAbove (Set.range p)) :
    densityEssSup (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≠ ⊤ := by
  have hle : ∀ x : ℝ, p x ≤ sSup (Set.range p) := fun x ↦ le_csSup hp_bdd (Set.mem_range_self x)
  exact (lt_of_le_of_lt (densityEssSup_withDensity_ofReal_le (Filter.Eventually.of_forall hle))
    ENNReal.ofReal_lt_top).ne

/-- For a bounded continuous nonnegative density `p : ℝ → ℝ`, the real essential density supremum
equals `sSup (Set.range p)`. -/
theorem densityMax_withDensity_of_continuous {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_bdd : BddAbove (Set.range p)) :
    densityMax (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) = sSup (Set.range p) := by
  have hM_nn : 0 ≤ sSup (Set.range p) :=
    (hp_nn 0).trans (le_csSup hp_bdd (Set.mem_range_self 0))
  have hle_all : ∀ x : ℝ, p x ≤ sSup (Set.range p) :=
    fun x ↦ le_csSup hp_bdd (Set.mem_range_self x)
  have hfin : densityEssSup (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≠ ⊤ :=
    densityEssSup_withDensity_of_continuous_ne_top hp_bdd
  refine le_antisymm
    (densityMax_withDensity_ofReal_le (Filter.Eventually.of_forall hle_all) hM_nn)
    (csSup_le (Set.range_nonempty p) ?_)
  rintro y ⟨x, rfl⟩
  rw [densityMax_def, densityEssSup_withDensity_of_continuous hp_cont hp_nn]
  have hfin' : (⨆ z : ℝ, ENNReal.ofReal (p z)) ≠ ⊤ := by
    rwa [← densityEssSup_withDensity_of_continuous hp_cont hp_nn]
  calc
    p x = (ENNReal.ofReal (p x)).toReal := (ENNReal.toReal_ofReal (hp_nn x)).symm
    _ ≤ (⨆ z : ℝ, ENNReal.ofReal (p z)).toReal :=
        ENNReal.toReal_mono hfin' (le_iSup (fun z ↦ ENNReal.ofReal (p z)) x)

/-! ### Positivity and non-degeneracy for laws with PDF -/

/-- A real random variable on a probability space admitting a Lebesgue density has strictly
positive essential density supremum. -/
theorem densityEssSup_pos_of_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} [HasPDF X P] :
    0 < densityEssSup (P.map X) := by
  rw [pos_iff_ne_zero]
  intro hzero
  rw [densityEssSup_eq_essSup_pdf, ENNReal.essSup_eq_zero_iff] at hzero
  have hint : ∫⁻ x, pdf X P volume x ∂volume = 0 := by
    rw [lintegral_congr_ae hzero]
    simp
  rw [pdf.lintegral_eq_measure_univ, measure_univ] at hint
  exact one_ne_zero hint

/-- A real random variable on a probability space admitting a Lebesgue density has nonzero
extended-nonnegative variance `evariance X P`. -/
theorem evariance_ne_zero_of_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} [HasPDF X P] :
    evariance X P ≠ 0 := by
  intro hzero
  have hXm : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hae : X =ᵐ[P] fun _ ↦ P[X] := (evariance_eq_zero_iff hXm).mp hzero
  have hmap : P.map X = Measure.dirac P[X] := by
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hac_le : P.map X ≪ volume := HasPDF.absolutelyContinuous
  have hac : (P.map X) {P[X]} = 0 := hac_le (measure_singleton P[X])
  rw [hmap, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hac
  exact one_ne_zero hac

/-- A square-integrable real random variable on a probability space admitting a Lebesgue density
has strictly positive variance `Var[X; P]`. -/
theorem variance_pos_of_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} [HasPDF X P] (hX2 : MemLp X 2 P) :
    0 < Var[X; P] :=
  ENNReal.ofReal_pos.mp
    ((ofReal_variance hX2).symm ▸ pos_iff_ne_zero.mpr evariance_ne_zero_of_hasPDF)

/-! ### Characteristic-function inversion bounds -/

/-- For a finite Borel measure on `ℝ` with integrable characteristic function, the essential
density supremum equals the pointwise supremum of the Fourier inversion density
`MeasureTheory.Measure.charFunDensity`. -/
theorem densityEssSup_eq_iSup_charFunDensity {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (charFun μ)) :
    densityEssSup μ = ⨆ x : ℝ, ENNReal.ofReal (μ.charFunDensity x) := by
  conv_lhs => rw [Measure.eq_withDensity_charFunDensity hint]
  exact densityEssSup_withDensity_of_continuous Measure.continuous_charFunDensity
    Measure.charFunDensity_nonneg

/-- A finite Borel measure on `ℝ` with integrable characteristic function has finite essential
density supremum. -/
theorem densityEssSup_ne_top_of_integrable_charFun {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (charFun μ)) :
    densityEssSup μ ≠ ⊤ := by
  conv_lhs => rw [Measure.eq_withDensity_charFunDensity hint]
  have hle : ∀ᵐ x ∂volume, μ.charFunDensity x ≤ (2 * Real.pi)⁻¹ * ∫ t, ‖charFun μ t‖ :=
    Filter.Eventually.of_forall (Measure.charFunDensity_le μ)
  exact (lt_of_le_of_lt (densityEssSup_withDensity_ofReal_le hle) ENNReal.ofReal_lt_top).ne

/-- For a finite Borel measure on `ℝ` with integrable characteristic function, `densityMax μ`
equals the real supremum `sSup (Set.range μ.charFunDensity)`. -/
theorem densityMax_eq_sSup_charFunDensity {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (charFun μ)) :
    densityMax μ = sSup (Set.range μ.charFunDensity) := by
  have hbdd : BddAbove (Set.range μ.charFunDensity) := by
    refine ⟨(2 * Real.pi)⁻¹ * ∫ t, ‖charFun μ t‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Measure.charFunDensity_le μ x
  conv_lhs => rw [Measure.eq_withDensity_charFunDensity hint]
  exact densityMax_withDensity_of_continuous Measure.continuous_charFunDensity
    Measure.charFunDensity_nonneg hbdd

/-- For a finite Borel measure on `ℝ` with integrable characteristic function, `densityMax μ` is
bounded above by `(2π)⁻¹ * ∫ t, ‖charFun μ t‖`. -/
theorem densityMax_le_of_integrable_charFun {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (charFun μ)) :
    densityMax μ ≤ (2 * Real.pi)⁻¹ * ∫ t, ‖charFun μ t‖ := by
  have hM : 0 ≤ (2 * Real.pi)⁻¹ * ∫ t, ‖charFun μ t‖ :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le Real.pi_pos.le))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  conv_lhs => rw [Measure.eq_withDensity_charFunDensity hint]
  exact densityMax_withDensity_ofReal_le
    (Filter.Eventually.of_forall (Measure.charFunDensity_le μ)) hM

/-! ### Uniform measures and benchmark witnesses -/

/-- The essential density supremum of the uniform measure on `(a, b]` with `a < b` is
`ENNReal.ofReal ((b - a)⁻¹)`. -/
theorem densityEssSup_uniformMeasure {a b : ℝ} (hab : a < b) :
    densityEssSup (TauCeti.Probability.uniformMeasure a b) = ENNReal.ofReal ((b - a)⁻¹) := by
  rw [densityEssSup_def, essSup_congr_ae TauCeti.Probability.rnDeriv_uniformMeasure]
  have hfn : (fun x ↦ pdf.uniformPDF (Set.Ioc a b) x volume) =
      (Set.Ioc a b).indicator fun _ ↦ ENNReal.ofReal ((b - a)⁻¹) := by
    ext x
    rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
    by_cases hx : x ∈ Set.Ioc a b
    · simp [hx]
    · simp [hx]
  have hne : volume.restrict (Set.Ioc a b) ≠ 0 := by
    intro h0
    have hvol : volume (Set.Ioc a b) = 0 := by
      simpa using congrArg (fun m : Measure ℝ ↦ m Set.univ) h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hvol
    linarith
  rw [hfn, ENNReal.essSup_indicator_eq_essSup_restrict measurableSet_Ioc.nullMeasurableSet]
  exact essSup_const _ hne

/-- The real essential density supremum of the uniform measure on `(a, b]` with `a < b` is
`(b - a)⁻¹`. -/
theorem densityMax_uniformMeasure {a b : ℝ} (hab : a < b) :
    densityMax (TauCeti.Probability.uniformMeasure a b) = (b - a)⁻¹ := by
  rw [densityMax_def, densityEssSup_uniformMeasure hab,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr hab).le)]

/-- Positive benchmark witness: the uniform measure on `(0, 2]` has `densityMax = 1 / 2`. -/
theorem densityMax_uniformMeasure_zero_two :
    densityMax (TauCeti.Probability.uniformMeasure 0 2) = 1 / 2 := by
  rw [densityMax_uniformMeasure (by norm_num)]
  norm_num

/-- Negative benchmark witness: the point mass at `0` has `densityEssSup (Measure.dirac 0) = 0`. -/
theorem densityEssSup_dirac_zero : densityEssSup (Measure.dirac (0 : ℝ)) = 0 :=
  densityEssSup_dirac 0

end ProbabilityTheory
