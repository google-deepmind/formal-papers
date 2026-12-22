/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.LatticeFourier.HausdorffYoung
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# The Hausdorff–Young Fourier Transform Operator on `L^p(E)`

On any finite-dimensional real inner product space `E` and any exponent `1 ≤ p ≤ 2` with Hölder
conjugate `p' = p.conjExponent`, this module extends the Fourier transform from Schwartz functions
to a continuous `ℂ`-linear contraction

`MeasureTheory.fourierTransformLp E p hp₂ : Lp ℂ p volume →L[ℂ] Lp ℂ p.conjExponent volume`

of operator norm at most `1`, reusing the `L¹ ∩ Lᵖ` Hausdorff–Young inequality
`MeasureTheory.Integrable.eLpNorm_fourier_le` from `TauCeti.Analysis.Fourier.HausdorffYoung`.

Via the continuous embedding `Lp → 𝓢'(E, ℂ)`
(`TauCeti.Analysis.Distribution.TemperedDistribution.Lp`), we show that `fourierTransformLp` agrees
with the distributional Fourier transform everywhere on `L^p(E)`, agrees almost everywhere with the
classical Fourier integral `𝓕 f` on `L¹(E) ∩ L^p(E)`, and agrees almost everywhere with Mathlib's
unitary `L²` Fourier transform `Lp.fourierTransformₗᵢ` at `p = 2`. We then deduce almost-everywhere
translation, forward-difference, symmetric-difference, and iterated coordinate-difference
modulation identities on `L^p(E)`.

## Main declarations

* `MeasureTheory.instFactOneLeConjExponent`: `Fact (1 ≤ p.conjExponent)` for every `p : ℝ≥0∞`.
* `MeasureTheory.fourierTransformLp`: continuous `ℂ`-linear Hausdorff–Young Fourier transform
  `Lp ℂ p volume →L[ℂ] Lp ℂ p.conjExponent volume` for `1 ≤ p ≤ 2`.
* `MeasureTheory.fourierTransformLp_toLp_schwartz`: agreement with `𝓕` on Schwartz functions.
* `MeasureTheory.fourierTransformLp_toTemperedDistribution_eq`: agreement with the distributional
  Fourier transform on `𝓢'(E, ℂ)`.
* `MeasureTheory.norm_fourierTransformLp_le`, `MeasureTheory.eLpNorm_fourierTransformLp_le`:
  Hausdorff–Young contraction bounds `‖fourierTransformLp E p hp₂‖ ≤ 1` and
  `eLpNorm (fourierTransformLp E p hp₂ f) p.conjExponent volume ≤ eLpNorm f p volume`.
* `MeasureTheory.fourierTransformLp_eq_fourier_ae`: agreement with the Fourier integral on
  `L¹(E) ∩ L^p(E)`.
* `MeasureTheory.fourierTransformLp_two_eq`: agreement with the unitary `L²` Fourier transform
  at `p = 2`.
* `MeasureTheory.fourierTransformLp_translate_ae`, `MeasureTheory.fourierTransformLp_diff_ae`,
  `MeasureTheory.fourierTransformLp_symmDiff_ae`,
  `MeasureTheory.fourierTransformLp_iteratedCoordDiff_ae`: translation and difference modulation
  formulas in `L^p(E)`.
* `MeasureTheory.exists_nonzero_fourierTransformLp`: non-vacuity witness on `ℝ`.

## References

* J. Haddad, *New criteria on positive-definite distributions*, arXiv:2511.09281 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set SchwartzMap
open scoped ENNReal NNReal InnerProductSpace FourierTransform

namespace MeasureTheory

open PaperLib.MeasureTheory (iteratedCoordDiff iteratedCoordDiff_apply)

/-- Every conjugate exponent `p.conjExponent = 1 + (p - 1)⁻¹` satisfies `1 ≤ p.conjExponent`. -/
instance instFactOneLeConjExponent (p : ℝ≥0∞) : Fact (1 ≤ p.conjExponent) :=
  ⟨le_self_add⟩

section HausdorffYoungLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem schwartz_norm_fourier_toLp_le {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (φ : 𝓢(E, ℂ)) :
    ‖(SchwartzMap.toLpCLM ℂ (E := E) ℂ p.conjExponent volume) (𝓕 φ)‖ ≤
      1 * ‖(SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume) φ‖ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hq₀ : p.conjExponent ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  rw [one_mul, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply, Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm ((𝓕 φ).toLp p.conjExponent volume : E → ℂ) p.conjExponent volume =
      eLpNorm (𝓕 (φ : E → ℂ)) p.conjExponent volume := by
    rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp (𝓕 φ) hq₀ volume)]
    exact eLpNorm_congr_ae (ae_of_all _ fun ξ ↦ congrFun (SchwartzMap.fourier_coe φ) ξ)
  have h2 : eLpNorm (φ.toLp p volume : E → ℂ) p volume = eLpNorm (φ : E → ℂ) p volume :=
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ hp₀ volume)
  rw [h1, h2]
  exact ENNReal.toReal_mono (φ.memLp p hp₀ volume).eLpNorm_lt_top.ne
    (φ.integrable.eLpNorm_fourier_le hp.out hp₂)

private def schwartzRangeFourierCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    LinearMap.range (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume).toLinearMap →L[ℂ]
      Lp ℂ p.conjExponent (volume : Measure E) :=
  let e := (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume).toLinearMap
  let f := (SchwartzMap.toLpCLM ℂ (E := E) ℂ p.conjExponent volume).toLinearMap.comp
    (SchwartzMap.fourierTransformCLM ℂ (V := E) (E := ℂ)).toLinearMap
  have hker : LinearMap.ker e ≤ LinearMap.ker f := fun φ hφ ↦ by
    rw [LinearMap.mem_ker] at hφ ⊢
    have h := schwartz_norm_fourier_toLp_le hp₂ φ
    change (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume) φ = 0 at hφ
    rw [hφ, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  (((LinearMap.ker e).liftQ f hker).comp e.quotKerEquivRange.symm.toLinearMap).mkContinuous 1
    fun ⟨y, φ, hφ⟩ ↦ by
      have hq : e.quotKerEquivRange.symm ⟨y, φ, hφ⟩ = Submodule.Quotient.mk φ := by
        subst hφ
        exact LinearMap.quotKerEquivRange_symm_apply_image e φ _
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply]
      change ‖(SchwartzMap.toLpCLM ℂ (E := E) ℂ p.conjExponent volume) (𝓕 φ)‖ ≤ 1 * ‖y‖
      rw [← hφ]
      exact schwartz_norm_fourier_toLp_le hp₂ φ

variable (E) in
/-- **The Hausdorff–Young Fourier transform operator on `L^p(E)`** for `1 ≤ p ≤ 2`, obtained as
the unique continuous `ℂ`-linear extension of the Schwartz Fourier transform from the dense
subspace `𝓢(E, ℂ) ⊆ L^p(E)` into `L^{p'}(E)`. -/
def fourierTransformLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    Lp ℂ p (volume : Measure E) →L[ℂ] Lp ℂ p.conjExponent (volume : Measure E) :=
  (schwartzRangeFourierCLM p hp₂).extend
    (LinearMap.range (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume).toLinearMap).subtypeL

/-- On a Schwartz function `φ ∈ 𝓢(E, ℂ)`, `fourierTransformLp` equals the `L^{p'}` class of
`𝓕 φ`. -/
@[simp]
theorem fourierTransformLp_toLp_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (φ : 𝓢(E, ℂ)) :
    fourierTransformLp E p hp₂ (φ.toLp p volume) = (𝓕 φ).toLp p.conjExponent volume := by
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hdense0 : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume).toLinearMap :=
    SchwartzMap.denseRange_toLpCLM hp_ne_top
  have hdense :
      DenseRange
        (LinearMap.range (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume).toLinearMap).subtypeL := by
    rw [DenseRange] at hdense0 ⊢
    convert hdense0 using 1
    ext u
    simp [Set.mem_range]
  let e := (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume).toLinearMap
  have hext := (schwartzRangeFourierCLM p hp₂).extend_eq hdense
    isUniformEmbedding_subtypeVal.isUniformInducing ⟨e φ, LinearMap.mem_range_self e φ⟩
  have hval : schwartzRangeFourierCLM p hp₂ ⟨e φ, LinearMap.mem_range_self e φ⟩ =
      (𝓕 φ).toLp p.conjExponent volume := by
    dsimp only [schwartzRangeFourierCLM, LinearMap.mkContinuous_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    rfl
  exact hext.trans hval

/-- **Hausdorff–Young operator norm bound:** `‖fourierTransformLp E p hp₂‖ ≤ 1` for `1 ≤ p ≤ 2`. -/
theorem norm_fourierTransformLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    ‖fourierTransformLp E p hp₂‖ ≤ 1 := by
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume).toLinearMap :=
    SchwartzMap.denseRange_toLpCLM hp_ne_top
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  refine hdense.induction (fun v hv ↦ ?_) (isClosed_le (by fun_prop) (by fun_prop)) u
  rcases hv with ⟨φ, rfl⟩
  simpa [fourierTransformLp_toLp_schwartz hp₂ φ] using schwartz_norm_fourier_toLp_le hp₂ φ

/-- **Hausdorff–Young `eLpNorm` bound on `L^p(E)`:** for `1 ≤ p ≤ 2` and any `f ∈ L^p(E)`,
`eLpNorm (fourierTransformLp E p hp₂ f) p.conjExponent volume ≤ eLpNorm f p volume`. -/
theorem eLpNorm_fourierTransformLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (volume : Measure E)) :
    eLpNorm (fourierTransformLp E p hp₂ f) p.conjExponent volume ≤ eLpNorm f p volume := by
  have hnorm : ‖fourierTransformLp E p hp₂ f‖ ≤ ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_fourierTransformLp_le hp₂) (norm_nonneg f))
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hnorm

/-- `fourierTransformLp` agrees with the distributional Fourier transform on `𝓢'(E, ℂ)`. -/
theorem fourierTransformLp_toTemperedDistribution_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (volume : Measure E)) :
    ((fourierTransformLp E p hp₂ f : Lp ℂ p.conjExponent (volume : Measure E)) : 𝓢'(E, ℂ)) =
      𝓕 (f : 𝓢'(E, ℂ)) := by
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume) :=
    SchwartzMap.denseRange_toLpCLM hp_ne_top
  refine congrFun (hdense.equalizer
    ((Lp.toTemperedDistributionCLM ℂ volume p.conjExponent).continuous.comp
      (fourierTransformLp E p hp₂).continuous)
    ((FourierTransform.fourierCLM ℂ 𝓢'(E, ℂ)).continuous.comp
      (Lp.toTemperedDistributionCLM ℂ volume p).continuous)
    (funext fun φ ↦ ?_)) f
  simp [TemperedDistribution.fourier_toTemperedDistributionCLM_eq]

/-- On `L¹(E) ∩ L^p(E)` (`1 ≤ p ≤ 2`), `fourierTransformLp` agrees almost everywhere with the
classical Fourier integral `𝓕 f`. -/
theorem fourierTransformLp_eq_fourier_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2) {f : E → ℂ}
    (hf₁ : Integrable f) (hfp : MemLp f p volume) :
    (fourierTransformLp E p hp₂ (hfp.toLp f) : E → ℂ) =ᵐ[volume] 𝓕 f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hf₁.continuous_fourier.locallyIntegrable
    fun φ ↦ ?_
  rw [fourierTransformLp_toTemperedDistribution_eq]
  exact Lp.fourier_toTemperedDistribution_apply _ hf₁ hfp.coeFn_toLp φ

/-- At `p = 2`, `fourierTransformLp` agrees almost everywhere with Mathlib's unitary `L²` Fourier
transform `Lp.fourierTransformₗᵢ`. -/
theorem fourierTransformLp_two_eq (f : Lp ℂ 2 (volume : Measure E)) :
    (fourierTransformLp E 2 le_rfl f : E → ℂ) =ᵐ[volume]
      (𝓕 f : Lp ℂ 2 (volume : Measure E)) := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
    ((Lp.memLp (𝓕 f : Lp ℂ 2 (volume : Measure E))).locallyIntegrable one_le_two) fun φ ↦ ?_
  rw [fourierTransformLp_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq,
    Lp.toTemperedDistribution_apply]

/-! ### Translation and difference modulation identities -/

private theorem memLp_modulate (q : ℝ≥0∞) (h : E) (u : Lp ℂ q (volume : Measure E)) :
    MemLp (fun ξ ↦ (Real.fourierChar ⟪ξ, h⟫_ℝ : ℂ) * u ξ) q volume := by
  have hc : Continuous fun ξ : E ↦ (Real.fourierChar ⟪ξ, h⟫_ℝ : ℂ) :=
    continuous_subtypeVal.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  refine MemLp.mono (Lp.memLp u)
    (hc.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_mul, Circle.norm_coe, one_mul]

private def modulateLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (h : E) :
    Lp ℂ q (volume : Measure E) →L[ℂ] Lp ℂ q (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_modulate q h u).toLp
        (fun ξ ↦ (Real.fourierChar ⟪ξ, h⟫_ℝ : ℂ) * u ξ)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_modulate q h (u + v)).coeFn_toLp, (memLp_modulate q h u).coeFn_toLp,
          (memLp_modulate q h v).coeFn_toLp, Lp.coeFn_add u v,
          Lp.coeFn_add ((memLp_modulate q h u).toLp _) ((memLp_modulate q h v).toLp _)]
          with ξ h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_modulate q h (c • u)).coeFn_toLp, (memLp_modulate q h u).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c ((memLp_modulate q h u).toLp _)] with ξ h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    1 fun u ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
      change eLpNorm ((memLp_modulate q h u).toLp _) q volume ≤ eLpNorm u q volume
      rw [eLpNorm_congr_ae (memLp_modulate q h u).coeFn_toLp]
      refine eLpNorm_mono_ae (memLp_modulate q h u).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
      rw [norm_mul, Circle.norm_coe, one_mul]

private theorem coeFn_modulateLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (h : E)
    (u : Lp ℂ q (volume : Measure E)) :
    (modulateLp q h u : E → ℂ) =ᵐ[volume] fun ξ ↦ (Real.fourierChar ⟪ξ, h⟫_ℝ : ℂ) * u ξ :=
  (memLp_modulate q h u).coeFn_toLp

private theorem fourierTransformLp_translateLp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) (h : E)
    (u : Lp ℂ p (volume : Measure E)) :
    fourierTransformLp E p hp₂ (Measure.translateLp volume p h u) =
      modulateLp p.conjExponent h (fourierTransformLp E p hp₂ u) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hq₀ : p.conjExponent ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume) :=
    SchwartzMap.denseRange_toLpCLM hp_ne_top
  refine congrFun (hdense.equalizer
    ((fourierTransformLp E p hp₂).continuous.comp (Measure.translateLp volume p h).continuous)
    ((modulateLp p.conjExponent h).continuous.comp (fourierTransformLp E p hp₂).continuous)
    (funext fun φ ↦ ?_)) u
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  have htr_mem : MemLp (fun x ↦ φ (x + h)) p volume :=
    (φ.memLp p hp₀ volume).comp_measurePreserving (measurePreserving_add_right volume h)
  have htr_int : Integrable (fun x ↦ φ (x + h)) :=
    (measurePreserving_add_right volume h).integrable_comp_of_integrable φ.integrable
  have htr_eq : Measure.translateLp volume p h (φ.toLp p volume) =
      htr_mem.toLp (fun x ↦ φ (x + h)) := by
    refine Lp.ext ?_
    have h1 := Measure.coeFn_translateLp h (φ.toLp p volume)
    have h2 : (fun x ↦ (φ.toLp p volume : E → ℂ) (x + h)) =ᵐ[volume] fun x ↦ φ (x + h) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (SchwartzMap.coeFn_toLp φ hp₀ volume)
    exact h1.trans (h2.trans htr_mem.coeFn_toLp.symm)
  rw [htr_eq]
  refine Lp.ext ?_
  have hLHS := fourierTransformLp_eq_fourier_ae hp₂ htr_int htr_mem
  have hRHS1 := coeFn_modulateLp p.conjExponent h (fourierTransformLp E p hp₂ (φ.toLp p volume))
  have hRHS2 : (fourierTransformLp E p hp₂ (φ.toLp p volume) : E → ℂ) =ᵐ[volume]
      𝓕 (φ : E → ℂ) := by
    rw [fourierTransformLp_toLp_schwartz]
    exact (SchwartzMap.coeFn_toLp (𝓕 φ) hq₀ volume).trans
      (ae_of_all _ fun ξ ↦ congrFun (SchwartzMap.fourier_coe φ) ξ)
  have hshift : 𝓕 (fun x ↦ φ (x + h)) =
      fun ξ ↦ (Real.fourierChar ⟪ξ, h⟫_ℝ : ℂ) * 𝓕 (φ : E → ℂ) ξ := by
    have hvf := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      (volume : Measure E) (innerₗ E) (φ : E → ℂ) h
    funext ξ
    have hξ := congrFun hvf ξ
    simp only [Real.fourier_eq, innerₗ_apply_apply, Circle.smul_def, smul_eq_mul,
      real_inner_comm h ξ] at hξ ⊢
    exact hξ
  filter_upwards [hLHS, hRHS1, hRHS2] with ξ h1 h2 h3
  rw [h1, h2, h3, hshift]

/-- **Translation modulation for `fourierTransformLp`:** translating `f ∈ L^p(E)` by `h`
multiplies its `L^p` Fourier transform almost everywhere by `ξ ↦ 𝐞(⟪ξ, h⟫)`. -/
theorem fourierTransformLp_translate_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2) {f : E → ℂ}
    (hfp : MemLp f p volume) (h : E)
    (hft : MemLp (fun x ↦ f (x + h)) p volume :=
      hfp.comp_measurePreserving (measurePreserving_add_right volume h)) :
    (fourierTransformLp E p hp₂ (hft.toLp (fun x ↦ f (x + h))) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.fourierChar ⟪ξ, h⟫_ℝ : ℂ) *
        (fourierTransformLp E p hp₂ (hfp.toLp f) : E → ℂ) ξ := by
  have htr : hft.toLp (fun x ↦ f (x + h)) = Measure.translateLp volume p h (hfp.toLp f) := by
    refine Lp.ext ?_
    have h1 := Measure.coeFn_translateLp h (hfp.toLp f)
    have h2 : (fun x ↦ (hfp.toLp f : E → ℂ) (x + h)) =ᵐ[volume] fun x ↦ f (x + h) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hfp.coeFn_toLp
    exact hft.coeFn_toLp.trans (h2.symm.trans h1.symm)
  rw [htr, fourierTransformLp_translateLp hp₂ h]
  exact coeFn_modulateLp p.conjExponent h _

/-- **Forward difference modulation for `fourierTransformLp`:** the `L^p` Fourier transform of
`x ↦ f (x + h) - f x` equals `ξ ↦ (𝐞(⟪ξ, h⟫) - 1) * (fourierTransformLp E p hp₂ f) ξ` almost
everywhere. -/
theorem fourierTransformLp_diff_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2) {f : E → ℂ}
    (hfp : MemLp f p volume) (h : E)
    (hfd : MemLp (fun x ↦ f (x + h) - f x) p volume :=
      (hfp.comp_measurePreserving (measurePreserving_add_right volume h)).sub hfp) :
    (fourierTransformLp E p hp₂ (hfd.toLp (fun x ↦ f (x + h) - f x)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.fourierChar ⟪ξ, h⟫_ℝ : ℂ) - 1) *
        (fourierTransformLp E p hp₂ (hfp.toLp f) : E → ℂ) ξ := by
  have hft : MemLp (fun x ↦ f (x + h)) p volume :=
    hfp.comp_measurePreserving (measurePreserving_add_right volume h)
  have hsub : hfd.toLp (fun x ↦ f (x + h) - f x) = hft.toLp (fun x ↦ f (x + h)) - hfp.toLp f := by
    refine Lp.ext ?_
    filter_upwards [hfd.coeFn_toLp, hft.coeFn_toLp, hfp.coeFn_toLp,
      Lp.coeFn_sub (hft.toLp (fun x ↦ f (x + h))) (hfp.toLp f)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, h2, h3]
  rw [hsub, map_sub]
  filter_upwards [Lp.coeFn_sub (fourierTransformLp E p hp₂ (hft.toLp _))
    (fourierTransformLp E p hp₂ (hfp.toLp f)),
    fourierTransformLp_translate_ae hp₂ hfp h hft] with ξ h1 h2
  rw [h1, Pi.sub_apply, h2]
  ring

private theorem fourierChar_sub_neg (t : ℝ) :
    (Real.fourierChar t : ℂ) - (Real.fourierChar (-t) : ℂ) =
      2 * Complex.I * Real.sin (2 * Real.pi * t) := by
  rw [Real.fourierChar_apply, Real.fourierChar_apply]
  have hneg : (↑(2 * Real.pi * -t) : ℂ) * Complex.I = -(↑(2 * Real.pi * t) * Complex.I) := by
    push_cast; ring
  rw [hneg, Complex.exp_mul_I, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- **Symmetric difference modulation for `fourierTransformLp`:** the `L^p` Fourier transform of
`x ↦ f (x + h) - f (x - h)` equals `ξ ↦ (2 i sin(2π ⟪ξ, h⟫)) * (fourierTransformLp E p hp₂ f) ξ`
almost everywhere. -/
theorem fourierTransformLp_symmDiff_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2) {f : E → ℂ}
    (hfp : MemLp f p volume) (h : E)
    (hfs : MemLp (fun x ↦ f (x + h) - f (x - h)) p volume :=
      (hfp.comp_measurePreserving (measurePreserving_add_right volume h)).sub
        ((hfp.comp_measurePreserving (measurePreserving_add_right volume (-h))).ae_eq
          (ae_of_all _ fun x ↦ by simp [sub_eq_add_neg]))) :
    (fourierTransformLp E p hp₂ (hfs.toLp (fun x ↦ f (x + h) - f (x - h))) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Complex.I * Real.sin (2 * Real.pi * ⟪ξ, h⟫_ℝ)) *
        (fourierTransformLp E p hp₂ (hfp.toLp f) : E → ℂ) ξ := by
  have hfp1 : MemLp (fun x ↦ f (x + h)) p volume :=
    hfp.comp_measurePreserving (measurePreserving_add_right volume h)
  have hfp2 : MemLp (fun x ↦ f (x + -h)) p volume :=
    hfp.comp_measurePreserving (measurePreserving_add_right volume (-h))
  have hsub : hfs.toLp (fun x ↦ f (x + h) - f (x - h)) =
      hfp1.toLp (fun x ↦ f (x + h)) - hfp2.toLp (fun x ↦ f (x + -h)) := by
    refine Lp.ext ?_
    filter_upwards [hfs.coeFn_toLp, hfp1.coeFn_toLp, hfp2.coeFn_toLp,
      Lp.coeFn_sub (hfp1.toLp _) (hfp2.toLp _)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, h2, h3, ← sub_eq_add_neg]
  rw [hsub, map_sub]
  filter_upwards [Lp.coeFn_sub (fourierTransformLp E p hp₂ (hfp1.toLp _))
    (fourierTransformLp E p hp₂ (hfp2.toLp _)),
    fourierTransformLp_translate_ae hp₂ hfp h hfp1,
    fourierTransformLp_translate_ae hp₂ hfp (-h) hfp2] with ξ h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, inner_neg_right, ← sub_mul, fourierChar_sub_neg]

end HausdorffYoungLp

/-! ### Iterated coordinate differences on `EuclideanSpace ℝ (Fin d)` -/

section IteratedCoordDiffLp

private theorem coeFn_finset_sum_lp {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (s : Finset ι) (F : ι → Lp ℂ p μ) :
    ((∑ i ∈ s, F i : Lp ℂ p μ) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (F i : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ p μ] with x hx
    simpa using hx
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ t, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- Iterated coordinate-wise forward differences preserve `L^p(ℝᵈ)`. -/
theorem memLp_iteratedCoordDiff {d : ℕ} {p : ℝ≥0∞} (h : Fin d → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hfp : MemLp f p volume) :
    MemLp (iteratedCoordDiff h f) p volume := by
  have hsum : iteratedCoordDiff h f =
      fun x ↦ ∑ S : Finset (Fin d),
        (-1 : ℂ) ^ (d - S.card) • f (x + ∑ j ∈ S, h j • EuclideanSpace.single j 1) := by
    funext x
    simp [iteratedCoordDiff_apply]
  rw [hsum]
  classical
  have hfin : ∀ s : Finset (Finset (Fin d)),
      MemLp (fun x ↦ ∑ S ∈ s,
        (-1 : ℂ) ^ (d - S.card) • f (x + ∑ j ∈ S, h j • EuclideanSpace.single j 1)) p volume := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a t ha ih =>
      have hterm : MemLp (fun x ↦ (-1 : ℂ) ^ (d - a.card) •
          f (x + ∑ j ∈ a, h j • EuclideanSpace.single j 1)) p volume := by
        have h1 := (hfp.comp_measurePreserving
          (measurePreserving_add_right volume
            (∑ j ∈ a, h j • EuclideanSpace.single j 1))).const_smul ((-1 : ℂ) ^ (d - a.card))
        exact h1.ae_eq (ae_of_all _ fun _ ↦ rfl)
      exact (hterm.add ih).ae_eq (ae_of_all _ fun x ↦ by simp [Finset.sum_insert ha])
  exact hfin Finset.univ

/-- **Iterated coordinate-difference modulation for `fourierTransformLp`:** on
`EuclideanSpace ℝ (Fin d)`, the `L^p` Fourier transform of `iteratedCoordDiff h f` equals
`ξ ↦ (∏ j, (𝐞(ξ j * h j) - 1)) * (fourierTransformLp _ p hp₂ f) ξ` almost everywhere. -/
theorem fourierTransformLp_iteratedCoordDiff_ae {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (h : Fin d → ℝ) {f : EuclideanSpace ℝ (Fin d) → ℂ} (hfp : MemLp f p volume)
    (hfi : MemLp (iteratedCoordDiff h f) p volume := memLp_iteratedCoordDiff h hfp) :
    (fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ (hfi.toLp (iteratedCoordDiff h f)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ (∏ j : Fin d, ((Real.fourierChar (ξ j * h j) : ℂ) - 1)) *
        (fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ (hfp.toLp f) :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
  let shift : Finset (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun S ↦ ∑ j ∈ S, h j • EuclideanSpace.single j 1
  have hmemS : ∀ S : Finset (Fin d), MemLp (fun x ↦ f (x + shift S)) p volume :=
    fun S ↦ hfp.comp_measurePreserving (measurePreserving_add_right volume (shift S))
  have htoLp_eq : hfi.toLp (iteratedCoordDiff h f) =
      ∑ S : Finset (Fin d), (-1 : ℂ) ^ (d - S.card) • (hmemS S).toLp (fun x ↦ f (x + shift S)) := by
    refine Lp.ext ?_
    have hsum_ae : ((∑ S : Finset (Fin d),
        (-1 : ℂ) ^ (d - S.card) • (hmemS S).toLp (fun x ↦ f (x + shift S)) :
          Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        iteratedCoordDiff h f := by
      have h1 := coeFn_finset_sum_lp (Finset.univ : Finset (Finset (Fin d)))
        (fun S ↦ (-1 : ℂ) ^ (d - S.card) • (hmemS S).toLp (fun x ↦ f (x + shift S)))
      have h2 : ∀ S : Finset (Fin d), ∀ᵐ x ∂volume,
          (((-1 : ℂ) ^ (d - S.card) • (hmemS S).toLp (fun x ↦ f (x + shift S)) :
              Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) x =
            (-1 : ℂ) ^ (d - S.card) * f (x + shift S) := fun S ↦ by
        filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ (d - S.card)) ((hmemS S).toLp _),
          (hmemS S).coeFn_toLp] with x ha hb
        rw [ha, Pi.smul_apply, hb, smul_eq_mul]
      rw [← ae_all_iff] at h2
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, iteratedCoordDiff_apply]
      exact Finset.sum_congr rfl fun S _ ↦ hx2 S
    exact hfi.coeFn_toLp.trans hsum_ae.symm
  rw [htoLp_eq, map_sum]
  simp_rw [map_smul]
  have hsum_out := coeFn_finset_sum_lp (Finset.univ : Finset (Finset (Fin d)))
    (fun S ↦ (-1 : ℂ) ^ (d - S.card) •
      fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ ((hmemS S).toLp _))
  have hterm : ∀ S : Finset (Fin d), ∀ᵐ ξ ∂volume,
      (((-1 : ℂ) ^ (d - S.card) •
        fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ ((hmemS S).toLp _) :
          Lp ℂ p.conjExponent (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) ξ =
        ((-1 : ℂ) ^ (d - S.card) * (Real.fourierChar ⟪ξ, shift S⟫_ℝ : ℂ)) *
          (fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ (hfp.toLp f) :
            EuclideanSpace ℝ (Fin d) → ℂ) ξ := fun S ↦ by
    filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ (d - S.card))
        (fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ ((hmemS S).toLp _)),
      fourierTransformLp_translate_ae hp₂ hfp (shift S) (hmemS S)] with ξ ha hb
    rw [ha, Pi.smul_apply, hb, smul_eq_mul, mul_assoc]
  rw [← ae_all_iff] at hterm
  filter_upwards [hsum_out, hterm] with ξ hξ1 hξ2
  rw [hξ1]
  have hrewrite : ∑ S : Finset (Fin d),
      (((-1 : ℂ) ^ (d - S.card) •
        fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ ((hmemS S).toLp _) :
          Lp ℂ p.conjExponent (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      (∑ S : Finset (Fin d), (-1 : ℂ) ^ (d - S.card) * (Real.fourierChar ⟪ξ, shift S⟫_ℝ : ℂ)) *
        (fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ (hfp.toLp f) :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ ↦ hξ2 S
  rw [hrewrite]
  congr 1
  have hprod : ∏ j : Fin d, ((Real.fourierChar (ξ j * h j) : ℂ) - 1) =
      ∑ S : Finset (Fin d), (-1 : ℂ) ^ (d - S.card) *
        ∏ j ∈ S, (Real.fourierChar (ξ j * h j) : ℂ) := by
    simp_rw [sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, mul_comm]
  rw [hprod]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  have hinner : ⟪ξ, shift S⟫_ℝ = ∑ j ∈ S, ξ j * h j := by
    simp only [shift, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [RCLike.conj_to_real]
    ring
  rw [hinner]
  clear hinner
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, Circle.coe_mul,
      ih (Finset.mem_univ t)]

end IteratedCoordDiffLp

/-- Non-vacuity witness: for every `1 ≤ p ≤ 2`, `fourierTransformLp` on `ℝ` is nonzero on the
indicator of `[0, 1]`. -/
theorem exists_nonzero_fourierTransformLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    ∃ f : Lp ℂ p (volume : Measure ℝ), fourierTransformLp ℝ p hp₂ f ≠ 0 := by
  let g : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ)
  have hvol : volume (Set.Icc (0 : ℝ) 1) < ∞ := by simp
  have hgp : MemLp g p volume := memLp_indicator_const p measurableSet_Icc.nullMeasurableSet 1
    (.inr hvol.ne)
  have hg₁ : Integrable g := integrable_indicator_iff measurableSet_Icc |>.mpr
    (integrableOn_const (hs := hvol.ne))
  refine ⟨hgp.toLp g, fun hzero ↦ ?_⟩
  have hae : (𝓕 g : ℝ → ℂ) =ᵐ[volume] 0 := by
    have h1 := (fourierTransformLp_eq_fourier_ae hp₂ hg₁ hgp).symm
    rw [hzero] at h1
    exact h1.trans (Lp.coeFn_zero ℂ p.conjExponent volume)
  have hcont : Continuous (𝓕 g) := hg₁.continuous_fourier
  have hzero_all : 𝓕 g = 0 := hcont.ae_eq_iff_eq volume continuous_const |>.mp hae
  have h0 : 𝓕 g 0 = 0 := congrFun hzero_all 0
  have h0_one : 𝓕 g 0 = 1 := by
    simp only [Real.fourier_eq, inner_zero_right, neg_zero, AddChar.map_zero_eq_one,
      Circle.smul_def, Circle.coe_one, smul_eq_mul, one_mul, g]
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one]
    simp
  exact one_ne_zero (h0_one.symm.trans h0)

end MeasureTheory
