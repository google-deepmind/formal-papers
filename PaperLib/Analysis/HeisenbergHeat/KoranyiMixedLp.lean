module

public import PaperLib.Analysis.HeisenbergHeat.KoranyiPolar
public import PaperLib.MeasureTheory.Function.MixedLp

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Mixed Radial–Angular Lebesgue Spaces on $\mathbf{H}_n$

This module develops the core theory of mixed radial–angular Lebesgue spaces
$L^p_{|x|_h} L^{\bar p}_\theta(\mathbf{H}_n)$ on `HeisenbergGroupN n` via the Korányi
polar-coordinate decomposition $\mathbf{H}_n \setminus \{1\} \simeq \mathbf{S}_{\mathbf{H}_n}
\times (0, \infty)$ with product measure $\sigma_n \otimes \nu_{2n+1}$.

## Main declarations

* `HeisenbergGroupN.koranyiPolarPullback`, `HeisenbergGroupN.koranyiPolarPullback_def`,
  `HeisenbergGroupN.koranyiPolarPullback_apply`,
  `HeisenbergGroupN.aestronglyMeasurable_koranyiPolarPullback_iff`.
* `HeisenbergGroupN.eKoranyiMixedLpNorm`, `HeisenbergGroupN.koranyiMixedLpNorm`,
  `HeisenbergGroupN.MemKoranyiMixedLp`, `HeisenbergGroupN.koranyiMixedLpSubmodule`,
  and their congruence, homogeneity, Minkowski, and monotonicity API.
* `HeisenbergGroupN.eKoranyiMixedLpNorm_rpow_eq_lintegral`,
  `HeisenbergGroupN.eKoranyiMixedLpNorm_eq_lintegral`, `HeisenbergGroupN.eKoranyiMixedLpNorm_same`,
  `HeisenbergGroupN.koranyiMixedLpNorm_same`, `HeisenbergGroupN.memKoranyiMixedLp_same_iff`,
  `HeisenbergGroupN.eKoranyiMixedLpNorm_comp_dilation`,
  `HeisenbergGroupN.koranyiMixedLpNorm_comp_dilation`,
  `HeisenbergGroupN.MemKoranyiMixedLp.comp_dilation`,
  `HeisenbergGroupN.eKoranyiMixedLpNorm_comp_koranyiNorm`,
  `HeisenbergGroupN.koranyiMixedLpNorm_comp_koranyiNorm`, `HeisenbergGroupN.koranyiPolarTensor`,
  `HeisenbergGroupN.eKoranyiMixedLpNorm_koranyiPolarTensor`,
  `HeisenbergGroupN.memKoranyiMixedLp_koranyiPolarTensor`,
  `HeisenbergGroupN.koranyiMixedLpNorm_koranyiPolarTensor`.
* `HeisenbergGroupN.eKoranyiMixedLpNorm_mono_exponent_right`,
  `HeisenbergGroupN.koranyiMixedLpNorm_le_of_le_exponent_right`,
  `HeisenbergGroupN.MemKoranyiMixedLp.mono_exponent_right`, `HeisenbergGroupN.koranyiSphericalMean`,
  `HeisenbergGroupN.aestronglyMeasurable_koranyiSphericalMean`,
  `HeisenbergGroupN.eKoranyiMixedLpNorm_koranyiSphericalMean_le`,
  `HeisenbergGroupN.koranyiMixedLpNorm_koranyiSphericalMean_le`,
  `HeisenbergGroupN.MemKoranyiMixedLp.koranyiSphericalMean`.
* `HeisenbergGroupN.MemKoranyiMixedLp.integrableOn_ball`,
  `HeisenbergGroupN.MemKoranyiMixedLp.integrableOn_compl_ball_koranyiNorm_neg`,
  `HeisenbergGroupN.MemKoranyiMixedLp.ae_integrable_koranyiSurface`,
  `HeisenbergGroupN.eKoranyiMixedLpNorm_mul_le`, `HeisenbergGroupN.MemKoranyiMixedLp.mul`,
  `HeisenbergGroupN.koranyiMixedLpNorm_mul_le`,
  `HeisenbergGroupN.abs_integral_mul_le_koranyiMixedLpNorm_mul`.

## References

* Zhongci Hang, Xiang Li, Dunyan Yan, *Mixed radial-angular bounds for Hardy-type operators on
  Heisenberg groups*, arXiv:2304.11792 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace HeisenbergGroupN

/-! ### 1. Korányi Polar Pullback and Mixed Radial–Angular $L^p_{|x|_h} L^{\bar{p}}_\theta$ Norm -/

section PullbackAndDefs

private lemma map_subtypeVal_comap_compl_one (n : ℕ) :
    Measure.map (Subtype.val : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)) →
        HeisenbergGroupN n)
      ((volume : Measure (HeisenbergGroupN n)).comap Subtype.val) = volume := by
  rw [map_comap_subtypeVal (measurableSet_singleton _).compl, restrict_compl_singleton]

private noncomputable def polarProdToAmbient (n : ℕ) :
    Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) → HeisenbergGroupN n :=
  fun p ↦ dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n)

private lemma polarProdToAmbient_eq_comp (n : ℕ) :
    polarProdToAmbient n = Subtype.val ∘ (measurableEquivKoranyiSphereProd n).symm := rfl

private lemma measurableEmbedding_polarProdToAmbient (n : ℕ) :
    MeasurableEmbedding (polarProdToAmbient n) := by
  rw [polarProdToAmbient_eq_comp]
  exact (MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comp
    (measurableEquivKoranyiSphereProd n).symm.measurableEmbedding

private lemma measurePreserving_polarProdToAmbient (n : ℕ) :
    MeasurePreserving (polarProdToAmbient n)
      ((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1)))
      (volume : Measure (HeisenbergGroupN n)) := by
  rw [polarProdToAmbient_eq_comp]
  have h1 : MeasurePreserving (measurableEquivKoranyiSphereProd n).symm
      ((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1)))
      ((volume : Measure (HeisenbergGroupN n)).comap Subtype.val) :=
    (measurePreserving_homeomorphKoranyiSphereProd n).symm
  have h2 : MeasurePreserving
      (Subtype.val : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)) →
        HeisenbergGroupN n)
      ((volume : Measure (HeisenbergGroupN n)).comap Subtype.val) volume :=
    ⟨measurable_subtypeVal, map_subtypeVal_comap_compl_one n⟩
  exact h2.comp h1

/-- The **Korányi polar pullback** of `f : HeisenbergGroupN n → ε` to
$\mathbf{S}_{\mathbf{H}_n} \times (0, \infty)$, sending
$(\omega, r) \mapsto f(\delta_r(\omega))$. -/
noncomputable def koranyiPolarPullback {n : ℕ} {ε : Type*} (f : HeisenbergGroupN n → ε)
    (p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ)) : ε :=
  f (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n))

theorem koranyiPolarPullback_def {n : ℕ} {ε : Type*} (f : HeisenbergGroupN n → ε) :
    koranyiPolarPullback f =
      fun p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) ↦
        f (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n)) := rfl

@[simp, grind =]
theorem koranyiPolarPullback_apply {n : ℕ} {ε : Type*} (f : HeisenbergGroupN n → ε)
    (p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ)) :
    koranyiPolarPullback f p = f (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n)) := rfl

private lemma koranyiPolarPullback_eq_comp {n : ℕ} {ε : Type*} (f : HeisenbergGroupN n → ε) :
    koranyiPolarPullback f = f ∘ polarProdToAmbient n := rfl

/-- Almost-everywhere strong measurability of `koranyiPolarPullback f` under
$\sigma_n \otimes \nu_{2n+1}$ is equivalent to almost-everywhere strong measurability of `f` under
Haar `volume` on $\mathbf{H}_n$. -/
theorem aestronglyMeasurable_koranyiPolarPullback_iff {n : ℕ} {ε : Type*} [TopologicalSpace ε]
    {f : HeisenbergGroupN n → ε} :
    AEStronglyMeasurable (koranyiPolarPullback f)
        ((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) ↔
      AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)) := by
  rw [koranyiPolarPullback_eq_comp]
  exact (measurePreserving_polarProdToAmbient n).aestronglyMeasurable_comp_iff
    (measurableEmbedding_polarProdToAmbient n)

private lemma koranyiPolarPullback_ae_eq_iff {n : ℕ} {ε : Type*} {f g : HeisenbergGroupN n → ε} :
    koranyiPolarPullback f =ᵐ[(koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))]
        koranyiPolarPullback g ↔
      f =ᵐ[volume] g := by
  rw [koranyiPolarPullback_eq_comp, koranyiPolarPullback_eq_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ ae_koranyiSurface_prod_volumeIoiPow_of_ae h⟩
  have hmap : ∀ᵐ η ∂Measure.map (polarProdToAmbient n)
      ((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))), f η = g η :=
    (measurableEmbedding_polarProdToAmbient n).ae_map_iff.mpr h
  rwa [(measurePreserving_polarProdToAmbient n).map_eq] at hmap

private lemma eLpNorm_koranyiPolarPullback {n : ℕ} {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : HeisenbergGroupN n → ε) (p : ℝ≥0∞) :
    eLpNorm (koranyiPolarPullback f) p
        ((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) =
      eLpNorm f p (volume : Measure (HeisenbergGroupN n)) := by
  by_cases hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n))
  · have hpb : AEStronglyMeasurable (koranyiPolarPullback f)
        ((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) :=
      aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [eLpNorm_exponent_zero hf, eLpNorm_exponent_zero hpb]
    rcases eq_or_ne p ∞ with rfl | hptop
    · rw [eLpNorm_exponent_top hpb, eLpNorm_exponent_top hf,
        eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm,
        ← (measurePreserving_polarProdToAmbient n).map_eq,
        (measurableEmbedding_polarProdToAmbient n).essSup_map_measure]
      rfl
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hpb,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf]
      congr 1
      exact (measurePreserving_polarProdToAmbient n).lintegral_comp_emb
        (measurableEmbedding_polarProdToAmbient n) (fun η ↦ ‖f η‖ₑ ^ p.toReal)
  · have hnot : ¬ AEStronglyMeasurable (koranyiPolarPullback f)
        ((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) :=
      mt aestronglyMeasurable_koranyiPolarPullback_iff.mp hf
    rw [eLpNorm_of_not_aestronglyMeasurable hnot, eLpNorm_of_not_aestronglyMeasurable hf]

/-- The extended mixed radial–angular Lebesgue seminorm
$\|f\|_{L^p_{|x|_h} L^{\bar p}_\theta(\mathbf{H}_n)} \in [0, \infty]$. -/
noncomputable def eKoranyiMixedLpNorm {n : ℕ} {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : HeisenbergGroupN n → ε) (p pBar : ℝ≥0∞) : ℝ≥0∞ :=
  MeasureTheory.eMixedLpNorm (koranyiPolarPullback f) pBar p
    (koranyiSurfaceMeasure n) (Measure.volumeIoiPow (2 * n + 1))

/-- The real-valued mixed radial–angular Lebesgue seminorm
$\|f\|_{L^p_{|x|_h} L^{\bar p}_\theta(\mathbf{H}_n)} \in [0, \infty)$. -/
noncomputable def koranyiMixedLpNorm {n : ℕ} {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : HeisenbergGroupN n → ε) (p pBar : ℝ≥0∞) : ℝ :=
  (eKoranyiMixedLpNorm f p pBar).toReal

/-- Membership in the Korányi mixed radial–angular Lebesgue space
$L^p_{|x|_h} L^{\bar p}_\theta(\mathbf{H}_n)$. -/
def MemKoranyiMixedLp {n : ℕ} {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : HeisenbergGroupN n → ε) (p pBar : ℝ≥0∞) : Prop :=
  MeasureTheory.MemMixedLp (koranyiPolarPullback f) pBar p
    (koranyiSurfaceMeasure n) (Measure.volumeIoiPow (2 * n + 1))

variable {n : ℕ} {ε : Type*} [TopologicalSpace ε] [ENorm ε]

theorem eKoranyiMixedLpNorm_def (f : HeisenbergGroupN n → ε) (p pBar : ℝ≥0∞) :
    eKoranyiMixedLpNorm f p pBar =
      MeasureTheory.eMixedLpNorm (koranyiPolarPullback f) pBar p
        (koranyiSurfaceMeasure n) (Measure.volumeIoiPow (2 * n + 1)) := rfl

theorem koranyiMixedLpNorm_def (f : HeisenbergGroupN n → ε) (p pBar : ℝ≥0∞) :
    koranyiMixedLpNorm f p pBar = (eKoranyiMixedLpNorm f p pBar).toReal := rfl

theorem memKoranyiMixedLp_def (f : HeisenbergGroupN n → ε) (p pBar : ℝ≥0∞) :
    MemKoranyiMixedLp f p pBar ↔
      MeasureTheory.MemMixedLp (koranyiPolarPullback f) pBar p
        (koranyiSurfaceMeasure n) (Measure.volumeIoiPow (2 * n + 1)) := Iff.rfl

@[simp, grind =]
theorem memKoranyiMixedLp_iff {f : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞} :
    MemKoranyiMixedLp f p pBar ↔
      AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)) ∧
        eKoranyiMixedLpNorm f p pBar < ∞ := by
  rw [memKoranyiMixedLp_def, memMixedLp_iff, aestronglyMeasurable_koranyiPolarPullback_iff,
    eKoranyiMixedLpNorm_def]

theorem MemKoranyiMixedLp.aestronglyMeasurable {f : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞}
    (hf : MemKoranyiMixedLp f p pBar) :
    AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)) :=
  (memKoranyiMixedLp_iff.mp hf).1

theorem MemKoranyiMixedLp.eKoranyiMixedLpNorm_lt_top {f : HeisenbergGroupN n → ε}
    {p pBar : ℝ≥0∞} (hf : MemKoranyiMixedLp f p pBar) :
    eKoranyiMixedLpNorm f p pBar < ∞ :=
  (memKoranyiMixedLp_iff.mp hf).2

theorem MemKoranyiMixedLp.eKoranyiMixedLpNorm_ne_top {f : HeisenbergGroupN n → ε}
    {p pBar : ℝ≥0∞} (hf : MemKoranyiMixedLp f p pBar) :
    eKoranyiMixedLpNorm f p pBar ≠ ∞ :=
  hf.eKoranyiMixedLpNorm_lt_top.ne

theorem ofReal_koranyiMixedLpNorm {f : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞}
    (hf : MemKoranyiMixedLp f p pBar) :
    ENNReal.ofReal (koranyiMixedLpNorm f p pBar) = eKoranyiMixedLpNorm f p pBar :=
  ENNReal.ofReal_toReal hf.eKoranyiMixedLpNorm_ne_top

@[simp]
theorem koranyiMixedLpNorm_nonneg (f : HeisenbergGroupN n → ε) (p pBar : ℝ≥0∞) :
    0 ≤ koranyiMixedLpNorm f p pBar :=
  ENNReal.toReal_nonneg

end PullbackAndDefs

section ZeroExponentsAndAlgebra

variable {n : ℕ}

theorem memKoranyiMixedLp_iff_aestronglyMeasurable {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {f : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞} (hp : p = 0 ∨ pBar = 0) :
    MemKoranyiMixedLp f p pBar ↔
      AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)) := by
  refine ⟨MemKoranyiMixedLp.aestronglyMeasurable, fun hf ↦ ?_⟩
  rw [memKoranyiMixedLp_iff]
  refine ⟨hf, ?_⟩
  have hpb := aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf
  rcases hp with rfl | rfl
  · rw [eKoranyiMixedLpNorm_def, eMixedLpNorm_exponent_zero_right hpb]; exact ENNReal.zero_lt_top
  · rw [eKoranyiMixedLpNorm_def, eMixedLpNorm_exponent_zero_left hpb]; exact ENNReal.zero_lt_top

section Congruence

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε]

theorem eKoranyiMixedLpNorm_congr_ae {f g : HeisenbergGroupN n → ε}
    (hfg : f =ᵐ[volume] g) (p pBar : ℝ≥0∞) :
    eKoranyiMixedLpNorm f p pBar = eKoranyiMixedLpNorm g p pBar :=
  eMixedLpNorm_congr_ae (koranyiPolarPullback_ae_eq_iff.mpr hfg) pBar p

theorem koranyiMixedLpNorm_congr_ae {f g : HeisenbergGroupN n → ε}
    (hfg : f =ᵐ[volume] g) (p pBar : ℝ≥0∞) :
    koranyiMixedLpNorm f p pBar = koranyiMixedLpNorm g p pBar := by
  simp only [koranyiMixedLpNorm_def, eKoranyiMixedLpNorm_congr_ae hfg]

theorem memKoranyiMixedLp_congr_ae {f g : HeisenbergGroupN n → ε}
    (hfg : f =ᵐ[volume] g) (p pBar : ℝ≥0∞) :
    MemKoranyiMixedLp f p pBar ↔ MemKoranyiMixedLp g p pBar := by
  simp only [memKoranyiMixedLp_iff, aestronglyMeasurable_congr hfg,
    eKoranyiMixedLpNorm_congr_ae hfg]

theorem MemKoranyiMixedLp.congr_ae {f g : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞}
    (hf : MemKoranyiMixedLp f p pBar) (hfg : f =ᵐ[volume] g) :
    MemKoranyiMixedLp g p pBar :=
  (memKoranyiMixedLp_congr_ae hfg p pBar).mp hf

end Congruence

section ZeroFun

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

@[to_fun (attr := simp) eKoranyiMixedLpNorm_fun_zero]
theorem eKoranyiMixedLpNorm_zero (n : ℕ) (p pBar : ℝ≥0∞) :
    eKoranyiMixedLpNorm (0 : HeisenbergGroupN n → ε) p pBar = 0 :=
  eMixedLpNorm_zero pBar p (koranyiSurfaceMeasure n) (Measure.volumeIoiPow (2 * n + 1))

@[to_fun (attr := simp) koranyiMixedLpNorm_fun_zero]
theorem koranyiMixedLpNorm_zero (n : ℕ) (p pBar : ℝ≥0∞) :
    koranyiMixedLpNorm (0 : HeisenbergGroupN n → ε) p pBar = 0 := by
  simp [koranyiMixedLpNorm_def]

theorem MemKoranyiMixedLp.zero {p pBar : ℝ≥0∞} :
    MemKoranyiMixedLp (0 : HeisenbergGroupN n → ε) p pBar :=
  memKoranyiMixedLp_iff.mpr ⟨aestronglyMeasurable_zero, by simp⟩

end ZeroFun

section NegSMulAdd

@[simp]
theorem eKoranyiMixedLpNorm_neg {E : Type*} [NormedAddCommGroup E]
    (f : HeisenbergGroupN n → E) (p pBar : ℝ≥0∞) :
    eKoranyiMixedLpNorm (-f) p pBar = eKoranyiMixedLpNorm f p pBar :=
  eMixedLpNorm_neg (koranyiPolarPullback f) pBar p
    (koranyiSurfaceMeasure n) (Measure.volumeIoiPow (2 * n + 1))

@[simp]
theorem koranyiMixedLpNorm_neg {E : Type*} [NormedAddCommGroup E]
    (f : HeisenbergGroupN n → E) (p pBar : ℝ≥0∞) :
    koranyiMixedLpNorm (-f) p pBar = koranyiMixedLpNorm f p pBar := by
  simp [koranyiMixedLpNorm_def]

theorem MemKoranyiMixedLp.neg {E : Type*} [NormedAddCommGroup E]
    {f : HeisenbergGroupN n → E} {p pBar : ℝ≥0∞} (hf : MemKoranyiMixedLp f p pBar) :
    MemKoranyiMixedLp (-f) p pBar :=
  memKoranyiMixedLp_iff.mpr
    ⟨hf.aestronglyMeasurable.neg, by simpa using hf.eKoranyiMixedLpNorm_lt_top⟩

theorem eKoranyiMixedLpNorm_const_smul {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) {f : HeisenbergGroupN n → E}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n))) (p pBar : ℝ≥0∞) :
    eKoranyiMixedLpNorm (c • f) p pBar = ‖c‖ₑ * eKoranyiMixedLpNorm f p pBar :=
  eMixedLpNorm_const_smul c (aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf) pBar p

theorem koranyiMixedLpNorm_const_smul {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) {f : HeisenbergGroupN n → E}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n))) (p pBar : ℝ≥0∞) :
    koranyiMixedLpNorm (c • f) p pBar = ‖c‖ * koranyiMixedLpNorm f p pBar := by
  simp only [koranyiMixedLpNorm_def, eKoranyiMixedLpNorm_const_smul c hf p pBar,
    ENNReal.toReal_mul, toReal_eNorm]

theorem MemKoranyiMixedLp.const_smul {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E]
    [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E] {f : HeisenbergGroupN n → E} {p pBar : ℝ≥0∞}
    (hf : MemKoranyiMixedLp f p pBar) (c : 𝕜) :
    MemKoranyiMixedLp (c • f) p pBar :=
  MeasureTheory.MemMixedLp.const_smul hf c

theorem eKoranyiMixedLpNorm_add_le {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    [ContinuousAdd ε] {f g : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞}
    (hp : 1 ≤ p) (hpBar : 1 ≤ pBar)
    (hfg : AEStronglyMeasurable (f + g) (volume : Measure (HeisenbergGroupN n))) :
    eKoranyiMixedLpNorm (f + g) p pBar ≤
      eKoranyiMixedLpNorm f p pBar + eKoranyiMixedLpNorm g p pBar :=
  eMixedLpNorm_add_le hpBar hp (aestronglyMeasurable_koranyiPolarPullback_iff.mpr hfg)

theorem koranyiMixedLpNorm_add_le {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    [ContinuousAdd ε] {f g : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞}
    (hp : 1 ≤ p) (hpBar : 1 ≤ pBar)
    (hf : MemKoranyiMixedLp f p pBar) (hg : MemKoranyiMixedLp g p pBar) :
    koranyiMixedLpNorm (f + g) p pBar ≤
      koranyiMixedLpNorm f p pBar + koranyiMixedLpNorm g p pBar :=
  mixedLpNorm_add_le hpBar hp hf hg

theorem MemKoranyiMixedLp.add {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    [ContinuousAdd ε] {f g : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞}
    (hp : 1 ≤ p) (hpBar : 1 ≤ pBar)
    (hf : MemKoranyiMixedLp f p pBar) (hg : MemKoranyiMixedLp g p pBar) :
    MemKoranyiMixedLp (f + g) p pBar :=
  MeasureTheory.MemMixedLp.add hpBar hp hf hg

theorem MemKoranyiMixedLp.sub {E : Type*} [NormedAddCommGroup E]
    {f g : HeisenbergGroupN n → E} {p pBar : ℝ≥0∞} (hp : 1 ≤ p) (hpBar : 1 ≤ pBar)
    (hf : MemKoranyiMixedLp f p pBar) (hg : MemKoranyiMixedLp g p pBar) :
    MemKoranyiMixedLp (f - g) p pBar :=
  MeasureTheory.MemMixedLp.sub hpBar hp hf hg

theorem eKoranyiMixedLpNorm_mono_ae {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : HeisenbergGroupN n → E} {g : HeisenbergGroupN n → F}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)))
    (hfg : ∀ᵐ η ∂(volume : Measure (HeisenbergGroupN n)), ‖f η‖ ≤ ‖g η‖) (p pBar : ℝ≥0∞) :
    eKoranyiMixedLpNorm f p pBar ≤ eKoranyiMixedLpNorm g p pBar :=
  eMixedLpNorm_mono_ae (aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf)
    (ae_koranyiSurface_prod_volumeIoiPow_of_ae hfg) pBar p

theorem MemKoranyiMixedLp.of_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : HeisenbergGroupN n → E} {g : HeisenbergGroupN n → F} {p pBar : ℝ≥0∞}
    (hg : MemKoranyiMixedLp g p pBar)
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)))
    (hfg : ∀ᵐ η ∂(volume : Measure (HeisenbergGroupN n)), ‖f η‖ ≤ ‖g η‖) :
    MemKoranyiMixedLp f p pBar :=
  MeasureTheory.MemMixedLp.of_le hg (aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf)
    (ae_koranyiSurface_prod_volumeIoiPow_of_ae hfg)

/-- For `1 ≤ p` and `1 ≤ pBar`, functions in `MemKoranyiMixedLp · p pBar` form a `𝕜`-submodule. -/
def koranyiMixedLpSubmodule (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (n : ℕ) (p pBar : ℝ≥0∞) (hp : 1 ≤ p) (hpBar : 1 ≤ pBar) :
    Submodule 𝕜 (HeisenbergGroupN n → E) where
  carrier := {f | MemKoranyiMixedLp f p pBar}
  zero_mem' := MemKoranyiMixedLp.zero
  add_mem' hf hg := hf.add hp hpBar hg
  smul_mem' c _ hf := hf.const_smul c

@[simp]
theorem mem_koranyiMixedLpSubmodule {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {n : ℕ} {p pBar : ℝ≥0∞} {hp : 1 ≤ p} {hpBar : 1 ≤ pBar}
    {f : HeisenbergGroupN n → E} :
    f ∈ koranyiMixedLpSubmodule 𝕜 E n p pBar hp hpBar ↔ MemKoranyiMixedLp f p pBar :=
  Iff.rfl

end NegSMulAdd

end ZeroExponentsAndAlgebra

/-! ### 2. Integral Formula, Diagonal $p = \bar{p}$, Dilation Scaling, and Radial/Tensor Norms -/

section IntegralDiagonalScaling

section IntegralAndDiagonal

variable {n : ℕ} {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

/-- Explicit `p`-th power integral formula for `eKoranyiMixedLpNorm f p pBar`. -/
theorem eKoranyiMixedLpNorm_rpow_eq_lintegral {f : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hpBar0 : pBar ≠ 0) (hpBar : pBar ≠ ∞)
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n))) :
    eKoranyiMixedLpNorm f p pBar ^ p.toReal =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n + 1)) *
        (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          ‖f (dilation r (ω : HeisenbergGroupN n))‖ₑ ^ pBar.toReal
          ∂koranyiSurfaceMeasure n) ^ (p.toReal / pBar.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpb := aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf
  rw [eKoranyiMixedLpNorm_def, eMixedLpNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hpb.eLpNorm_prod_left, one_div,
    ENNReal.rpow_inv_rpow hp_pos.ne']
  have hcongr : (fun r : Set.Ioi (0 : ℝ) ↦
      ‖eLpNorm (fun ω ↦ koranyiPolarPullback f (ω, r)) pBar (koranyiSurfaceMeasure n)‖ₑ ^
        p.toReal) =ᵐ[Measure.volumeIoiPow (2 * n + 1)]
      fun r : Set.Ioi (0 : ℝ) ↦
        (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          ‖f (dilation (r : ℝ) (ω : HeisenbergGroupN n))‖ₑ ^ pBar.toReal
          ∂koranyiSurfaceMeasure n) ^ (p.toReal / pBar.toReal) := by
    filter_upwards [hpb.prodMk_right] with r hr
    rw [eNorm_eq_self, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpBar0 hpBar hr,
      ← ENNReal.rpow_mul, one_div_mul_eq_div]
    rfl
  rw [lintegral_congr_ae hcongr]
  exact TauCeti.lintegral_volumeIoiPow (2 * n + 1) fun r : ℝ ↦
    (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
      ‖f (dilation r (ω : HeisenbergGroupN n))‖ₑ ^ pBar.toReal
      ∂koranyiSurfaceMeasure n) ^ (p.toReal / pBar.toReal)

/-- Explicit double-integral formula for `eKoranyiMixedLpNorm f p pBar`. -/
theorem eKoranyiMixedLpNorm_eq_lintegral {f : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hpBar0 : pBar ≠ 0) (hpBar : pBar ≠ ∞)
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n))) :
    eKoranyiMixedLpNorm f p pBar =
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n + 1)) *
        (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          ‖f (dilation r (ω : HeisenbergGroupN n))‖ₑ ^ pBar.toReal
          ∂koranyiSurfaceMeasure n) ^ (p.toReal / pBar.toReal)) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← eKoranyiMixedLpNorm_rpow_eq_lintegral hp0 hp hpBar0 hpBar hf, one_div,
    ENNReal.rpow_rpow_inv hp_pos.ne']

theorem eKoranyiMixedLpNorm_same {f : HeisenbergGroupN n → ε}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n))) (p : ℝ≥0∞) :
    eKoranyiMixedLpNorm f p p = eLpNorm f p (volume : Measure (HeisenbergGroupN n)) := by
  rw [eKoranyiMixedLpNorm_def,
    eMixedLpNorm_eq_eLpNorm_prod (aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf) p,
    eLpNorm_koranyiPolarPullback]

theorem koranyiMixedLpNorm_same {E : Type*} [NormedAddCommGroup E]
    {f : HeisenbergGroupN n → E}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n))) (p : ℝ≥0∞) :
    koranyiMixedLpNorm f p p = lpNorm f p (volume : Measure (HeisenbergGroupN n)) := by
  rw [koranyiMixedLpNorm_def, lpNorm, eKoranyiMixedLpNorm_same hf p]

/-- Diagonal membership characterization for nonzero exponents:
`MemKoranyiMixedLp f p p ↔ MemLp f p volume`. -/
theorem memKoranyiMixedLp_same_iff {f : HeisenbergGroupN n → ε} {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemKoranyiMixedLp f p p ↔ MemLp f p (volume : Measure (HeisenbergGroupN n)) := by
  rw [memKoranyiMixedLp_def, memMixedLp_same_iff hp, memLp_iff_eLpNorm_of_ne_zero hp,
    memLp_iff_eLpNorm_of_ne_zero hp, eLpNorm_koranyiPolarPullback]

end IntegralAndDiagonal

section DilationScaling

variable {n : ℕ}

private noncomputable def mulIoiHomeomorph (r : ℝ) (hr : 0 < r) :
    Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ) where
  toFun s := ⟨r * (s : ℝ), mul_pos hr s.property⟩
  invFun t := ⟨r⁻¹ * (t : ℝ), mul_pos (inv_pos.mpr hr) t.property⟩
  left_inv s := Subtype.ext <| by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  right_inv t := Subtype.ext <| by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _

private lemma volumeIoiPow_apply_eq_setLIntegral (k : ℕ) {U : Set (Set.Ioi (0 : ℝ))}
    (hU : MeasurableSet U) :
    Measure.volumeIoiPow k U =
      ∫⁻ s in (Subtype.val '' U), (1 : ℝ≥0∞) * ENNReal.ofReal (s ^ (k : ℝ)) := by
  have hS : MeasurableSet (Subtype.val '' U) :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ioi).measurableSet_image.mpr hU
  let h_ind : ℝ → ℝ≥0∞ := fun s ↦ if hs : 0 < s then U.indicator 1 ⟨s, hs⟩ else 0
  have h_eq : U.indicator 1 = fun s : Set.Ioi (0 : ℝ) ↦ h_ind (s : ℝ) := by
    ext s
    have hs : (0 : ℝ) < s := s.property
    simp [h_ind, hs]
  rw [← lintegral_indicator_one hU, h_eq, TauCeti.lintegral_volumeIoiPow k h_ind,
    ← lintegral_indicator hS]
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ k) * h_ind s =
      (Subtype.val '' U).indicator (fun s : ℝ ↦ (1 : ℝ≥0∞) * ENNReal.ofReal (s ^ (k : ℝ))) s := by
    intro s (hs : 0 < s)
    have hs_mem : s ∈ Subtype.val '' U ↔ ⟨s, hs⟩ ∈ U :=
      ⟨fun ⟨⟨_, _⟩, hin, h⟩ ↦ by subst h; exact hin, fun hin ↦ ⟨⟨s, hs⟩, hin, rfl⟩⟩
    by_cases hmem : ⟨s, hs⟩ ∈ U
    · simp [h_ind, hs, hmem, hs_mem.mpr hmem, Real.rpow_natCast]
    · simp [h_ind, hs, hmem, mt hs_mem.mp hmem]
  have hle_Ioi : (Subtype.val '' U) ⊆ Set.Ioi (0 : ℝ) := by
    rintro s ⟨⟨_, hs'⟩, _, rfl⟩; exact hs'
  have h_ind_eq :
      (Subtype.val '' U).indicator (fun s : ℝ ↦ (1 : ℝ≥0∞) * ENNReal.ofReal (s ^ (k : ℝ))) =
      (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ (Subtype.val '' U).indicator
        (fun s : ℝ ↦ (1 : ℝ≥0∞) * ENNReal.ofReal (s ^ (k : ℝ))) s) := by
    ext s
    by_cases hs : s ∈ Subtype.val '' U
    · simp [hs, hle_Ioi hs]
    · by_cases hs0 : s ∈ Set.Ioi (0 : ℝ) <;> simp [hs, hs0]
  rw [h_ind_eq, lintegral_indicator measurableSet_Ioi]
  exact setLIntegral_congr_fun measurableSet_Ioi hcongr

private lemma map_mulIoiHomeomorph_volumeIoiPow (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Measure.map (mulIoiHomeomorph r hr) (Measure.volumeIoiPow k) =
      ENNReal.ofReal (r ^ (-((k : ℝ) + 1))) • Measure.volumeIoiPow k := by
  ext U hU
  let e := mulIoiHomeomorph r hr
  have he_meas : Measurable e := e.continuous.measurable
  have hT : MeasurableSet (Subtype.val '' (e ⁻¹' U)) :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ioi).measurableSet_image.mpr (he_meas hU)
  have hST : ∀ s : ℝ, s ∈ Subtype.val '' (e ⁻¹' U) ↔ r * s ∈ Subtype.val '' U := fun s ↦ by
    constructor
    · rintro ⟨⟨s', hs'⟩, hs_mem, rfl⟩; exact ⟨e ⟨s', hs'⟩, hs_mem, rfl⟩
    · rintro ⟨⟨t', ht'⟩, ht_mem, hts⟩
      have hs' : 0 < s := by
        by_contra hle; push Not at hle
        have : r * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le hle
        linarith [show (0 : ℝ) < t' from ht']
      refine ⟨⟨s, hs'⟩, ?_, rfl⟩
      simpa [e, show e ⟨s, hs'⟩ = ⟨t', ht'⟩ from Subtype.ext hts.symm] using ht_mem
  have hT0 : Subtype.val '' (e ⁻¹' U) ⊆ Set.Ici (0 : ℝ) := by
    rintro s ⟨⟨_, hs'⟩, _, rfl⟩; exact hs'.le
  rw [Measure.map_apply he_meas hU, volumeIoiPow_apply_eq_setLIntegral k (he_meas hU),
    smul_apply, smul_eq_mul, volumeIoiPow_apply_eq_setLIntegral k hU]
  simpa using TauCeti.setLIntegral_comp_mul_left_mul_rpow (fun _ ↦ 1) hr hT hST hT0 (k : ℝ)

private lemma eKoranyiMixedLpNorm_comp_dilation_aux {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : HeisenbergGroupN n → ε) {r : ℝ} (hr : 0 < r) (p pBar : ℝ≥0∞) :
    eKoranyiMixedLpNorm (fun η ↦ f (dilation r η)) p pBar =
      ENNReal.ofReal (r ^ (-(2 * n + 2 : ℝ))) ^ (1 / p).toReal *
        eKoranyiMixedLpNorm f p pBar := by
  let e : Set.Ioi (0 : ℝ) ≃ᵐ Set.Ioi (0 : ℝ) := (mulIoiHomeomorph r hr).toMeasurableEquiv
  let g : Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun t ↦
    eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
      koranyiPolarPullback f (ω, t)) pBar (koranyiSurfaceMeasure n)
  have hsec : (fun s : Set.Ioi (0 : ℝ) ↦
      eLpNorm (fun ω ↦ koranyiPolarPullback (fun η ↦ f (dilation r η)) (ω, s)) pBar
        (koranyiSurfaceMeasure n)) = g ∘ e := by
    ext s; congr 1; ext ω
    change f (dilation r (dilation (s : ℝ) (ω : HeisenbergGroupN n))) =
      f (dilation (r * (s : ℝ)) (ω : HeisenbergGroupN n))
    rw [dilation_dilation]
  rw [eKoranyiMixedLpNorm_def, eMixedLpNorm_def, hsec, ← e.measurableEmbedding.eLpNorm_map_measure,
    show Measure.map e (Measure.volumeIoiPow (2 * n + 1)) =
      Measure.map (mulIoiHomeomorph r hr) (Measure.volumeIoiPow (2 * n + 1)) from rfl,
    map_mulIoiHomeomorph_volumeIoiPow (2 * n + 1) hr]
  have hc0 : ENNReal.ofReal (r ^ (-((2 * n + 1 : ℕ) + 1 : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
  rw [eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul,
    show -(((2 * n + 1 : ℕ) : ℝ) + 1) = -(2 * n + 2 : ℝ) by push_cast; ring,
    eKoranyiMixedLpNorm_def, eMixedLpNorm_def]

/-- **Parabolic dilation scaling of `eKoranyiMixedLpNorm`**. -/
theorem eKoranyiMixedLpNorm_comp_dilation {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : HeisenbergGroupN n → ε) {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} (_hp0 : p ≠ 0) (_hp : p ≠ ∞)
    (pBar : ℝ≥0∞) :
    eKoranyiMixedLpNorm (fun η ↦ f (dilation r η)) p pBar =
      ENNReal.ofReal (r ^ (-((2 * n + 2 : ℝ) / p.toReal))) * eKoranyiMixedLpNorm f p pBar := by
  rw [eKoranyiMixedLpNorm_comp_dilation_aux f hr p pBar, one_div, ENNReal.toReal_inv,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le,
    neg_mul, div_eq_mul_inv]

/-- Real-valued parabolic dilation scaling of `koranyiMixedLpNorm`. -/
theorem koranyiMixedLpNorm_comp_dilation {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (f : HeisenbergGroupN n → ε) {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (pBar : ℝ≥0∞) :
    koranyiMixedLpNorm (fun η ↦ f (dilation r η)) p pBar =
      r ^ (-((2 * n + 2 : ℝ) / p.toReal)) * koranyiMixedLpNorm f p pBar := by
  rw [koranyiMixedLpNorm_def, eKoranyiMixedLpNorm_comp_dilation f hr hp0 hp pBar,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), koranyiMixedLpNorm_def]

theorem MemKoranyiMixedLp.comp_dilation {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {f : HeisenbergGroupN n → ε} {p pBar : ℝ≥0∞} (hf : MemKoranyiMixedLp f p pBar)
    {r : ℝ} (hr : 0 < r) :
    MemKoranyiMixedLp (fun η ↦ f (dilation r η)) p pBar := by
  rw [memKoranyiMixedLp_iff]
  refine ⟨?_, ?_⟩
  · have hcomp : (fun η : HeisenbergGroupN n ↦ f (dilation r η)) =
        f ∘ (HomogeneousGroup.dilationHomeomorph r hr) := by
      ext η; exact congrArg f (homogeneousGroup_dilation_eq r η).symm
    have hqmp : MeasurePreserving (HomogeneousGroup.dilationHomeomorph r hr)
        (volume : Measure (HeisenbergGroupN n))
        (ENNReal.ofReal (r ^ (-(2 * n + 2 : ℝ))) • (volume : Measure (HeisenbergGroupN n))) := by
      refine ⟨(HomogeneousGroup.dilationHomeomorph r hr).continuous.measurable, ?_⟩
      change Measure.map (fun η ↦ HomogeneousGroup.dilation r η) volume = _
      simp_rw [homogeneousGroup_dilation_eq]; exact map_dilation_volume hr
    rw [hcomp]
    exact (hf.aestronglyMeasurable.smul_measure _).comp_measurePreserving hqmp
  · rw [eKoranyiMixedLpNorm_comp_dilation_aux f hr p pBar]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      ENNReal.ofReal_ne_top) hf.eKoranyiMixedLpNorm_lt_top

end DilationScaling

section RadialAndTensor

/-- Mixed radial–angular norm of a radial function $\eta \mapsto \varphi(|\eta|_{\mathbf{H}_n})$
for $\bar p \ne 0$. -/
theorem eKoranyiMixedLpNorm_comp_koranyiNorm {n : ℕ} {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {φ : ℝ → ε}
    (hφ : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ φ (r : ℝ))
      (Measure.volumeIoiPow (2 * n + 1)))
    (p : ℝ≥0∞) {pBar : ℝ≥0∞} (hpBar : pBar ≠ 0) :
    eKoranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ φ (koranyiNorm η)) p pBar =
      (koranyiSurfaceMeasure n Set.univ) ^ (pBar⁻¹).toReal *
        eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ φ (r : ℝ)) p (Measure.volumeIoiPow (2 * n + 1)) := by
  have hinner : ∀ r : Set.Ioi (0 : ℝ),
      eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
          koranyiPolarPullback (fun η : HeisenbergGroupN n ↦ φ (koranyiNorm η)) (ω, r))
        pBar (koranyiSurfaceMeasure n) =
      (koranyiSurfaceMeasure n Set.univ) ^ (pBar⁻¹).toReal * ‖φ (r : ℝ)‖ₑ := fun r ↦ by
    have hfun : (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        koranyiPolarPullback (fun η : HeisenbergGroupN n ↦ φ (koranyiNorm η)) (ω, r)) =
        fun _ ↦ φ (r : ℝ) := by
      ext ω
      rw [koranyiPolarPullback_apply, koranyiNorm_dilation, abs_of_pos r.property,
        koranyiNorm_coe_sphere, mul_one]
    rw [hfun, eLpNorm_const (φ (r : ℝ)) hpBar (koranyiSurfaceMeasure_ne_zero n),
      one_div, ENNReal.toReal_inv, mul_comm]
  rw [eKoranyiMixedLpNorm_def, eMixedLpNorm_def]
  simp_rw [hinner]
  rw [eLpNorm_const_mul_ennreal hφ.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hφ]

/-- Real-valued mixed radial–angular norm of a radial function. -/
theorem koranyiMixedLpNorm_comp_koranyiNorm {n : ℕ} {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {φ : ℝ → ε}
    (hφ : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ φ (r : ℝ))
      (Measure.volumeIoiPow (2 * n + 1)))
    (p : ℝ≥0∞) {pBar : ℝ≥0∞} (hpBar : pBar ≠ 0) :
    koranyiMixedLpNorm (fun η : HeisenbergGroupN n ↦ φ (koranyiNorm η)) p pBar =
      koranyiSphereArea n ^ (pBar⁻¹).toReal *
        (eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ φ (r : ℝ)) p
          (Measure.volumeIoiPow (2 * n + 1))).toReal := by
  rw [koranyiMixedLpNorm_def, eKoranyiMixedLpNorm_comp_koranyiNorm hφ p hpBar,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Measure.real, ← koranyiSphereArea_def]

/-- Polar tensor-product function $\eta \mapsto v(|\eta|_{\mathbf{H}_n}) \cdot u(\omega(\eta))$. -/
noncomputable def koranyiPolarTensor {n : ℕ} {𝕜 E : Type*} [SMul 𝕜 E]
    (u : Metric.sphere (1 : HeisenbergGroupN n) 1 → E) (v : ℝ → 𝕜) (η : HeisenbergGroupN n) : E :=
  v (koranyiNorm η) • u (koranyiDirection η)

theorem koranyiPolarTensor_def {n : ℕ} {𝕜 E : Type*} [SMul 𝕜 E]
    (u : Metric.sphere (1 : HeisenbergGroupN n) 1 → E) (v : ℝ → 𝕜) :
    koranyiPolarTensor u v = fun η : HeisenbergGroupN n ↦
      v (koranyiNorm η) • u (koranyiDirection η) := rfl

@[simp]
theorem koranyiPolarTensor_apply {n : ℕ} {𝕜 E : Type*} [SMul 𝕜 E]
    (u : Metric.sphere (1 : HeisenbergGroupN n) 1 → E) (v : ℝ → 𝕜) (η : HeisenbergGroupN n) :
    koranyiPolarTensor u v η = v (koranyiNorm η) • u (koranyiDirection η) := rfl

theorem koranyiPolarTensor_dilation {n : ℕ} {𝕜 E : Type*} [SMul 𝕜 E]
    (u : Metric.sphere (1 : HeisenbergGroupN n) 1 → E) (v : ℝ → 𝕜)
    {r : ℝ} (hr : 0 < r) (η : HeisenbergGroupN n) :
    koranyiPolarTensor u v (dilation r η) =
      v (r * koranyiNorm η) • u (koranyiDirection η) := by
  rw [koranyiPolarTensor_apply, koranyiNorm_dilation, abs_of_pos hr,
    koranyiDirection_dilation_of_pos hr]

private lemma koranyiPolarPullback_koranyiPolarTensor {n : ℕ} {𝕜 E : Type*} [SMul 𝕜 E]
    (u : Metric.sphere (1 : HeisenbergGroupN n) 1 → E) (v : ℝ → 𝕜) :
    koranyiPolarPullback (koranyiPolarTensor u v) =
      fun p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) ↦
        v (p.2 : ℝ) • u p.1 := by
  ext ⟨ω, r⟩
  simp [koranyiPolarPullback_apply, koranyiPolarTensor_apply, koranyiNorm_dilation,
    abs_of_pos r.property, koranyiDirection_dilation_of_pos r.property]

theorem eKoranyiMixedLpNorm_koranyiPolarTensor {n : ℕ} {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {u : Metric.sphere (1 : HeisenbergGroupN n) 1 → E} {v : ℝ → 𝕜}
    (hv : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ))
      (Measure.volumeIoiPow (2 * n + 1)))
    (p pBar : ℝ≥0∞) :
    eKoranyiMixedLpNorm (koranyiPolarTensor u v) p pBar =
      eLpNorm u pBar (koranyiSurfaceMeasure n) *
        eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) p (Measure.volumeIoiPow (2 * n + 1)) := by
  rw [eKoranyiMixedLpNorm_def, koranyiPolarPullback_koranyiPolarTensor,
    eMixedLpNorm_prod_smul hv pBar p]

theorem memKoranyiMixedLp_koranyiPolarTensor {n : ℕ} {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {u : Metric.sphere (1 : HeisenbergGroupN n) 1 → E} {v : ℝ → 𝕜} {p pBar : ℝ≥0∞}
    (hu : MemLp u pBar (koranyiSurfaceMeasure n))
    (hv : MemLp (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) p (Measure.volumeIoiPow (2 * n + 1))) :
    MemKoranyiMixedLp (koranyiPolarTensor u v) p pBar := by
  rw [memKoranyiMixedLp_def, memMixedLp_iff, koranyiPolarPullback_koranyiPolarTensor]
  refine ⟨hv.aestronglyMeasurable.comp_snd.smul hu.aestronglyMeasurable.comp_fst, ?_⟩
  rw [eMixedLpNorm_prod_smul hv.aestronglyMeasurable pBar p]
  exact ENNReal.mul_lt_top hu.eLpNorm_lt_top hv.eLpNorm_lt_top

theorem koranyiMixedLpNorm_koranyiPolarTensor {n : ℕ} {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {u : Metric.sphere (1 : HeisenbergGroupN n) 1 → E} {v : ℝ → 𝕜}
    (hv : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ))
      (Measure.volumeIoiPow (2 * n + 1)))
    (p pBar : ℝ≥0∞) :
    koranyiMixedLpNorm (koranyiPolarTensor u v) p pBar =
      lpNorm u pBar (koranyiSurfaceMeasure n) *
        lpNorm (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) p (Measure.volumeIoiPow (2 * n + 1)) := by
  rw [koranyiMixedLpNorm_def, eKoranyiMixedLpNorm_koranyiPolarTensor hv p pBar,
    ENNReal.toReal_mul, lpNorm, lpNorm]

end RadialAndTensor

end IntegralDiagonalScaling

/-! ### 3. Angular Embedding, Spherical Mean, Local/Exterior Integrability, and Hölder Pairing -/

section EmbeddingMeanIntegrabilityHolder

variable {n : ℕ}

section AngularEmbedding

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

/-- **Angular exponent embedding** for $\bar p_2 \le \bar p_1$. -/
theorem eKoranyiMixedLpNorm_mono_exponent_right {f : HeisenbergGroupN n → ε}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)))
    (p : ℝ≥0∞) {pBar1 pBar2 : ℝ≥0∞} (hpBar : pBar2 ≤ pBar1) :
    eKoranyiMixedLpNorm f p pBar2 ≤
      (koranyiSurfaceMeasure n Set.univ) ^ ((pBar2⁻¹).toReal - (pBar1⁻¹).toReal) *
        eKoranyiMixedLpNorm f p pBar1 := by
  have hpb := aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf
  have hsec : ∀ᵐ r : Set.Ioi (0 : ℝ) ∂Measure.volumeIoiPow (2 * n + 1),
      eLpNorm (fun ω ↦ koranyiPolarPullback f (ω, r)) pBar2 (koranyiSurfaceMeasure n) ≤
        (koranyiSurfaceMeasure n Set.univ) ^ ((pBar2⁻¹).toReal - (pBar1⁻¹).toReal) *
          eLpNorm (fun ω ↦ koranyiPolarPullback f (ω, r)) pBar1 (koranyiSurfaceMeasure n) := by
    filter_upwards [hpb.prodMk_right] with r hr
    simpa only [one_div, ENNReal.toReal_inv, mul_comm] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpBar hr
  rw [eKoranyiMixedLpNorm_def, eKoranyiMixedLpNorm_def, eMixedLpNorm_def, eMixedLpNorm_def]
  have h_eLp_le : eLpNorm (fun t ↦ eLpNorm (fun ω ↦ koranyiPolarPullback f (ω, t)) pBar2
        (koranyiSurfaceMeasure n)) p (Measure.volumeIoiPow (2 * n + 1)) ≤
      eLpNorm (fun t ↦ (koranyiSurfaceMeasure n Set.univ) ^ ((pBar2⁻¹).toReal - (pBar1⁻¹).toReal) *
        eLpNorm (fun ω ↦ koranyiPolarPullback f (ω, t)) pBar1 (koranyiSurfaceMeasure n)) p
        (Measure.volumeIoiPow (2 * n + 1)) := by
    refine eLpNorm_mono_eNorm_ae (hpb.eLpNorm_prod_left (p := pBar2)) ?_
    simpa only [eNorm_eq_self] using hsec
  exact h_eLp_le.trans_eq (eLpNorm_const_mul_ennreal (hpb.eLpNorm_prod_left (p := pBar1)))

/-- Real-valued angular exponent embedding for `koranyiMixedLpNorm`. -/
theorem koranyiMixedLpNorm_le_of_le_exponent_right {f : HeisenbergGroupN n → ε}
    {p pBar1 pBar2 : ℝ≥0∞} (hf : MemKoranyiMixedLp f p pBar1) (hpBar : pBar2 ≤ pBar1) :
    koranyiMixedLpNorm f p pBar2 ≤
      koranyiSphereArea n ^ ((pBar2⁻¹).toReal - (pBar1⁻¹).toReal) *
        koranyiMixedLpNorm f p pBar1 := by
  have hconst_ne :
      (koranyiSurfaceMeasure n Set.univ) ^ ((pBar2⁻¹).toReal - (pBar1⁻¹).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg' (koranyiSurfaceMeasure_pos n)
      (measure_ne_top (koranyiSurfaceMeasure n) Set.univ)
  have hle := eKoranyiMixedLpNorm_mono_exponent_right hf.aestronglyMeasurable p hpBar
  rw [koranyiMixedLpNorm_def, koranyiMixedLpNorm_def]
  calc (eKoranyiMixedLpNorm f p pBar2).toReal
      ≤ ((koranyiSurfaceMeasure n Set.univ) ^ ((pBar2⁻¹).toReal - (pBar1⁻¹).toReal) *
          eKoranyiMixedLpNorm f p pBar1).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hconst_ne hf.eKoranyiMixedLpNorm_ne_top) hle
    _ = koranyiSphereArea n ^ ((pBar2⁻¹).toReal - (pBar1⁻¹).toReal) *
          (eKoranyiMixedLpNorm f p pBar1).toReal := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Measure.real, ← koranyiSphereArea_def]

theorem MemKoranyiMixedLp.mono_exponent_right {f : HeisenbergGroupN n → ε}
    {p pBar1 pBar2 : ℝ≥0∞} (hf : MemKoranyiMixedLp f p pBar1) (hpBar : pBar2 ≤ pBar1) :
    MemKoranyiMixedLp f p pBar2 := by
  rw [memKoranyiMixedLp_iff]
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hconst_ne :
      (koranyiSurfaceMeasure n Set.univ) ^ ((pBar2⁻¹).toReal - (pBar1⁻¹).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg' (koranyiSurfaceMeasure_pos n)
      (measure_ne_top (koranyiSurfaceMeasure n) Set.univ)
  exact (eKoranyiMixedLpNorm_mono_exponent_right hf.aestronglyMeasurable p hpBar).trans_lt
    (ENNReal.mul_lt_top hconst_ne.lt_top hf.eKoranyiMixedLpNorm_lt_top)

end AngularEmbedding

section SphericalMean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Korányi spherical mean** of `f : HeisenbergGroupN n → E`. -/
noncomputable def koranyiSphericalMean (f : HeisenbergGroupN n → E)
    (η : HeisenbergGroupN n) : E :=
  (koranyiSphereArea n)⁻¹ •
    ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
      f (dilation (koranyiNorm η) (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n

theorem koranyiSphericalMean_def (f : HeisenbergGroupN n → E) (η : HeisenbergGroupN n) :
    koranyiSphericalMean f η =
      (koranyiSphereArea n)⁻¹ •
        ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          f (dilation (koranyiNorm η) (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n := rfl

theorem koranyiSphericalMean_dilation (f : HeisenbergGroupN n → E)
    {r : ℝ} (hr : 0 ≤ r) (η : HeisenbergGroupN n) :
    koranyiSphericalMean (fun ζ ↦ f (dilation r ζ)) η =
      koranyiSphericalMean f (dilation r η) := by
  simp only [koranyiSphericalMean_def, koranyiNorm_dilation, abs_of_nonneg hr, dilation_dilation]

private lemma koranyiPolarPullback_koranyiSphericalMean (f : HeisenbergGroupN n → E)
    (p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ)) :
    koranyiPolarPullback (koranyiSphericalMean f) p =
      (koranyiSphereArea n)⁻¹ •
        ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          koranyiPolarPullback f (ω, p.2) ∂koranyiSurfaceMeasure n := by
  rw [koranyiPolarPullback_apply, koranyiSphericalMean_def, koranyiNorm_dilation,
    abs_of_pos p.2.property, koranyiNorm_coe_sphere, mul_one]
  rfl

theorem aestronglyMeasurable_koranyiSphericalMean {f : HeisenbergGroupN n → E}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n))) :
    AEStronglyMeasurable (koranyiSphericalMean f) (volume : Measure (HeisenbergGroupN n)) := by
  rw [← aestronglyMeasurable_koranyiPolarPullback_iff]
  have hpb := aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf
  have hrad : AEStronglyMeasurable
      (fun r : Set.Ioi (0 : ℝ) ↦ (koranyiSphereArea n)⁻¹ •
        ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          koranyiPolarPullback f (ω, r) ∂koranyiSurfaceMeasure n)
      (Measure.volumeIoiPow (2 * n + 1)) :=
    (hpb.prod_swap.integral_prod_right').const_smul _
  rw [show koranyiPolarPullback (koranyiSphericalMean f) =
      fun p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) ↦
        (koranyiSphereArea n)⁻¹ • ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          koranyiPolarPullback f (ω, p.2) ∂koranyiSurfaceMeasure n from
      funext (koranyiPolarPullback_koranyiSphericalMean f)]
  exact hrad.comp_snd

/-- Contraction bound for `koranyiSphericalMean` in `eKoranyiMixedLpNorm` for `1 ≤ pBar`. -/
theorem eKoranyiMixedLpNorm_koranyiSphericalMean_le {f : HeisenbergGroupN n → E}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)))
    (p : ℝ≥0∞) {pBar : ℝ≥0∞} (hpBar : 1 ≤ pBar) :
    eKoranyiMixedLpNorm (koranyiSphericalMean f) p pBar ≤ eKoranyiMixedLpNorm f p pBar := by
  have hpb := aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf
  have hm_pb := aestronglyMeasurable_koranyiPolarPullback_iff.mpr
    (aestronglyMeasurable_koranyiSphericalMean hf)
  have hpBar0 : pBar ≠ 0 := (zero_lt_one.trans_le hpBar).ne'
  have harea_pos : 0 < koranyiSphereArea n := koranyiSphereArea_pos n
  have hinv_area :
      ENNReal.ofReal (koranyiSphereArea n)⁻¹ = (koranyiSurfaceMeasure n Set.univ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos harea_pos, koranyiSphereArea_def, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top (koranyiSurfaceMeasure n) Set.univ)]
  have hsec : ∀ᵐ r : Set.Ioi (0 : ℝ) ∂Measure.volumeIoiPow (2 * n + 1),
      eLpNorm (fun ω ↦ koranyiPolarPullback (koranyiSphericalMean f) (ω, r))
        pBar (koranyiSurfaceMeasure n) ≤
      eLpNorm (fun ω ↦ koranyiPolarPullback f (ω, r)) pBar (koranyiSurfaceMeasure n) := by
    filter_upwards [hpb.prodMk_right] with r hr
    have hconst : (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        koranyiPolarPullback (koranyiSphericalMean f) (ω, r)) =
        fun _ ↦ (koranyiSphereArea n)⁻¹ •
          ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            koranyiPolarPullback f (ω, r) ∂koranyiSurfaceMeasure n :=
      funext fun ω ↦ koranyiPolarPullback_koranyiSphericalMean f (ω, r)
    rw [hconst, eLpNorm_const _ hpBar0 (koranyiSurfaceMeasure_ne_zero n), one_div,
      eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr harea_pos), hinv_area]
    have hL1 : ‖∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          koranyiPolarPullback f (ω, r) ∂koranyiSurfaceMeasure n‖ₑ ≤
        eLpNorm (fun ω ↦ koranyiPolarPullback f (ω, r)) 1 (koranyiSurfaceMeasure n) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hr]; exact eNorm_integral_le_lintegral_eNorm _
    have hLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := koranyiSurfaceMeasure n) hpBar hr
    rw [ENNReal.toReal_one, one_div_one, one_div] at hLp
    have hfin : (koranyiSurfaceMeasure n Set.univ)⁻¹ *
        ((koranyiSurfaceMeasure n Set.univ) ^ (1 - (pBar.toReal)⁻¹) *
          (koranyiSurfaceMeasure n Set.univ) ^ (pBar.toReal)⁻¹) = 1 := by
      rw [← ENNReal.rpow_add _ _ (koranyiSurfaceMeasure_pos n).ne'
          (measure_ne_top (koranyiSurfaceMeasure n) Set.univ),
        sub_add_cancel, ENNReal.rpow_one,
        ENNReal.inv_mul_cancel (koranyiSurfaceMeasure_pos n).ne'
          (measure_ne_top (koranyiSurfaceMeasure n) Set.univ)]
    calc (koranyiSurfaceMeasure n Set.univ)⁻¹ *
          ‖∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            koranyiPolarPullback f (ω, r) ∂koranyiSurfaceMeasure n‖ₑ *
          (koranyiSurfaceMeasure n Set.univ) ^ (pBar.toReal)⁻¹
        ≤ (koranyiSurfaceMeasure n Set.univ)⁻¹ *
            (eLpNorm (fun ω ↦ koranyiPolarPullback f (ω, r)) pBar (koranyiSurfaceMeasure n) *
              (koranyiSurfaceMeasure n Set.univ) ^ (1 - (pBar.toReal)⁻¹)) *
            (koranyiSurfaceMeasure n Set.univ) ^ (pBar.toReal)⁻¹ := by
          gcongr; exact hL1.trans hLp
      _ = ((koranyiSurfaceMeasure n Set.univ)⁻¹ *
            ((koranyiSurfaceMeasure n Set.univ) ^ (1 - (pBar.toReal)⁻¹) *
              (koranyiSurfaceMeasure n Set.univ) ^ (pBar.toReal)⁻¹)) *
            eLpNorm (fun ω ↦ koranyiPolarPullback f (ω, r)) pBar (koranyiSurfaceMeasure n) := by
          ring
      _ = eLpNorm (fun ω ↦ koranyiPolarPullback f (ω, r)) pBar (koranyiSurfaceMeasure n) := by
          rw [hfin, one_mul]
  rw [eKoranyiMixedLpNorm_def, eKoranyiMixedLpNorm_def, eMixedLpNorm_def, eMixedLpNorm_def]
  exact eLpNorm_mono_eNorm_ae (hm_pb.eLpNorm_prod_left (p := pBar)) hsec

theorem koranyiMixedLpNorm_koranyiSphericalMean_le {f : HeisenbergGroupN n → E}
    {p pBar : ℝ≥0∞} (hf : MemKoranyiMixedLp f p pBar) (hpBar : 1 ≤ pBar) :
    koranyiMixedLpNorm (koranyiSphericalMean f) p pBar ≤ koranyiMixedLpNorm f p pBar :=
  ENNReal.toReal_mono hf.eKoranyiMixedLpNorm_ne_top
    (eKoranyiMixedLpNorm_koranyiSphericalMean_le hf.aestronglyMeasurable p hpBar)

theorem MemKoranyiMixedLp.koranyiSphericalMean {f : HeisenbergGroupN n → E}
    {p pBar : ℝ≥0∞} (hf : MemKoranyiMixedLp f p pBar) (hpBar : 1 ≤ pBar) :
    MemKoranyiMixedLp (koranyiSphericalMean f) p pBar :=
  memKoranyiMixedLp_iff.mpr ⟨aestronglyMeasurable_koranyiSphericalMean hf.aestronglyMeasurable,
    (eKoranyiMixedLpNorm_koranyiSphericalMean_le hf.aestronglyMeasurable p hpBar).trans_lt
      hf.eKoranyiMixedLpNorm_lt_top⟩

end SphericalMean

section HolderPairing

theorem eKoranyiMixedLpNorm_mul_le {𝕜 : Type*} [NormedRing 𝕜]
    {p₁ p₂ p pBar₁ pBar₂ pBar : ℝ≥0∞}
    [ENNReal.HolderTriple p₁ p₂ p] [ENNReal.HolderTriple pBar₁ pBar₂ pBar]
    {f g : HeisenbergGroupN n → 𝕜}
    (hf : AEStronglyMeasurable f (volume : Measure (HeisenbergGroupN n)))
    (hg : AEStronglyMeasurable g (volume : Measure (HeisenbergGroupN n))) :
    eKoranyiMixedLpNorm (fun η ↦ f η * g η) p pBar ≤
      eKoranyiMixedLpNorm f p₁ pBar₁ * eKoranyiMixedLpNorm g p₂ pBar₂ :=
  eMixedLpNorm_mul_le (aestronglyMeasurable_koranyiPolarPullback_iff.mpr hf)
    (aestronglyMeasurable_koranyiPolarPullback_iff.mpr hg)

theorem MemKoranyiMixedLp.mul {𝕜 : Type*} [NormedRing 𝕜]
    {p₁ p₂ p pBar₁ pBar₂ pBar : ℝ≥0∞}
    [ENNReal.HolderTriple p₁ p₂ p] [ENNReal.HolderTriple pBar₁ pBar₂ pBar]
    {f g : HeisenbergGroupN n → 𝕜}
    (hf : MemKoranyiMixedLp f p₁ pBar₁) (hg : MemKoranyiMixedLp g p₂ pBar₂) :
    MemKoranyiMixedLp (fun η ↦ f η * g η) p pBar :=
  MeasureTheory.MemMixedLp.mul hf hg

theorem koranyiMixedLpNorm_mul_le {𝕜 : Type*} [NormedRing 𝕜]
    {p₁ p₂ p pBar₁ pBar₂ pBar : ℝ≥0∞}
    [ENNReal.HolderTriple p₁ p₂ p] [ENNReal.HolderTriple pBar₁ pBar₂ pBar]
    {f g : HeisenbergGroupN n → 𝕜}
    (hf : MemKoranyiMixedLp f p₁ pBar₁) (hg : MemKoranyiMixedLp g p₂ pBar₂) :
    koranyiMixedLpNorm (fun η ↦ f η * g η) p pBar ≤
      koranyiMixedLpNorm f p₁ pBar₁ * koranyiMixedLpNorm g p₂ pBar₂ :=
  mixedLpNorm_mul_le hf hg

theorem MemKoranyiMixedLp.integrable_mul {𝕜 : Type*} [NormedRing 𝕜]
    {p p' pBar pBar' : ℝ≥0∞}
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate pBar pBar']
    {f g : HeisenbergGroupN n → 𝕜}
    (hf : MemKoranyiMixedLp f p pBar) (hg : MemKoranyiMixedLp g p' pBar') :
    Integrable (fun η ↦ f η * g η) (volume : Measure (HeisenbergGroupN n)) :=
  memLp_one_iff_integrable.mp ((memKoranyiMixedLp_same_iff one_ne_zero).mp (hf.mul hg))

/-- **Anisotropic Hölder pairing inequality** on $\mathbf{H}_n$. -/
theorem abs_integral_mul_le_koranyiMixedLpNorm_mul
    {p p' pBar pBar' : ℝ≥0∞}
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate pBar pBar']
    {f g : HeisenbergGroupN n → ℝ}
    (hf : MemKoranyiMixedLp f p pBar) (hg : MemKoranyiMixedLp g p' pBar') :
    |∫ η : HeisenbergGroupN n, f η * g η| ≤
      koranyiMixedLpNorm f p pBar * koranyiMixedLpNorm g p' pBar' := by
  have hint := hf.integrable_mul hg
  rw [(integrable_and_integral_eq_integral_prod_koranyiSurface (fun η ↦ f η * g η) hint).2]
  exact abs_integral_mul_le_mixedLpNorm_mul hf hg

end HolderPairing

section LocalAndOuterIntegrability

private lemma holderConjugate_of_one_lt_ne_top {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ p' : ℝ≥0∞, p' ≠ 0 ∧ p' ≠ ∞ ∧ 1 < p'.toReal ∧ ENNReal.HolderConjugate p p' := by
  have hp_real_gt : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp hp1
  let q : ℝ := p.toReal.conjExponent
  have hconj : p.toReal.HolderConjugate q := .conjExponent hp_real_gt
  refine ⟨ENNReal.ofReal q, (ENNReal.ofReal_pos.mpr hconj.symm.pos).ne', ENNReal.ofReal_ne_top,
    ?_, ⟨?_⟩⟩
  · rw [ENNReal.toReal_ofReal hconj.symm.pos.le]; exact hconj.symm.lt
  · rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_inv_of_pos hconj.pos,
      ← ENNReal.ofReal_inv_of_pos hconj.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hconj.pos.le) (inv_nonneg.mpr hconj.symm.pos.le),
      hconj.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

/-- Helper turning a radial `MemLp` function on `(0, ∞)` into a `MemKoranyiMixedLp` function. -/
theorem memKoranyiMixedLp_radial_of_memLp {v : ℝ → ℝ} {p pBar : ℝ≥0∞}
    (hv_meas : Measurable v)
    (hv_mem : MemLp (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) p (Measure.volumeIoiPow (2 * n + 1))) :
    MemKoranyiMixedLp (fun η : HeisenbergGroupN n ↦ v (koranyiNorm η)) p pBar := by
  have hrad_meas : AEStronglyMeasurable (fun η : HeisenbergGroupN n ↦ v (koranyiNorm η))
      (volume : Measure (HeisenbergGroupN n)) :=
    (hv_meas.comp measurable_koranyiNorm).aestronglyMeasurable
  rcases eq_or_ne pBar 0 with rfl | hpBar0
  · exact (memKoranyiMixedLp_iff_aestronglyMeasurable (Or.inr rfl)).mpr hrad_meas
  rw [memKoranyiMixedLp_iff]
  refine ⟨hrad_meas, ?_⟩
  rw [eKoranyiMixedLpNorm_comp_koranyiNorm
    (hv_meas.comp measurable_subtypeVal).aestronglyMeasurable p hpBar0]
  have hconst_lt : (koranyiSurfaceMeasure n Set.univ) ^ (pBar⁻¹).toReal < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      (measure_ne_top (koranyiSurfaceMeasure n) Set.univ)
  exact ENNReal.mul_lt_top hconst_lt hv_mem.eLpNorm_lt_top

private lemma integrable_radial_mul_norm {E : Type*} [NormedAddCommGroup E]
    {f : HeisenbergGroupN n → E} {p p' pBar : ℝ≥0∞}
    (hconj : ENNReal.HolderConjugate p p') (hpBar : 1 ≤ pBar) (hf : MemKoranyiMixedLp f p pBar)
    {v : ℝ → ℝ} (hv_meas : Measurable v)
    (hv_mem : MemLp (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) p' (Measure.volumeIoiPow (2 * n + 1))) :
    Integrable (fun η : HeisenbergGroupN n ↦ v (koranyiNorm η) * ‖f η‖)
      (volume : Measure (HeisenbergGroupN n)) := by
  have : ENNReal.HolderConjugate p p' := hconj
  have : ENNReal.HolderConjugate p' p := ENNReal.HolderConjugate.symm
  have hg_mem : MemKoranyiMixedLp (fun η : HeisenbergGroupN n ↦ v (koranyiNorm η)) p' ∞ :=
    memKoranyiMixedLp_radial_of_memLp hv_meas hv_mem
  have hf_norm : MemKoranyiMixedLp (fun η ↦ ‖f η‖) p 1 :=
    (hf.of_le hf.aestronglyMeasurable.norm (ae_of_all _ fun _ ↦ by simp)).mono_exponent_right hpBar
  exact hg_mem.integrable_mul hf_norm

/-- **Local ball integrability** for `1 < p < ∞` and `1 ≤ pBar`. -/
theorem MemKoranyiMixedLp.integrableOn_ball {E : Type*} [NormedAddCommGroup E]
    {f : HeisenbergGroupN n → E} {p pBar : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hpBar : 1 ≤ pBar) (hf : MemKoranyiMixedLp f p pBar) (R : ℝ) :
    IntegrableOn f (Metric.ball (1 : HeisenbergGroupN n) R)
      (volume : Measure (HeisenbergGroupN n)) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Metric.ball_eq_empty.mpr hR]; exact integrableOn_empty
  · obtain ⟨p', hp'0, hp'top, _, hconj⟩ := holderConjugate_of_one_lt_ne_top hp1 hp
    let v : ℝ → ℝ := (Set.Iio R).indicator fun _ ↦ (1 : ℝ)
    have hv_meas : Measurable v := measurable_const.indicator measurableSet_Iio
    have hv_mem : MemLp (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) p'
        (Measure.volumeIoiPow (2 * n + 1)) := by
      rw [memLp_iff_eLpNorm_of_ne_zero hp'0]
      have hset : (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) =
          (Set.Iio ⟨R, hR⟩).indicator fun _ ↦ (1 : ℝ) := by
        ext r
        by_cases hr : (r : ℝ) < R
        · have hr' : r ∈ Set.Iio ⟨R, hR⟩ := hr; simp [v, hr, hr']
        · have hr' : r ∉ Set.Iio ⟨R, hR⟩ := hr; simp [v, hr, hr']
      rw [hset, eLpNorm_indicator_const measurableSet_Iio.nullMeasurableSet hp'0 hp'top,
        eNorm_one, one_mul, Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    have hint := integrable_radial_mul_norm hconj hpBar hf hv_meas hv_mem
    refine hint.integrableOn.mono' hf.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
    have hnorm : koranyiNorm η < R := by simpa [Metric.mem_ball] using hη
    simp [v, hnorm]

/-- **Exterior weighted integrability** for `1 < p < ∞`, `1 ≤ pBar`, and `R > 0`. -/
theorem MemKoranyiMixedLp.integrableOn_compl_ball_koranyiNorm_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HeisenbergGroupN n → E} {p pBar : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hpBar : 1 ≤ pBar) (hf : MemKoranyiMixedLp f p pBar)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun η ↦ koranyiNorm η ^ (-(2 * n + 2 : ℝ)) • f η)
      (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ
      (volume : Measure (HeisenbergGroupN n)) := by
  obtain ⟨p', hp'0, hp'top, hp'_gt, hconj⟩ := holderConjugate_of_one_lt_ne_top hp1 hp
  let v : ℝ → ℝ := (Set.Ici R).indicator fun r ↦ r ^ (-(2 * n + 2 : ℝ))
  have hv_meas : Measurable v := (measurable_id.pow_const _).indicator measurableSet_Ici
  have hv_mem : MemLp (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) p'
      (Measure.volumeIoiPow (2 * n + 1)) := by
    have hv_oi : AEStronglyMeasurable (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ))
        (Measure.volumeIoiPow (2 * n + 1)) :=
      (hv_meas.comp measurable_subtypeVal).aestronglyMeasurable
    rw [memLp_iff_eLpNorm_of_ne_zero hp'0,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'top hv_oi]
    have hp'_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp'top
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp'_pos).le ?_
    rw [TauCeti.lintegral_volumeIoiPow (2 * n + 1) fun r : ℝ ↦ ‖v r‖ₑ ^ p'.toReal]
    have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (2 * n + 1)) * ‖v r‖ₑ ^ p'.toReal =
          (Set.Ici R).indicator (fun r : ℝ ↦
            ENNReal.ofReal (r ^ ((2 * n + 1 : ℝ) - (2 * n + 2 : ℝ) * p'.toReal))) r := by
      intro r hr
      by_cases hRr : R ≤ r
      · have hRr_mem : r ∈ Set.Ici R := hRr
        have hr_pos : 0 < r := hr
        have hv_eq : v r = r ^ (-(2 * n + 2 : ℝ)) := Set.indicator_of_mem hRr_mem _
        rw [Set.indicator_of_mem hRr_mem, hv_eq, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr_pos _),
          ← Real.rpow_mul hr_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
          ← Real.rpow_natCast r (2 * n + 1), ← Real.rpow_add hr_pos]
        congr 2; push_cast; ring
      · have hRr_not : r ∉ Set.Ici R := hRr
        simp [v, hRr_not, ENNReal.zero_rpow_of_pos hp'_pos]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ici,
      Set.inter_eq_self_of_subset_left (Set.Ici_subset_Ioi.mpr hR),
      ← setLIntegral_congr Ioi_ae_eq_Ici]
    have hexp : (2 * n + 1 : ℝ) - (2 * n + 2 : ℝ) * p'.toReal < -1 := by nlinarith
    rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hexp hR]
    exact ENNReal.ofReal_ne_top
  have hint := integrable_radial_mul_norm hconj hpBar hf hv_meas hv_mem
  have hmeas : AEStronglyMeasurable (fun η ↦ koranyiNorm η ^ (-(2 * n + 2 : ℝ)) • f η)
      (volume.restrict (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ) :=
    ((measurable_koranyiNorm.pow_const _).aestronglyMeasurable.smul
      hf.aestronglyMeasurable).restrict
  refine hint.integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with η hη
  have hRle : R ≤ koranyiNorm η := by simpa [Metric.mem_ball, dist_one_right] using hη
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hR.trans_le hRle).le _)]
  simp [v, hRle]

/-- Almost every positive radius $r > 0$ has $f(\delta_r(\cdot)) \in L^1(\sigma_n)$. -/
theorem MemKoranyiMixedLp.ae_integrable_koranyiSurface {E : Type*} [NormedAddCommGroup E]
    {f : HeisenbergGroupN n → E} {p pBar : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpBar : 1 ≤ pBar) (hf : MemKoranyiMixedLp f p pBar) :
    ∀ᵐ r : ℝ, 0 < r →
      Integrable (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        f (dilation r (ω : HeisenbergGroupN n))) (koranyiSurfaceMeasure n) := by
  have hf1 : MemKoranyiMixedLp f p 1 := hf.mono_exponent_right hpBar
  have hfin : ∀ᵐ r : Set.Ioi (0 : ℝ) ∂Measure.volumeIoiPow (2 * n + 1),
      eLpNorm (fun ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ↦
        f (dilation (r : ℝ) (ω : HeisenbergGroupN n))) 1 (koranyiSurfaceMeasure n) < ∞ :=
    TauCeti.ae_lt_top_of_eLpNorm_ne_top hp0 hf1.eKoranyiMixedLpNorm_ne_top
  refine (TauCeti.ae_volumeIoiPow_iff (2 * n + 1) _).mp ?_
  filter_upwards [hfin] with r hr
  exact memLp_one_iff_integrable.mp ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr hr)

end LocalAndOuterIntegrability

end EmbeddingMeanIntegrabilityHolder

end HeisenbergGroupN
