module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Weighted Wiener Amalgam Spaces on Pseudometric Measure Spaces

This module defines the weighted local $L^p$-average profile, the extended weighted Wiener
amalgam quasi-seminorm, the membership predicate, and the real-valued weighted amalgam
quasi-seminorm on pseudometric measure spaces, and establishes their core real-variable API:
zero/degenerate-exponent behavior, almost-everywhere congruence and monotonicity, scalar
homogeneity, Minkowski and quasi-triangle inequalities, ball-indicator upper bounds, the
weighted Wiener amalgam H\"older inequality under local $A_p$-pairing bounds, and non-vacuity
witnesses on $(\mathbb{R}, dx)$.

## Main declarations

* `MeasureTheory.weightedLocalLpAvg`: local $w$-weighted $L^p$ average on open balls $B(x, t)$:
  $x \mapsto \nu_w(B(x, t))^{-1/p} \lVert f \rVert_{L^p(B(x, t), \nu_w)}$ with $\nu_w = w\,d\mu$.
* `MeasureTheory.eWeightedAmalgamNorm`: extended weighted Wiener amalgam quasi-seminorm
  $\lVert f \rVert_{W(L^p(w), L^q(v))_t} = \lVert \text{local avg} \rVert_{L^q(v\,d\mu)}$.
* `MeasureTheory.MemWeightedAmalgam`, `MeasureTheory.weightedAmalgamNorm`: membership predicate
  and finite real-valued weighted amalgam quasi-seminorm.
* `MeasureTheory.eWeightedAmalgamNorm_add_le`, `MeasureTheory.eWeightedAmalgamNorm_add_le'`:
  Minkowski triangle inequality ($1 \le p, q$) and general quasi-triangle inequality.
* `MeasureTheory.eWeightedAmalgamNorm_indicator_ball_le`,
  `MeasureTheory.eWeightedAmalgamNorm_indicator_ball_le_rpow`: upper bounds on ball indicators.
* `MeasureTheory.lintegral_mul_le_eWeightedAmalgamNorm`: weighted Wiener amalgam H\"older
  inequality on constant-ball-measure pseudometric spaces under a local $A_p$ pairing condition.
* `MeasureTheory.exists_memWeightedAmalgam_and_not_memWeightedAmalgam`: non-vacuity and
  non-triviality witness on $(\mathbb{R}, dx)$ with unit weights.

## References

* Mehvish Sultan, Amjad Hussain, Babar Sultan, Tariq Mahmood, *Atomic decomposition of
  anisotropic Herz-Amalgam spaces and boundedness of sublinear operators*, arXiv:2607.01260
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Weighted Wiener Amalgam Definitions and Evaluation API -/

section Definitions

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [TopologicalSpace F] [ENorm F]

/-- Local $w$-weighted $L^p$-average of `f : E → F` on open balls `Metric.ball x t` with respect
to the weighted measure `μ.withDensity w`:
`x ↦ (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *`
`eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t))`. -/
@[expose] noncomputable def weightedLocalLpAvg (μ : Measure E) (w : E → ℝ≥0∞) (p : ℝ≥0∞)
    (t : ℝ) (f : E → F) (x : E) : ℝ≥0∞ :=
  (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
    eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t))

/-- Extended weighted Wiener amalgam quasi-seminorm
`‖f‖_{W(L^p(w), L^q(v))_t} = ‖weightedLocalLpAvg μ w p t f‖_{L^q(μ.withDensity v)}` in
`[0, ∞]`. -/
@[expose] noncomputable def eWeightedAmalgamNorm (μ : Measure E) (w v : E → ℝ≥0∞)
    (p q : ℝ≥0∞) (t : ℝ) (f : E → F) : ℝ≥0∞ :=
  eLpNorm (weightedLocalLpAvg μ w p t f) q (μ.withDensity v)

/-- Membership predicate for the weighted Wiener amalgam space `W(L^p(w), L^q(v))_t`:
`f` is `(μ.withDensity w)`-almost everywhere strongly measurable and has finite extended
weighted amalgam quasi-seminorm. -/
@[expose] def MemWeightedAmalgam (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ)
    (f : E → F) : Prop :=
  AEStronglyMeasurable f (μ.withDensity w) ∧ eWeightedAmalgamNorm μ w v p q t f < ∞

/-- Real-valued weighted Wiener amalgam quasi-seminorm `(eWeightedAmalgamNorm μ w v p q t f).toReal`
(defaulting to `0` when the extended quasi-seminorm is `∞`). -/
@[expose] noncomputable def weightedAmalgamNorm (μ : Measure E) (w v : E → ℝ≥0∞)
    (p q : ℝ≥0∞) (t : ℝ) (f : E → F) : ℝ :=
  (eWeightedAmalgamNorm μ w v p q t f).toReal

theorem weightedLocalLpAvg_def (μ : Measure E) (w : E → ℝ≥0∞) (p : ℝ≥0∞) (t : ℝ) (f : E → F) :
    weightedLocalLpAvg μ w p t f = fun x ↦
      (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
        eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t)) :=
  rfl

@[simp, grind =]
theorem weightedLocalLpAvg_apply (μ : Measure E) (w : E → ℝ≥0∞) (p : ℝ≥0∞) (t : ℝ) (f : E → F)
    (x : E) :
    weightedLocalLpAvg μ w p t f x =
      (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
        eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t)) :=
  rfl

theorem eWeightedAmalgamNorm_def (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ)
    (f : E → F) :
    eWeightedAmalgamNorm μ w v p q t f =
      eLpNorm (weightedLocalLpAvg μ w p t f) q (μ.withDensity v) :=
  rfl

@[simp, grind =]
theorem memWeightedAmalgam_iff (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ)
    (f : E → F) :
    MemWeightedAmalgam μ w v p q t f ↔
      AEStronglyMeasurable f (μ.withDensity w) ∧ eWeightedAmalgamNorm μ w v p q t f < ∞ :=
  Iff.rfl

theorem weightedAmalgamNorm_def (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ)
    (f : E → F) :
    weightedAmalgamNorm μ w v p q t f = (eWeightedAmalgamNorm μ w v p q t f).toReal :=
  rfl

theorem MemWeightedAmalgam.aestronglyMeasurable {μ : Measure E} {w v : E → ℝ≥0∞}
    {p q : ℝ≥0∞} {t : ℝ} {f : E → F} (hf : MemWeightedAmalgam μ w v p q t f) :
    AEStronglyMeasurable f (μ.withDensity w) :=
  hf.1

theorem MemWeightedAmalgam.eWeightedAmalgamNorm_lt_top {μ : Measure E} {w v : E → ℝ≥0∞}
    {p q : ℝ≥0∞} {t : ℝ} {f : E → F} (hf : MemWeightedAmalgam μ w v p q t f) :
    eWeightedAmalgamNorm μ w v p q t f < ∞ :=
  hf.2

theorem weightedAmalgamNorm_nonneg (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ)
    (f : E → F) :
    0 ≤ weightedAmalgamNorm μ w v p q t f :=
  ENNReal.toReal_nonneg

end Definitions

/-! ### 2. Measurability of Local Ball Averages -/

section Measurability

private lemma lt_essSup_iff_pos {α : Type*} [MeasurableSpace α] (μ' : Measure α) (g : α → ℝ≥0∞)
    (c : ℝ≥0∞) :
    c < essSup g μ' ↔ 0 < μ' {y | c < g y} := by
  rw [pos_iff_ne_zero, ne_eq]
  constructor
  · intro hc h0
    rw [essSup_eq_sInf] at hc
    exact not_le_of_gt hc (sInf_le h0)
  · intro hne
    by_contra! hle
    apply hne
    exact measure_mono_null (fun y (hy : c < g y) ↦ lt_of_le_of_lt hle hy) (meas_essSup_lt (f := g))

private lemma measurable_eLpNormEssSup_restrict_ball {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [ENorm F]
    (ν : Measure E) (t : ℝ) (f : E → F) :
    Measurable (fun x : E ↦ eLpNormEssSup f (ν.restrict (Metric.ball x t))) := by
  refine LowerSemicontinuous.measurable ?_
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  simp only [Set.mem_preimage, Set.mem_Ioi, eLpNormEssSup_eq_essSup_eNorm,
    lt_essSup_iff_pos] at hx₀
  let A : Set E := {y | c < ‖f y‖ₑ}
  have hpos₀ : 0 < ν (A ∩ Metric.ball x₀ t) := by
    rwa [Measure.restrict_apply' measurableSet_ball] at hx₀
  have hunion : A ∩ Metric.ball x₀ t = ⋃ n : ℕ, (A ∩ Metric.ball x₀ (t - 1 / ((n : ℝ) + 1))) := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_iUnion]
    constructor
    · rintro ⟨hyA, hyt⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hyt)
      refine ⟨n, hyA, ?_⟩
      linarith
    · rintro ⟨n, hyA, hyn⟩
      refine ⟨hyA, ?_⟩
      have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hex : ∃ n : ℕ, 0 < ν (A ∩ Metric.ball x₀ (t - 1 / ((n : ℝ) + 1))) := by
    by_contra! hzero
    rw [hunion] at hpos₀
    have hnull : ν (⋃ n : ℕ, (A ∩ Metric.ball x₀ (t - 1 / ((n : ℝ) + 1)))) = 0 :=
      measure_iUnion_null fun n ↦ le_antisymm (hzero n) bot_le
    exact hpos₀.ne' hnull
  obtain ⟨n, hn⟩ := hex
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun x hx ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_Ioi, eLpNormEssSup_eq_essSup_eNorm,
    lt_essSup_iff_pos, Measure.restrict_apply' measurableSet_ball]
  refine hn.trans_le (measure_mono ?_)
  rintro y ⟨hyA, hyb⟩
  refine ⟨hyA, ?_⟩
  rw [Metric.mem_ball] at hx hyb ⊢
  calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
    _ < (t - 1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) :=
        add_lt_add hyb (dist_comm x x₀ ▸ hx)
    _ = t := sub_add_cancel t _

private lemma aemeasurable_weightedLocalLpAvg_finite {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞}
    (hw : Measurable w) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (t : ℝ)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (weightedLocalLpAvg μ w p t f) μ := by
  let S : Set (E × E) := {z : E × E | dist z.1 z.2 < t}
  have hS : MeasurableSet S := measurableSet_lt measurable_dist measurable_const
  have hw_meas : Measurable (fun x : E ↦ μ.withDensity w (Metric.ball x t)) := by
    have heq : (fun x : E ↦ μ.withDensity w (Metric.ball x t)) =
        fun x : E ↦ ∫⁻ y, S.indicator (fun z : E × E ↦ w z.2) (x, y) ∂μ := by
      ext x
      rw [withDensity_apply w measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      congr 1; ext y
      by_cases hy : y ∈ Metric.ball x t
      · have hxy : (x, y) ∈ S := by
          simpa [S, Metric.mem_ball, dist_comm] using hy
        simp [hy, hxy]
      · have hxy : (x, y) ∉ S := by
          simpa [S, Metric.mem_ball, dist_comm] using hy
        simp [hy, hxy]
    rw [heq]
    exact (hw.comp measurable_snd).indicator hS |>.lintegral_prod_right'
  have hnorm_aem :
      AEMeasurable (fun x : E ↦ eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t))) μ := by
    have hfn : AEMeasurable (fun y : E ↦ w y * ‖f y‖ₑ ^ p.toReal) μ :=
      hw.aemeasurable.mul (hf.eNorm.pow_const p.toReal)
    have hprod : AEMeasurable (S.indicator (fun z : E × E ↦ w z.2 * ‖f z.2‖ₑ ^ p.toReal))
        (μ.prod μ) :=
      hfn.comp_snd.indicator hS
    have hint_aem :
        AEMeasurable (fun x : E ↦
          ∫⁻ y, S.indicator (fun z : E × E ↦ w z.2 * ‖f z.2‖ₑ ^ p.toReal) (x, y) ∂μ) μ :=
      hprod.lintegral_prod_right'
    have heq :
        (fun x : E ↦ eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t))) =
          fun x : E ↦
            (∫⁻ y, S.indicator (fun z : E × E ↦ w z.2 * ‖f z.2‖ₑ ^ p.toReal) (x, y) ∂μ) ^
              (1 / p.toReal) := by
      ext x
      have hf_w : AEStronglyMeasurable f ((μ.withDensity w).restrict (Metric.ball x t)) :=
        (hf.mono_ac (withDensity_absolutelyContinuous μ w)).restrict
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_w]
      congr 1
      have hset :
          ∫⁻ y in Metric.ball x t, ‖f y‖ₑ ^ p.toReal ∂(μ.withDensity w) =
            ∫⁻ y in Metric.ball x t, w y * ‖f y‖ₑ ^ p.toReal ∂μ :=
        setLIntegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
          (hf.eNorm.pow_const p.toReal) measurableSet_ball
      rw [hset, ← lintegral_indicator measurableSet_ball]
      congr 1; ext y
      by_cases hy : y ∈ Metric.ball x t
      · have hxy : (x, y) ∈ S := by
          simpa [S, Metric.mem_ball, dist_comm] using hy
        simp [hy, hxy]
      · have hxy : (x, y) ∉ S := by
          simpa [S, Metric.mem_ball, dist_comm] using hy
        simp [hy, hxy]
    rw [heq]
    exact hint_aem.pow_const (1 / p.toReal)
  exact (hw_meas.pow_const (-1 / p.toReal)).aemeasurable.mul hnorm_aem

private lemma aemeasurable_weightedLocalLpAvg {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞}
    (hw : Measurable w) (p : ℝ≥0∞) (t : ℝ) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (weightedLocalLpAvg μ w p t f) μ := by
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : weightedLocalLpAvg μ w 0 t f = 0 := by
      ext x
      have hf_w : AEStronglyMeasurable f ((μ.withDensity w).restrict (Metric.ball x t)) :=
        (hf.mono_ac (withDensity_absolutelyContinuous μ w)).restrict
      simp [weightedLocalLpAvg_apply, eLpNorm_exponent_zero hf_w]
    rw [h0]
    exact aemeasurable_const
  by_cases hp_top : p = ∞
  · subst hp_top
    have heq :
        weightedLocalLpAvg μ w ∞ t f =
          fun x : E ↦ eLpNormEssSup f ((μ.withDensity w).restrict (Metric.ball x t)) := by
      ext x
      have hf_w : AEStronglyMeasurable f ((μ.withDensity w).restrict (Metric.ball x t)) :=
        (hf.mono_ac (withDensity_absolutelyContinuous μ w)).restrict
      simp [weightedLocalLpAvg_apply, eLpNorm_exponent_top hf_w]
    rw [heq]
    exact (measurable_eLpNormEssSup_restrict_ball (μ.withDensity w) t f).aemeasurable
  exact aemeasurable_weightedLocalLpAvg_finite hw hp0 hp_top t hf

private lemma aestronglyMeasurable_weightedLocalLpAvg {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞}
    (hw : Measurable w) (v : E → ℝ≥0∞) (p : ℝ≥0∞) (t : ℝ) {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (weightedLocalLpAvg μ w p t f) (μ.withDensity v) :=
  ((aemeasurable_weightedLocalLpAvg hw p t hf).mono_ac
    (withDensity_absolutelyContinuous μ v)).aestronglyMeasurable

end Measurability

/-! ### 3. Zero, Degenerate Exponents, Congruence, Monotonicity, Homogeneity & Triangle Bounds -/

section BasicProperties

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

@[grind =]
theorem weightedLocalLpAvg_zero {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
    (μ : Measure E) (w : E → ℝ≥0∞) (p : ℝ≥0∞) (t : ℝ) (x : E) :
    weightedLocalLpAvg μ w p t (0 : E → F) x = 0 := by
  simp [weightedLocalLpAvg_apply]

@[simp, grind =]
theorem eWeightedAmalgamNorm_zero {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
    (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ) :
    eWeightedAmalgamNorm μ w v p q t (0 : E → F) = 0 := by
  have h0 : weightedLocalLpAvg μ w p t (0 : E → F) = 0 := by
    ext x; exact weightedLocalLpAvg_zero μ w p t x
  rw [eWeightedAmalgamNorm_def, h0, eLpNorm_zero]

@[simp, grind =]
theorem weightedAmalgamNorm_zero {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
    (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ) :
    weightedAmalgamNorm μ w v p q t (0 : E → F) = 0 := by
  simp [weightedAmalgamNorm_def]

theorem memWeightedAmalgam_zero {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
    (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ) :
    MemWeightedAmalgam μ w v p q t (0 : E → F) :=
  ⟨aestronglyMeasurable_zero, by simp⟩

@[grind =]
theorem weightedLocalLpAvg_exponent_zero {F : Type*} [TopologicalSpace F] [ENorm F]
    (μ : Measure E) (w : E → ℝ≥0∞) (t : ℝ) {f : E → F} {x : E}
    (hf : AEStronglyMeasurable f ((μ.withDensity w).restrict (Metric.ball x t))) :
    weightedLocalLpAvg μ w 0 t f x = 0 := by
  simp [weightedLocalLpAvg_apply, eLpNorm_exponent_zero hf]

@[simp, grind =]
theorem eWeightedAmalgamNorm_exponent_zero {F : Type*} [TopologicalSpace F] [ENorm F]
    (μ : Measure E) (w v : E → ℝ≥0∞) (q : ℝ≥0∞) (t : ℝ) {f : E → F}
    (hf : AEStronglyMeasurable f (μ.withDensity w)) :
    eWeightedAmalgamNorm μ w v 0 q t f = 0 := by
  have h0 : weightedLocalLpAvg μ w 0 t f = 0 := by
    ext x; exact weightedLocalLpAvg_exponent_zero μ w t hf.restrict
  rw [eWeightedAmalgamNorm_def, h0, eLpNorm_zero]

theorem weightedLocalLpAvg_congr_ae {F : Type*} [TopologicalSpace F] [ENorm F]
    {μ : Measure E} {w : E → ℝ≥0∞} {p : ℝ≥0∞} {t : ℝ} {f g : E → F}
    (hfg : f =ᵐ[μ.withDensity w] g) (x : E) :
    weightedLocalLpAvg μ w p t f x = weightedLocalLpAvg μ w p t g x := by
  simp only [weightedLocalLpAvg_apply]
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hfg)]

theorem eWeightedAmalgamNorm_congr_ae {F : Type*} [TopologicalSpace F] [ENorm F]
    {μ : Measure E} {w : E → ℝ≥0∞} (v : E → ℝ≥0∞) {p q : ℝ≥0∞} {t : ℝ} {f g : E → F}
    (hfg : f =ᵐ[μ.withDensity w] g) :
    eWeightedAmalgamNorm μ w v p q t f = eWeightedAmalgamNorm μ w v p q t g := by
  simp only [eWeightedAmalgamNorm_def]
  congr 1; ext x; exact weightedLocalLpAvg_congr_ae hfg x

theorem weightedLocalLpAvg_mono_ae {F G : Type*} [TopologicalSpace F] [ENorm F]
    [TopologicalSpace G] [ENorm G] {μ : Measure E} {w : E → ℝ≥0∞} {p : ℝ≥0∞} {t : ℝ}
    {f : E → F} {g : E → G} (hf : AEStronglyMeasurable f (μ.withDensity w))
    (h : ∀ᵐ y ∂μ.withDensity w, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : E) :
    weightedLocalLpAvg μ w p t f x ≤ weightedLocalLpAvg μ w p t g x := by
  simp only [weightedLocalLpAvg_apply]
  exact mul_le_mul_right (eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)) _

theorem eWeightedAmalgamNorm_mono_ae [OpensMeasurableSpace E] [SecondCountableTopology E]
    {F G : Type*} [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace G] [ENorm G]
    {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {p q : ℝ≥0∞} {t : ℝ} {f : E → F} {g : E → G}
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ y ∂μ.withDensity w, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eWeightedAmalgamNorm μ w v p q t f ≤ eWeightedAmalgamNorm μ w v p q t g := by
  have hf_w : AEStronglyMeasurable f (μ.withDensity w) :=
    hf.mono_ac (withDensity_absolutelyContinuous μ w)
  simp only [eWeightedAmalgamNorm_def]
  exact eLpNorm_mono_eNorm (aestronglyMeasurable_weightedLocalLpAvg hw v p t hf)
    (fun x ↦ weightedLocalLpAvg_mono_ae hf_w h x)

theorem weightedLocalLpAvg_const_smul_nnreal {F : Type*} [TopologicalSpace F]
    [ENormedAddMonoid F] [MulActionWithZero ℝ≥0 F] [ContinuousConstSMul ℝ≥0 F]
    [ENormSMulClass ℝ≥0 F] (μ : Measure E) (w : E → ℝ≥0∞) (p : ℝ≥0∞) (t : ℝ)
    (c : ℝ≥0) (f : E → F) (x : E) :
    weightedLocalLpAvg μ w p t (c • f) x = ‖c‖ₑ * weightedLocalLpAvg μ w p t f x := by
  simp only [weightedLocalLpAvg_apply, eLpNorm_const_smul_nnreal]
  ring

theorem eWeightedAmalgamNorm_const_smul_nnreal {F : Type*} [TopologicalSpace F]
    [ENormedAddMonoid F] [MulActionWithZero ℝ≥0 F] [ContinuousConstSMul ℝ≥0 F]
    [ENormSMulClass ℝ≥0 F] (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ)
    (c : ℝ≥0) (f : E → F) :
    eWeightedAmalgamNorm μ w v p q t (c • f) = ‖c‖ₑ * eWeightedAmalgamNorm μ w v p q t f := by
  have hsmul : weightedLocalLpAvg μ w p t (c • f) = c • weightedLocalLpAvg μ w p t f := by
    ext x
    rw [weightedLocalLpAvg_const_smul_nnreal]
    rfl
  rw [eWeightedAmalgamNorm_def, hsmul, eLpNorm_const_smul_nnreal, eWeightedAmalgamNorm_def]

theorem weightedLocalLpAvg_const_smul {𝕜 F : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (μ : Measure E) (w : E → ℝ≥0∞) (p : ℝ≥0∞) (t : ℝ) (c : 𝕜) (f : E → F) (x : E) :
    weightedLocalLpAvg μ w p t (c • f) x = ‖c‖ₑ * weightedLocalLpAvg μ w p t f x := by
  simp only [weightedLocalLpAvg_apply, eLpNorm_const_smul]
  ring

theorem eWeightedAmalgamNorm_const_smul {𝕜 F : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ) (c : 𝕜) (f : E → F) :
    eWeightedAmalgamNorm μ w v p q t (c • f) = ‖c‖ₑ * eWeightedAmalgamNorm μ w v p q t f := by
  have hsmul : weightedLocalLpAvg μ w p t (c • f) = ‖c‖₊ • weightedLocalLpAvg μ w p t f := by
    ext x
    rw [weightedLocalLpAvg_const_smul]
    rfl
  rw [eWeightedAmalgamNorm_def, hsmul, eLpNorm_const_smul_nnreal, NNReal.eNorm_eq_coe,
    eNorm_eq_nnNorm, eWeightedAmalgamNorm_def]

theorem weightedLocalLpAvg_add_le {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
    [ContinuousAdd F] (μ : Measure E) (w : E → ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (t : ℝ)
    (f g : E → F) (x : E) :
    weightedLocalLpAvg μ w p t (f + g) x ≤
      weightedLocalLpAvg μ w p t f x + weightedLocalLpAvg μ w p t g x := by
  simp only [weightedLocalLpAvg_apply, ← mul_add]
  exact mul_le_mul_right (eLpNorm_add_le hp) _

theorem eWeightedAmalgamNorm_add_le [OpensMeasurableSpace E] [SecondCountableTopology E]
    {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] [ContinuousAdd F]
    (μ : Measure E) [SigmaFinite μ] {w : E → ℝ≥0∞} (hw : Measurable w)
    (v : E → ℝ≥0∞) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : ℝ) {f g : E → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eWeightedAmalgamNorm μ w v p q t (f + g) ≤
      eWeightedAmalgamNorm μ w v p q t f + eWeightedAmalgamNorm μ w v p q t g := by
  simp only [eWeightedAmalgamNorm_def]
  calc eLpNorm (weightedLocalLpAvg μ w p t (f + g)) q (μ.withDensity v)
    _ ≤ eLpNorm (weightedLocalLpAvg μ w p t f + weightedLocalLpAvg μ w p t g) q
          (μ.withDensity v) := by
        refine eLpNorm_mono_eNorm
          (aestronglyMeasurable_weightedLocalLpAvg hw v p t (hf.add hg)) fun x ↦ ?_
        simp only [eNorm_eq_self, Pi.add_apply]
        exact weightedLocalLpAvg_add_le μ w hp t f g x
    _ ≤ eLpNorm (weightedLocalLpAvg μ w p t f) q (μ.withDensity v) +
          eLpNorm (weightedLocalLpAvg μ w p t g) q (μ.withDensity v) :=
        eLpNorm_add_le hq

theorem eWeightedAmalgamNorm_add_le' [OpensMeasurableSpace E] [SecondCountableTopology E]
    {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] [ContinuousAdd F]
    (μ : Measure E) [SigmaFinite μ] {w : E → ℝ≥0∞} (hw : Measurable w)
    (v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ) {f g : E → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eWeightedAmalgamNorm μ w v p q t (f + g) ≤
      ENNReal.LpAddConst q * ENNReal.LpAddConst p *
        (eWeightedAmalgamNorm μ w v p q t f + eWeightedAmalgamNorm μ w v p q t g) := by
  set Cp : ℝ≥0 := (ENNReal.LpAddConst p).toNNReal
  have hCp : (Cp : ℝ≥0∞) = ENNReal.LpAddConst p :=
    ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top p).ne
  simp only [eWeightedAmalgamNorm_def]
  calc eLpNorm (weightedLocalLpAvg μ w p t (f + g)) q (μ.withDensity v)
    _ ≤ eLpNorm (Cp • (weightedLocalLpAvg μ w p t f + weightedLocalLpAvg μ w p t g)) q
          (μ.withDensity v) := by
        refine eLpNorm_mono_eNorm
          (aestronglyMeasurable_weightedLocalLpAvg hw v p t (hf.add hg)) fun x ↦ ?_
        change weightedLocalLpAvg μ w p t (f + g) x ≤
          (Cp : ℝ≥0∞) * (weightedLocalLpAvg μ w p t f x + weightedLocalLpAvg μ w p t g x)
        rw [hCp]
        simp only [weightedLocalLpAvg_apply]
        calc (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
              eLpNorm (f + g) p ((μ.withDensity w).restrict (Metric.ball x t))
          _ ≤ (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
                (ENNReal.LpAddConst p *
                  (eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t)) +
                    eLpNorm g p ((μ.withDensity w).restrict (Metric.ball x t)))) :=
              mul_le_mul_right (eLpNorm_add_le' p) _
          _ = ENNReal.LpAddConst p *
                ((μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
                    eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t)) +
                  (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
                    eLpNorm g p ((μ.withDensity w).restrict (Metric.ball x t))) := by ring
    _ = ENNReal.LpAddConst p *
          eLpNorm (weightedLocalLpAvg μ w p t f + weightedLocalLpAvg μ w p t g) q
            (μ.withDensity v) := by
        rw [eLpNorm_const_smul_nnreal, NNReal.eNorm_eq_coe, hCp]
    _ ≤ ENNReal.LpAddConst p *
          (ENNReal.LpAddConst q *
            (eLpNorm (weightedLocalLpAvg μ w p t f) q (μ.withDensity v) +
              eLpNorm (weightedLocalLpAvg μ w p t g) q (μ.withDensity v))) :=
        mul_le_mul_right (eLpNorm_add_le' q) _
    _ = _ := by ring

end BasicProperties

/-! ### 4. Ball-Indicator Upper Bounds -/

section IndicatorBounds

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma weightedLocalLpAvg_indicator_ball_le (μ : Measure E) (w : E → ℝ≥0∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {y₀ : E} {s₀ t : ℝ}
    (hw_pos : ∀ x ∈ Metric.ball y₀ (s₀ + t), 0 < μ.withDensity w (Metric.ball x t))
    (hw_top : ∀ x ∈ Metric.ball y₀ (s₀ + t), μ.withDensity w (Metric.ball x t) ≠ ∞)
    (x : E) :
    weightedLocalLpAvg μ w p t ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) x ≤
      (Metric.ball y₀ (s₀ + t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
  by_cases hx : x ∈ Metric.ball y₀ (s₀ + t)
  · rw [Set.indicator_of_mem hx, weightedLocalLpAvg_apply]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hle1 :
        eLpNorm ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) p
          ((μ.withDensity w).restrict (Metric.ball x t)) ≤
          (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) := by
      have hconst :
          eLpNorm (fun _ : E ↦ (1 : ℝ≥0∞)) p
            ((μ.withDensity w).restrict (Metric.ball x t)) =
            (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) := by
        have h1 : (fun _ : E ↦ (1 : ℝ≥0∞)) = Set.univ.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext _; simp
        rw [h1, eLpNorm_indicator_const MeasurableSet.univ.nullMeasurableSet hp0 hp_top]
        simp
      calc eLpNorm ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) p
              ((μ.withDensity w).restrict (Metric.ball x t))
        _ ≤ eLpNorm (fun _ : E ↦ (1 : ℝ≥0∞)) p
              ((μ.withDensity w).restrict (Metric.ball x t)) := by
            refine eLpNorm_mono_eNorm
              (aestronglyMeasurable_const.indicator measurableSet_ball) fun y ↦ ?_
            simp only [eNorm_eq_self]
            exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) y
        _ = (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) := hconst
    calc (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
          eLpNorm ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) p
            ((μ.withDensity w).restrict (Metric.ball x t))
      _ ≤ (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) *
            (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) :=
          mul_le_mul_right hle1 _
      _ = (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal + 1 / p.toReal) := by
          rw [← ENNReal.rpow_add _ _ (hw_pos x hx).ne' (hw_top x hx)]
      _ = 1 := by
          rw [show (-1 : ℝ) / p.toReal + 1 / p.toReal = 0 by ring, ENNReal.rpow_zero]
  · rw [Set.indicator_of_notMem hx, weightedLocalLpAvg_apply]
    have hdisj : Disjoint (Metric.ball x t) (Metric.ball y₀ s₀) := by
      rw [Set.disjoint_left]
      intro y hyx hy0
      apply hx
      rw [Metric.mem_ball] at hyx hy0 ⊢
      calc dist x y₀ ≤ dist x y + dist y y₀ := dist_triangle x y y₀
        _ < t + s₀ := add_lt_add (dist_comm y x ▸ hyx) hy0
        _ = s₀ + t := add_comm t s₀
    have hae :
        (Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[(μ.withDensity w).restrict
          (Metric.ball x t)] (0 : E → ℝ≥0∞) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [Pi.zero_apply, Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hy)]
    rw [eLpNorm_congr_ae hae, eLpNorm_zero, mul_zero]

/-- Upper bound for the extended weighted amalgam quasi-seminorm of a ball indicator
`1_{B(y₀, s₀)}` in terms of the outer `L^q(v dμ)` norm of `1_{B(y₀, s₀ + t)}`. -/
theorem eWeightedAmalgamNorm_indicator_ball_le [SecondCountableTopology E] (μ : Measure E)
    [SigmaFinite μ] {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (q : ℝ≥0∞) {y₀ : E} {s₀ t : ℝ}
    (hw_pos : ∀ x ∈ Metric.ball y₀ (s₀ + t), 0 < μ.withDensity w (Metric.ball x t))
    (hw_top : ∀ x ∈ Metric.ball y₀ (s₀ + t), μ.withDensity w (Metric.ball x t) ≠ ∞) :
    eWeightedAmalgamNorm μ w v p q t ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      eLpNorm ((Metric.ball y₀ (s₀ + t)).indicator (fun _ ↦ (1 : ℝ≥0∞))) q (μ.withDensity v) := by
  have hf : AEStronglyMeasurable
      ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) μ :=
    (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
  simp only [eWeightedAmalgamNorm_def]
  exact eLpNorm_mono_eNorm (aestronglyMeasurable_weightedLocalLpAvg hw v p t hf)
    (weightedLocalLpAvg_indicator_ball_le μ w hp hp_top hw_pos hw_top)

/-- Explicit `v`-measure power bound for `eWeightedAmalgamNorm` of a ball indicator when
`0 < q < ∞`. -/
theorem eWeightedAmalgamNorm_indicator_ball_le_rpow [SecondCountableTopology E] (μ : Measure E)
    [SigmaFinite μ] {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    {y₀ : E} {s₀ t : ℝ}
    (hw_pos : ∀ x ∈ Metric.ball y₀ (s₀ + t), 0 < μ.withDensity w (Metric.ball x t))
    (hw_top : ∀ x ∈ Metric.ball y₀ (s₀ + t), μ.withDensity w (Metric.ball x t) ≠ ∞) :
    eWeightedAmalgamNorm μ w v p q t ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      (μ.withDensity v (Metric.ball y₀ (s₀ + t))) ^ (1 / q.toReal) := by
  calc eWeightedAmalgamNorm μ w v p q t ((Metric.ball y₀ s₀).indicator (fun _ ↦ (1 : ℝ≥0∞)))
    _ ≤ eLpNorm ((Metric.ball y₀ (s₀ + t)).indicator (fun _ ↦ (1 : ℝ≥0∞))) q
          (μ.withDensity v) :=
        eWeightedAmalgamNorm_indicator_ball_le μ hw v hp hp_top q hw_pos hw_top
    _ = (μ.withDensity v (Metric.ball y₀ (s₀ + t))) ^ (1 / q.toReal) := by
        rw [eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet hq0 hq_top]
        simp

end IndicatorBounds

/-! ### 5. Weighted Wiener Amalgam Hölder Inequality -/

section HolderInequality

private lemma real_holderConjugate_of_ennreal {p p' : ℝ≥0∞} [hpq : p.HolderConjugate p']
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    p.toReal.HolderConjugate p'.toReal := by
  have hp_gt : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hinv : p⁻¹ + p'⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hinv_real : (p⁻¹ + p'⁻¹).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal hinv
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp).ne')
      (ENNReal.inv_ne_top.mpr hpq.symm.pos.ne'), ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_one] at hinv_real
  exact Real.holderConjugate_iff.mpr ⟨hp_gt, hinv_real⟩

private lemma ennreal_rpow_inv_mul_dual_eq_one {z : ℝ≥0∞} (hz0 : 0 < z) (hz_top : z ≠ ∞)
    {p p' : ℝ} (hpq : p.HolderConjugate p') :
    z ^ (1 / p) * (z ^ (1 - p')) ^ (1 / p') = 1 := by
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hz0.ne' hz_top]
  have hexp : 1 / p + (1 - p') * (1 / p') = 0 := by
    have hinv : 1 / p + 1 / p' = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
    have hp'_ne : p' ≠ 0 := hpq.symm.pos.ne'
    calc 1 / p + (1 - p') * (1 / p')
      _ = (1 / p + 1 / p') - p' * (1 / p') := by ring
      _ = 1 - 1 := by rw [hinv, mul_one_div_cancel hp'_ne]
      _ = 0 := sub_self 1
  rw [hexp, ENNReal.rpow_zero]

/-- Weighted Wiener amalgam H\"older inequality on a pseudometric measure space with constant
ball measure `μ(B(x, t)) = μ(B(x₀, t))`: for conjugate exponents `1 < p, q < ∞` and measurable
weights `w, v` positive and finite `μ`-a.e. satisfying the local `A_p`-pairing bound
`ν_w(B(x, t))^{1/p} ν_{w'}(B(x, t))^{1/p'} ≤ C_w μ(B(x₀, t))` with `C_w < ∞`, one has
`∫⁻ y, ‖f y‖ₑ * ‖g y‖ₑ ∂μ ≤ C_w * eWeightedAmalgamNorm μ w v p q t f *`
`eWeightedAmalgamNorm μ w' v' p' q' t g`. -/
theorem lintegral_mul_le_eWeightedAmalgamNorm {E F G : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace G] [ContinuousENorm G]
    {μ : Measure E} [SigmaFinite μ] {w v : E → ℝ≥0∞} (hw : Measurable w) (hv : Measurable v)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_top : ∀ᵐ x ∂μ, v x ≠ ∞)
    {p p' q q' : ℝ≥0∞} [hpq : p.HolderConjugate p'] [hqq : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {t : ℝ} {x₀ : E} (hball : ∀ x : E, μ (Metric.ball x t) = μ (Metric.ball x₀ t))
    (hball_pos : 0 < μ (Metric.ball x₀ t)) (hball_top : μ (Metric.ball x₀ t) ≠ ∞)
    {C_w : ℝ≥0∞} (hCw : C_w ≠ ∞)
    (hAp : ∀ x : E,
      (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) *
        (μ.withDensity (fun y ↦ w y ^ (1 - p'.toReal)) (Metric.ball x t)) ^ (1 / p'.toReal) ≤
          C_w * μ (Metric.ball x₀ t))
    {f : E → F} {g : E → G} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ y, ‖f y‖ₑ * ‖g y‖ₑ ∂μ ≤
      C_w * eWeightedAmalgamNorm μ w v p q t f *
        eWeightedAmalgamNorm μ (fun y ↦ w y ^ (1 - p'.toReal))
          (fun y ↦ v y ^ (1 - q'.toReal)) p' q' t g := by
  set w' : E → ℝ≥0∞ := fun y ↦ w y ^ (1 - p'.toReal)
  set v' : E → ℝ≥0∞ := fun y ↦ v y ^ (1 - q'.toReal)
  set V₀ : ℝ≥0∞ := μ (Metric.ball x₀ t)
  have hw' : Measurable w' := hw.pow_const (1 - p'.toReal)
  have hv' : Measurable v' := hv.pow_const (1 - q'.toReal)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp'0 : p' ≠ 0 := hpq.symm.pos.ne'
  have hp'_top : p' ≠ ∞ := (hpq.symm.lt_top_iff_one_lt.mpr hp).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hq'0 : q' ≠ 0 := hqq.symm.pos.ne'
  have hq'_top : q' ≠ ∞ := (hqq.symm.lt_top_iff_one_lt.mpr hq).ne
  have hp_real : p.toReal.HolderConjugate p'.toReal := real_holderConjugate_of_ennreal hp hp_top
  have hq_real : q.toReal.HolderConjugate q'.toReal := real_holderConjugate_of_ennreal hq hq_top
  have hp_rpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp'_rpos : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp'_top
  have hq_rpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hq'_rpos : 0 < q'.toReal := ENNReal.toReal_pos hq'0 hq'_top
  -- Step 1: Averaging identity via Tonelli's theorem on `{(x, y) | dist x y < t}`
  let S : Set (E × E) := {z : E × E | dist z.1 z.2 < t}
  let K : E → E → ℝ≥0∞ := fun x y ↦ S.indicator (fun z : E × E ↦ ‖f z.2‖ₑ * ‖g z.2‖ₑ) (x, y)
  have hS : MeasurableSet S := measurableSet_lt measurable_dist measurable_const
  have hfg_aem : AEMeasurable (fun y : E ↦ ‖f y‖ₑ * ‖g y‖ₑ) μ := hf.eNorm.mul hg.eNorm
  have hK_prod : AEMeasurable (Function.uncurry K) (μ.prod μ) :=
    hfg_aem.comp_snd.indicator hS
  have htonelli :
      V₀ * ∫⁻ y, ‖f y‖ₑ * ‖g y‖ₑ ∂μ =
        ∫⁻ x, ∫⁻ y in Metric.ball x t, ‖f y‖ₑ * ‖g y‖ₑ ∂μ ∂μ := by
    rw [← lintegral_const_mul'' V₀ hfg_aem]
    have hinner_y :
        (fun y : E ↦ V₀ * (‖f y‖ₑ * ‖g y‖ₑ)) = fun y : E ↦ ∫⁻ x, K x y ∂μ := by
      ext y
      have hsec :
          (fun x : E ↦ K x y) =
            (Metric.ball y t).indicator (fun _ : E ↦ ‖f y‖ₑ * ‖g y‖ₑ) := by
        ext x
        by_cases hx : x ∈ Metric.ball y t
        · have hxy : (x, y) ∈ S := by
            simpa [S, Metric.mem_ball] using hx
          simp [K, hx, hxy]
        · have hxy : (x, y) ∉ S := by
            simpa [S, Metric.mem_ball] using hx
          simp [K, hx, hxy]
      rw [hsec, lintegral_indicator measurableSet_ball, setLIntegral_const, hball y, mul_comm]
    rw [hinner_y, ← lintegral_lintegral_swap hK_prod]
    congr 1; ext x
    rw [← lintegral_indicator measurableSet_ball]
    congr 1; ext y
    by_cases hy : y ∈ Metric.ball x t
    · have hxy : (x, y) ∈ S := by
        simpa [S, Metric.mem_ball, dist_comm] using hy
      simp [K, hy, hxy]
    · have hxy : (x, y) ∉ S := by
        simpa [S, Metric.mem_ball, dist_comm] using hy
      simp [K, hy, hxy]
  -- Step 2: Pointwise inner Hölder bound on each ball `Metric.ball x t`
  have hw'_pos : ∀ᵐ y ∂μ, 0 < w' y := by
    filter_upwards [hw_pos, hw_top] with y hy0 hy_top
    exact ENNReal.rpow_pos hy0 hy_top
  have hball_inner : ∀ x : E,
      ∫⁻ y in Metric.ball x t, ‖f y‖ₑ * ‖g y‖ₑ ∂μ ≤
        (C_w * V₀) * (weightedLocalLpAvg μ w p t f x * weightedLocalLpAvg μ w' p' t g x) := by
    intro x
    let νx : Measure E := μ.restrict (Metric.ball x t)
    have hae_split :
        (fun y : E ↦ ‖f y‖ₑ * ‖g y‖ₑ) =ᵐ[νx]
          fun y : E ↦ (w y ^ (1 / p.toReal) * ‖f y‖ₑ) * (w' y ^ (1 / p'.toReal) * ‖g y‖ₑ) := by
      have hw_r : ∀ᵐ y ∂νx, 0 < w y ∧ w y ≠ ∞ :=
        ae_restrict_of_ae (hw_pos.and hw_top)
      filter_upwards [hw_r] with y ⟨hy0, hy_top⟩
      have h1 : w y ^ (1 / p.toReal) * w' y ^ (1 / p'.toReal) = 1 :=
        ennreal_rpow_inv_mul_dual_eq_one hy0 hy_top hp_real
      calc ‖f y‖ₑ * ‖g y‖ₑ
        _ = (w y ^ (1 / p.toReal) * w' y ^ (1 / p'.toReal)) * (‖f y‖ₑ * ‖g y‖ₑ) := by
            rw [h1, one_mul]
        _ = (w y ^ (1 / p.toReal) * ‖f y‖ₑ) * (w' y ^ (1 / p'.toReal) * ‖g y‖ₑ) := by ring
    have hF_aem : AEMeasurable (fun y : E ↦ w y ^ (1 / p.toReal) * ‖f y‖ₑ) νx :=
      ((hw.pow_const (1 / p.toReal)).aemeasurable.mul hf.eNorm).restrict
    have hG_aem : AEMeasurable (fun y : E ↦ w' y ^ (1 / p'.toReal) * ‖g y‖ₑ) νx :=
      ((hw'.pow_const (1 / p'.toReal)).aemeasurable.mul hg.eNorm).restrict
    have hholder_x :
        ∫⁻ y in Metric.ball x t, ‖f y‖ₑ * ‖g y‖ₑ ∂μ ≤
          eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t)) *
            eLpNorm g p' ((μ.withDensity w').restrict (Metric.ball x t)) := by
      rw [lintegral_congr_ae hae_split]
      calc ∫⁻ y, (w y ^ (1 / p.toReal) * ‖f y‖ₑ) * (w' y ^ (1 / p'.toReal) * ‖g y‖ₑ) ∂νx
        _ ≤ (∫⁻ y, (w y ^ (1 / p.toReal) * ‖f y‖ₑ) ^ p.toReal ∂νx) ^ (1 / p.toReal) *
              (∫⁻ y, (w' y ^ (1 / p'.toReal) * ‖g y‖ₑ) ^ p'.toReal ∂νx) ^ (1 / p'.toReal) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq νx hp_real hF_aem hG_aem
        _ = eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t)) *
              eLpNorm g p' ((μ.withDensity w').restrict (Metric.ball x t)) := by
            congr 1
            · have hf_w : AEStronglyMeasurable f ((μ.withDensity w).restrict (Metric.ball x t)) :=
                (hf.mono_ac (withDensity_absolutelyContinuous μ w)).restrict
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_w]
              congr 1
              rw [setLIntegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
                (hf.eNorm.pow_const p.toReal) measurableSet_ball]
              refine lintegral_congr fun y ↦ ?_
              change (w y ^ (1 / p.toReal) * ‖f y‖ₑ) ^ p.toReal = w y * ‖f y‖ₑ ^ p.toReal
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp_rpos.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hp_rpos.ne', ENNReal.rpow_one]
            · have hg_w : AEStronglyMeasurable g ((μ.withDensity w').restrict (Metric.ball x t)) :=
                (hg.mono_ac (withDensity_absolutelyContinuous μ w')).restrict
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top hg_w]
              congr 1
              rw [setLIntegral_withDensity_eq_lintegral_mul₀ hw'.aemeasurable
                (hg.eNorm.pow_const p'.toReal) measurableSet_ball]
              refine lintegral_congr fun y ↦ ?_
              change (w' y ^ (1 / p'.toReal) * ‖g y‖ₑ) ^ p'.toReal = w' y * ‖g y‖ₑ ^ p'.toReal
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp'_rpos.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hp'_rpos.ne', ENNReal.rpow_one]
    -- Positivity and finiteness of `μ.withDensity w (Metric.ball x t)` and `μ.withDensity w' ...`
    set Wx : ℝ≥0∞ := μ.withDensity w (Metric.ball x t)
    set W'x : ℝ≥0∞ := μ.withDensity w' (Metric.ball x t)
    have hWx_pos : 0 < Wx := by
      rw [pos_iff_ne_zero]
      intro hzero
      dsimp only [Wx] at hzero
      rw [withDensity_apply w measurableSet_ball,
        setLIntegral_eq_zero_iff' measurableSet_ball hw.aemeasurable] at hzero
      have hnull : μ {y | ¬(y ∈ Metric.ball x t → False)} = 0 := by
        rw [← ae_iff]
        filter_upwards [hzero, hw_pos] with y hy0 hypos hmem
        exact (ne_of_gt hypos) (hy0 hmem)
      have hμ0 : μ (Metric.ball x t) = 0 := by
        convert hnull using 2; ext y; simp
      rw [hball x] at hμ0
      exact hball_pos.ne' hμ0
    have hW'x_pos : 0 < W'x := by
      rw [pos_iff_ne_zero]
      intro hzero
      dsimp only [W'x] at hzero
      rw [withDensity_apply w' measurableSet_ball,
        setLIntegral_eq_zero_iff' measurableSet_ball hw'.aemeasurable] at hzero
      have hnull : μ {y | ¬(y ∈ Metric.ball x t → False)} = 0 := by
        rw [← ae_iff]
        filter_upwards [hzero, hw'_pos] with y hy0 hypos hmem
        exact (ne_of_gt hypos) (hy0 hmem)
      have hμ0 : μ (Metric.ball x t) = 0 := by
        convert hnull using 2; ext y; simp
      rw [hball x] at hμ0
      exact hball_pos.ne' hμ0
    have hAp_x : Wx ^ (1 / p.toReal) * W'x ^ (1 / p'.toReal) ≤ C_w * V₀ := hAp x
    have hprod_lt_top : Wx ^ (1 / p.toReal) * W'x ^ (1 / p'.toReal) < ∞ :=
      hAp_x.trans_lt (ENNReal.mul_lt_top hCw.lt_top hball_top.lt_top)
    have hWx_top : Wx ≠ ∞ := by
      intro htop
      have h1 : Wx ^ (1 / p.toReal) = ∞ := by
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_rpos)]
      have h2 : W'x ^ (1 / p'.toReal) ≠ 0 :=
        (ENNReal.rpow_pos_of_nonneg hW'x_pos (one_div_pos.mpr hp'_rpos).le).ne'
      rw [h1, ENNReal.top_mul h2] at hprod_lt_top
      exact lt_irrefl ∞ hprod_lt_top
    have hW'x_top : W'x ≠ ∞ := by
      intro htop
      have h1 : W'x ^ (1 / p'.toReal) = ∞ := by
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp'_rpos)]
      have h2 : Wx ^ (1 / p.toReal) ≠ 0 :=
        (ENNReal.rpow_pos_of_nonneg hWx_pos (one_div_pos.mpr hp_rpos).le).ne'
      rw [h1, ENNReal.mul_top h2] at hprod_lt_top
      exact lt_irrefl ∞ hprod_lt_top
    have hWx_cancel : Wx ^ (1 / p.toReal) * Wx ^ (-1 / p.toReal) = 1 := by
      rw [← ENNReal.rpow_add _ _ hWx_pos.ne' hWx_top,
        show (1 : ℝ) / p.toReal + -1 / p.toReal = 0 by ring, ENNReal.rpow_zero]
    have hW'x_cancel : W'x ^ (1 / p'.toReal) * W'x ^ (-1 / p'.toReal) = 1 := by
      rw [← ENNReal.rpow_add _ _ hW'x_pos.ne' hW'x_top,
        show (1 : ℝ) / p'.toReal + -1 / p'.toReal = 0 by ring, ENNReal.rpow_zero]
    calc ∫⁻ y in Metric.ball x t, ‖f y‖ₑ * ‖g y‖ₑ ∂μ
      _ ≤ eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t)) *
            eLpNorm g p' ((μ.withDensity w').restrict (Metric.ball x t)) := hholder_x
      _ = (Wx ^ (1 / p.toReal) * W'x ^ (1 / p'.toReal)) *
            (weightedLocalLpAvg μ w p t f x * weightedLocalLpAvg μ w' p' t g x) := by
          simp only [weightedLocalLpAvg_apply]
          calc eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t)) *
                eLpNorm g p' ((μ.withDensity w').restrict (Metric.ball x t))
            _ = (Wx ^ (1 / p.toReal) * Wx ^ (-1 / p.toReal)) *
                  eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t)) *
                  ((W'x ^ (1 / p'.toReal) * W'x ^ (-1 / p'.toReal)) *
                    eLpNorm g p' ((μ.withDensity w').restrict (Metric.ball x t))) := by
                rw [hWx_cancel, hW'x_cancel, one_mul, one_mul]
            _ = (Wx ^ (1 / p.toReal) * W'x ^ (1 / p'.toReal)) *
                  ((Wx ^ (-1 / p.toReal) *
                      eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t))) *
                    (W'x ^ (-1 / p'.toReal) *
                      eLpNorm g p' ((μ.withDensity w').restrict (Metric.ball x t)))) := by
                ring
      _ ≤ (C_w * V₀) *
            (weightedLocalLpAvg μ w p t f x * weightedLocalLpAvg μ w' p' t g x) :=
          mul_le_mul_left hAp_x _
  -- Step 3: Outer Hölder inequality in `x` against `μ` with weights `v`, `v'`
  have hAf_aem : AEMeasurable (weightedLocalLpAvg μ w p t f) μ :=
    aemeasurable_weightedLocalLpAvg_finite hw hp0 hp_top t hf
  have hAg_aem : AEMeasurable (weightedLocalLpAvg μ w' p' t g) μ :=
    aemeasurable_weightedLocalLpAvg_finite hw' hp'0 hp'_top t hg
  have hae_outer :
      (fun x : E ↦ weightedLocalLpAvg μ w p t f x * weightedLocalLpAvg μ w' p' t g x) =ᵐ[μ]
        fun x : E ↦
          (v x ^ (1 / q.toReal) * weightedLocalLpAvg μ w p t f x) *
            (v' x ^ (1 / q'.toReal) * weightedLocalLpAvg μ w' p' t g x) := by
    filter_upwards [hv_pos, hv_top] with x hx0 hx_top
    have h1 : v x ^ (1 / q.toReal) * v' x ^ (1 / q'.toReal) = 1 :=
      ennreal_rpow_inv_mul_dual_eq_one hx0 hx_top hq_real
    calc weightedLocalLpAvg μ w p t f x * weightedLocalLpAvg μ w' p' t g x
      _ = (v x ^ (1 / q.toReal) * v' x ^ (1 / q'.toReal)) *
            (weightedLocalLpAvg μ w p t f x * weightedLocalLpAvg μ w' p' t g x) := by
          rw [h1, one_mul]
      _ = (v x ^ (1 / q.toReal) * weightedLocalLpAvg μ w p t f x) *
            (v' x ^ (1 / q'.toReal) * weightedLocalLpAvg μ w' p' t g x) := by ring
  have houter :
      ∫⁻ x, weightedLocalLpAvg μ w p t f x * weightedLocalLpAvg μ w' p' t g x ∂μ ≤
        eWeightedAmalgamNorm μ w v p q t f * eWeightedAmalgamNorm μ w' v' p' q' t g := by
    rw [lintegral_congr_ae hae_outer]
    calc ∫⁻ x, (v x ^ (1 / q.toReal) * weightedLocalLpAvg μ w p t f x) *
            (v' x ^ (1 / q'.toReal) * weightedLocalLpAvg μ w' p' t g x) ∂μ
      _ ≤ (∫⁻ x, (v x ^ (1 / q.toReal) * weightedLocalLpAvg μ w p t f x) ^ q.toReal ∂μ) ^
              (1 / q.toReal) *
            (∫⁻ x, (v' x ^ (1 / q'.toReal) * weightedLocalLpAvg μ w' p' t g x) ^ q'.toReal ∂μ) ^
              (1 / q'.toReal) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq_real
            ((hv.pow_const (1 / q.toReal)).aemeasurable.mul hAf_aem)
            ((hv'.pow_const (1 / q'.toReal)).aemeasurable.mul hAg_aem)
      _ = eWeightedAmalgamNorm μ w v p q t f * eWeightedAmalgamNorm μ w' v' p' q' t g := by
          congr 1
          · rw [eWeightedAmalgamNorm_def,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
                (hAf_aem.mono_ac (withDensity_absolutelyContinuous μ v)).aestronglyMeasurable]
            simp only [eNorm_eq_self]
            rw [lintegral_withDensity_eq_lintegral_mul₀ hv.aemeasurable
              (hAf_aem.pow_const q.toReal)]
            congr 1
            refine lintegral_congr fun x ↦ ?_
            change (v x ^ (1 / q.toReal) * weightedLocalLpAvg μ w p t f x) ^ q.toReal =
              v x * weightedLocalLpAvg μ w p t f x ^ q.toReal
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_rpos.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq_rpos.ne', ENNReal.rpow_one]
          · rw [eWeightedAmalgamNorm_def,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'0 hq'_top
                (hAg_aem.mono_ac (withDensity_absolutelyContinuous μ v')).aestronglyMeasurable]
            simp only [eNorm_eq_self]
            rw [lintegral_withDensity_eq_lintegral_mul₀ hv'.aemeasurable
              (hAg_aem.pow_const q'.toReal)]
            congr 1
            refine lintegral_congr fun x ↦ ?_
            change (v' x ^ (1 / q'.toReal) * weightedLocalLpAvg μ w' p' t g x) ^ q'.toReal =
              v' x * weightedLocalLpAvg μ w' p' t g x ^ q'.toReal
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq'_rpos.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq'_rpos.ne', ENNReal.rpow_one]
  -- Step 4: Combine and cancel `V₀`
  have hcomb :
      V₀ * ∫⁻ y, ‖f y‖ₑ * ‖g y‖ₑ ∂μ ≤
        V₀ * (C_w * eWeightedAmalgamNorm μ w v p q t f *
          eWeightedAmalgamNorm μ w' v' p' q' t g) := by
    calc V₀ * ∫⁻ y, ‖f y‖ₑ * ‖g y‖ₑ ∂μ
      _ = ∫⁻ x, ∫⁻ y in Metric.ball x t, ‖f y‖ₑ * ‖g y‖ₑ ∂μ ∂μ := htonelli
      _ ≤ ∫⁻ x, (C_w * V₀) *
            (weightedLocalLpAvg μ w p t f x * weightedLocalLpAvg μ w' p' t g x) ∂μ :=
          lintegral_mono hball_inner
      _ = (C_w * V₀) *
            ∫⁻ x, weightedLocalLpAvg μ w p t f x * weightedLocalLpAvg μ w' p' t g x ∂μ :=
          lintegral_const_mul'' (C_w * V₀) (hAf_aem.mul hAg_aem)
      _ ≤ (C_w * V₀) *
            (eWeightedAmalgamNorm μ w v p q t f * eWeightedAmalgamNorm μ w' v' p' q' t g) :=
          mul_le_mul_right houter _
      _ = V₀ * (C_w * eWeightedAmalgamNorm μ w v p q t f *
            eWeightedAmalgamNorm μ w' v' p' q' t g) := by ring
  exact (ENNReal.mul_le_mul_iff_right hball_pos.ne' hball_top).mp hcomb

end HolderInequality

/-! ### 6. Non-Vacuity Witness on `ℝ` -/

section NonVacuity

/-- Non-vacuity and non-tautology witness on `(ℝ, dx)` with unit weights `w = v = 1` and
exponents `p = q = 2`, scale `t = 1`: `1_{B(0, 1)}` belongs to `W(L^2, L^2)_1` whereas the
constant function `1` does not. -/
theorem exists_memWeightedAmalgam_and_not_memWeightedAmalgam :
    ∃ f₁ f₂ : ℝ → ℝ,
      MemWeightedAmalgam volume (fun _ ↦ (1 : ℝ≥0∞)) (fun _ ↦ (1 : ℝ≥0∞)) 2 2 1 f₁ ∧
        ¬ MemWeightedAmalgam volume (fun _ ↦ (1 : ℝ≥0∞)) (fun _ ↦ (1 : ℝ≥0∞)) 2 2 1 f₂ := by
  let w : ℝ → ℝ≥0∞ := fun _ ↦ 1
  let f₁ : ℝ → ℝ := (Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  let f₂ : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hw : Measurable w := measurable_const
  have hw_eq : volume.withDensity w = volume := withDensity_one
  have hball_vol : ∀ x : ℝ, volume.withDensity w (Metric.ball x 1) = 2 := by
    intro x
    rw [hw_eq, Real.volume_ball]
    norm_num
  refine ⟨f₁, f₂, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hw_eq]
      exact (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
    · have hen :
          (fun y : ℝ ↦ ‖f₁ y‖ₑ) = (Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext y
        by_cases hy : y ∈ Metric.ball (0 : ℝ) 1
        · simp [f₁, hy]
        · simp [f₁, hy]
      have heq_norm :
          eWeightedAmalgamNorm volume w w 2 2 1 f₁ =
            eWeightedAmalgamNorm volume w w 2 2 1
              ((Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
        refine le_antisymm ?_ ?_
        · refine eWeightedAmalgamNorm_mono_ae hw w
            ((measurable_const.indicator measurableSet_ball).aestronglyMeasurable) ?_
          exact Filter.Eventually.of_forall fun y ↦ le_of_eq (congr_fun hen y)
        · refine eWeightedAmalgamNorm_mono_ae hw w
            ((measurable_const.indicator measurableSet_ball).aestronglyMeasurable) ?_
          exact Filter.Eventually.of_forall fun y ↦ le_of_eq (congr_fun hen y).symm
      rw [heq_norm]
      have hle :
          eWeightedAmalgamNorm volume w w 2 2 1
            ((Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
            (volume.withDensity w (Metric.ball (0 : ℝ) (1 + 1))) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        eWeightedAmalgamNorm_indicator_ball_le_rpow volume hw w (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
          (fun x _ ↦ by rw [hball_vol x]; norm_num)
          (fun x _ ↦ by rw [hball_vol x]; norm_num)
      refine hle.trans_lt ?_
      rw [hw_eq, Real.volume_ball]
      norm_num [ENNReal.rpow_lt_top_of_nonneg]
  · intro hmem
    have havg : weightedLocalLpAvg volume w 2 1 f₂ = fun _ : ℝ ↦ (1 : ℝ≥0∞) := by
      ext x
      rw [weightedLocalLpAvg_apply, hball_vol x]
      have h1 : (fun _ : ℝ ↦ (1 : ℝ)) = Set.univ.indicator (fun _ ↦ (1 : ℝ)) := by
        ext _; simp
      have hnorm :
          eLpNorm f₂ 2 ((volume.withDensity w).restrict (Metric.ball x 1)) =
            (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) := by
        change eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 2
          ((volume.withDensity w).restrict (Metric.ball x 1)) = _
        rw [h1, eLpNorm_indicator_const MeasurableSet.univ.nullMeasurableSet (by norm_num)
          (by norm_num)]
        simp [hball_vol x]
      rw [hnorm, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
      norm_num
    have hinf : eWeightedAmalgamNorm volume w w 2 2 1 f₂ = ∞ := by
      rw [eWeightedAmalgamNorm_def, havg, hw_eq]
      have h1 : (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = Set.univ.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext _; simp
      rw [h1, eLpNorm_indicator_const MeasurableSet.univ.nullMeasurableSet (by norm_num)
        (by norm_num)]
      simp
    rw [memWeightedAmalgam_iff] at hmem
    exact lt_irrefl ∞ (hinf ▸ hmem.2)

end NonVacuity

end MeasureTheory
