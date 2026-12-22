/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Estimation.Elicitability.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.PiSystem
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density

/-!
# Gaussian Benchmarks, Smooth Unimodal Approximants, and Interval-Integral Recovery

Reusable tools for scoring-rule elicitability and identifiability on `ℝ`:

1. **Interval-integral recovery** (`PaperLib.MeasureTheory` namespace):
   `PaperLib.MeasureTheory.ae_eq_zero_Ioc_of_forall_intervalIntegral_eq_zero`,
   `PaperLib.MeasureTheory.ae_eq_zero_restrict_Ioi_of_forall_intervalIntegral_eq_zero`,
   `PaperLib.MeasureTheory.ae_eq_zero_restrict_Iio_of_forall_intervalIntegral_eq_zero`,
   `PaperLib.MeasureTheory.ae_eq_zero_of_forall_intervalIntegral_eq_zero`,
   `PaperLib.MeasureTheory.dense_compl_of_measure_eq_zero`,
   `PaperLib.MeasureTheory.ae_eq_zero_restrict_Ioo_of_dense_intervalIntegral_eq_zero`,
   `PaperLib.MeasureTheory.locallyIntegrable_of_integrable_mul_gaussianPDFReal`, and
   `PaperLib.MeasureTheory.intervalIntegrable_of_integrable_mul_gaussianPDFReal`.
2. **Gaussian unimodality & mean elicitability/identifiability benchmarks**:
   `PaperLib.Statistics.gaussianPDFReal_isProbDensity`,
   `PaperLib.Statistics.gaussianPDFReal_contDiff`,
   `PaperLib.Statistics.gaussianPDFReal_isStrictlyUnimodal`,
   `PaperLib.Statistics.gaussianPDFReal_modeSet`,
   `PaperLib.Statistics.bimodalGaussianMix_not_isUnimodal`, `PaperLib.Statistics.meanSet`,
   `PaperLib.Statistics.gaussianPDFReal_meanSet`,
   `PaperLib.Statistics.linearIdentFun_isStrictlyIdentifiable_mean`,
   and `PaperLib.Statistics.squaredLoss_isStrictlyConsistent_mean`.
3. **Smooth strictly unimodal uniform approximants**:
   `PaperLib.Statistics.unnormalizedSmoothApprox` and `PaperLib.Statistics.smoothUnimodalApprox`,
   proving $C^\infty$ regularity, strict positivity, strict unimodality with prescribed mode
   `m ∈ [a, b]`, global domination by a multiple of `gaussianPDFReal m 1`, pointwise convergence to
   `(b - a)⁻¹ * 1_[a, b]`, and the dominated limit theorem
   `PaperLib.Statistics.tendsto_integral_mul_smoothUnimodalApprox`.

## References

- T. Gneiting, *Making and Evaluating Point Forecasts*, J. Amer. Statist. Assoc. 106 (2011),
  746–762, doi:10.1198/jasa.2011.r10138.
- T. Fissler and J. F. Ziegel, *Higher order elicitability and Osband's principle*,
  Ann. Statist. 44 (2016), no. 4, 1680–1707, doi:10.1214/16-aos1439.
* Claudio Heinrich-Mertsching, Tobias Fissler, *Is the mode elicitable relative to unimodal
  distributions?*, arXiv:2109.00464 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped NNReal Real Topology

/-! ### Interval-integral vanishing and local integrability from Gaussian weights -/

namespace PaperLib.MeasureTheory

section IntervalRecovery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}

/-- If `f : ℝ → E` is integrable on `[a, b]` (`a ≤ b`) and `∫ y in c..d, f y = 0` for all
`a ≤ c ≤ d ≤ b`, then `f = 0` Lebesgue almost everywhere on `(a, b]`. -/
theorem ae_eq_zero_Ioc_of_forall_intervalIntegral_eq_zero {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b)
    (hzero : ∀ c d, a ≤ c → c ≤ d → d ≤ b → ∫ y in c..d, f y = 0) :
    f =ᵐ[volume.restrict (Ioc a b)] 0 := by
  let g : ℝ → E := (Ioc a b).indicator f
  have hg_int : Integrable g volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf_int).integrable_indicator
      measurableSet_Ioc
  let S : Set (Set ℝ) := {s : Set ℝ | ∃ l u : ℝ, l ≤ u ∧ Ioc l u = s}
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom S :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc_le ℝ)
  have hpi : IsPiSystem S := by
    rintro _ ⟨l₁, u₁, -, rfl⟩ _ ⟨l₂, u₂, -, rfl⟩ ⟨y, hy⟩
    rw [Ioc_inter_Ioc] at hy ⊢
    exact ⟨max l₁ l₂, min u₁ u₂, (hy.1.trans_le hy.2).le, rfl⟩
  have huniv : ∫ y, g y ∂volume = 0 := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
    exact hzero a b le_rfl hab le_rfl
  have hS : ∀ s ∈ S, ∫ y in s, g y ∂volume = 0 := by
    rintro _ ⟨l, u, -, rfl⟩
    rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc]
    by_cases hle : max l a < min u b
    · rw [← intervalIntegral.integral_of_le hle.le]
      exact hzero _ _ (le_max_right l a) hle.le (min_le_right u b)
    · rw [Ioc_eq_empty hle, setIntegral_empty]
  have hall := TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl hgen hpi hg_int huniv hS
  have hg_zero : g =ᵐ[volume] 0 :=
    hg_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall s hs
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  exact hg_zero.mono fun y hy hy_mem ↦ by simpa [g, hy_mem] using hy

/-- If `f : ℝ → E` is locally integrable on `[x₀, +∞)` and `∫ y in c..d, f y = 0` for all
`x₀ ≤ c ≤ d`, then `f = 0` Lebesgue almost everywhere on `(x₀, +∞)`. -/
theorem ae_eq_zero_restrict_Ioi_of_forall_intervalIntegral_eq_zero {x₀ : ℝ}
    (hf_int : ∀ b, x₀ ≤ b → IntervalIntegrable f volume x₀ b)
    (hzero : ∀ c d, x₀ ≤ c → c ≤ d → ∫ y in c..d, f y = 0) :
    f =ᵐ[volume.restrict (Ioi x₀)] 0 := by
  have hcover : Ioi x₀ = ⋃ n : ℕ, Ioc x₀ (x₀ + n) := by
    ext y
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_ge (y - x₀)
      exact ⟨n, hy, by linarith⟩
    · rintro ⟨n, h1, _⟩; exact h1
  rw [hcover, ae_eq_restrict_iUnion_iff]
  intro n
  exact ae_eq_zero_Ioc_of_forall_intervalIntegral_eq_zero (le_add_of_nonneg_right n.cast_nonneg)
    (hf_int _ (le_add_of_nonneg_right n.cast_nonneg))
    fun c d hc hcd _ ↦ hzero c d hc hcd

/-- If `f : ℝ → E` is locally integrable on `(-∞, x₀]` and `∫ y in c..d, f y = 0` for all
`c ≤ d ≤ x₀`, then `f = 0` Lebesgue almost everywhere on `(-∞, x₀)`. -/
theorem ae_eq_zero_restrict_Iio_of_forall_intervalIntegral_eq_zero {x₀ : ℝ}
    (hf_int : ∀ a, a ≤ x₀ → IntervalIntegrable f volume a x₀)
    (hzero : ∀ c d, c ≤ d → d ≤ x₀ → ∫ y in c..d, f y = 0) :
    f =ᵐ[volume.restrict (Iio x₀)] 0 := by
  have hsub : Iio x₀ ⊆ ⋃ n : ℕ, Ioc (x₀ - (n + 1)) x₀ := fun y hy ↦ by
    simp only [mem_iUnion, mem_Ioc]
    obtain ⟨n, hn⟩ := exists_nat_gt (x₀ - y)
    exact ⟨n, by linarith, hy.le⟩
  refine ae_restrict_of_ae_restrict_of_subset hsub ?_
  rw [ae_restrict_iUnion_iff]
  intro n
  have hle : x₀ - (n + 1 : ℝ) ≤ x₀ := by linarith [show (0 : ℝ) ≤ n + 1 by positivity]
  exact ae_eq_zero_Ioc_of_forall_intervalIntegral_eq_zero hle (hf_int _ hle)
    fun c d _ hcd hdx ↦ hzero c d hcd hdx

/-- If `f : ℝ → E` is interval-integrable on all compact intervals and `∫ y in a..b, f y = 0` for
all `a ≤ b`, then `f = 0` Lebesgue almost everywhere on `ℝ`. -/
theorem ae_eq_zero_of_forall_intervalIntegral_eq_zero
    (hf_int : ∀ a b, IntervalIntegrable f volume a b)
    (hzero : ∀ a b, a ≤ b → ∫ y in a..b, f y = 0) :
    f =ᵐ[volume] 0 := by
  have hcover : (Set.univ : Set ℝ) = ⋃ n : ℕ, Ioc (-(n : ℝ)) n := by
    ext y
    simp only [mem_univ, mem_iUnion, mem_Ioc, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt |y|
    rcases abs_lt.mp hn with ⟨h1, h2⟩
    exact ⟨n, h1, h2.le⟩
  rw [← Measure.restrict_univ (μ := volume), hcover, ae_eq_restrict_iUnion_iff]
  intro n
  have hle : -(n : ℝ) ≤ n := by linarith [n.cast_nonneg (α := ℝ)]
  exact ae_eq_zero_Ioc_of_forall_intervalIntegral_eq_zero hle (hf_int _ _)
    fun c d _ hcd _ ↦ hzero c d hcd

/-- The complement of any Lebesgue null set in `ℝ` is dense. -/
theorem dense_compl_of_measure_eq_zero {N : Set ℝ} (hN : volume N = 0) : Dense Nᶜ := by
  rw [dense_iff_inter_open]
  intro U hU hne
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hsub : U ⊆ N := fun x hx ↦ by
    by_contra hxN
    have hmem : x ∈ U ∩ Nᶜ := ⟨hx, hxN⟩
    rw [hempty] at hmem
    exact hmem
  exact (hU.measure_pos volume hne).not_ge ((measure_mono hsub).trans_eq hN)

/-- If `f : ℝ → E` is locally integrable on `(a, b)` and `∫ y in c..d, f y = 0` whenever `c < d`
belong to a dense subset `D ⊆ ℝ` inside `(a, b)`, then `f = 0` Lebesgue almost everywhere on
`(a, b)`. -/
theorem ae_eq_zero_restrict_Ioo_of_dense_intervalIntegral_eq_zero {a b : ℝ} (hab : a < b)
    {D : Set ℝ} (hD : Dense D)
    (hf_int : ∀ c d, a < c → c ≤ d → d < b → IntervalIntegrable f volume c d)
    (hzero : ∀ c ∈ D, ∀ d ∈ D, a < c → c < d → d < b → ∫ y in c..d, f y = 0) :
    f =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have hint_sub : ∀ {c₀ d₀}, a < c₀ → c₀ ≤ d₀ → d₀ < b →
      ∀ c d, c₀ ≤ c → c ≤ d → d ≤ d₀ → ∫ y in c..d, f y = 0 := by
    intro c₀ d₀ hc₀ _hcd₀ hd₀ c d hc hcd hd
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · exact intervalIntegral.integral_same
    let c₁ : ℝ := (a + c₀) / 2
    let d₁ : ℝ := (d₀ + b) / 2
    have hac₁ : a < c₁ := by dsimp [c₁]; linarith
    have hc₁c : c₁ < c := by dsimp [c₁]; linarith
    have hdd₁ : d < d₁ := by dsimp [d₁]; linarith
    have hd₁b : d₁ < b := by dsimp [d₁]; linarith
    have hI : IntervalIntegrable f volume c₁ d₁ := hf_int c₁ d₁ hac₁ (by linarith) hd₁b
    have hcont : ContinuousOn (fun z ↦ ∫ y in c₁..z, f y) (Icc c₁ d₁) := by
      simpa [uIcc_of_le (show c₁ ≤ d₁ by linarith)] using
        intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
    obtain ⟨ck, hckD, hck_lim⟩ := mem_closure_iff_seq_limit.mp (hD c)
    obtain ⟨dk, hdkD, hdk_lim⟩ := mem_closure_iff_seq_limit.mp (hD d)
    have hev_c1 : ∀ᶠ k in atTop, c₁ < ck k := hck_lim (Ioi_mem_nhds hc₁c)
    have hev_c2 : ∀ᶠ k in atTop, ck k < (c + d) / 2 :=
      hck_lim (Iio_mem_nhds (by linarith))
    have hev_d1 : ∀ᶠ k in atTop, (c + d) / 2 < dk k :=
      hdk_lim (Ioi_mem_nhds (by linarith))
    have hev_d2 : ∀ᶠ k in atTop, dk k < d₁ := hdk_lim (Iio_mem_nhds hdd₁)
    have hev_zero : ∀ᶠ k in atTop,
        (∫ y in c₁..dk k, f y) - (∫ y in c₁..ck k, f y) = 0 := by
      filter_upwards [hev_c1, hev_c2, hev_d1, hev_d2] with k hk1 hk2 hk3 hk4
      have hc_mem : ck k ∈ uIcc c₁ d₁ :=
        uIcc_of_le (show c₁ ≤ d₁ by linarith) ▸ ⟨hk1.le, (hk2.trans hk3).le.trans hk4.le⟩
      have hd_mem : dk k ∈ uIcc c₁ d₁ :=
        uIcc_of_le (show c₁ ≤ d₁ by linarith) ▸ ⟨(hk1.trans (hk2.trans hk3)).le, hk4.le⟩
      rw [intervalIntegral.integral_interval_sub_left
        (hI.mono_set (uIcc_subset_uIcc_left hd_mem))
        (hI.mono_set (uIcc_subset_uIcc_left hc_mem))]
      exact hzero (ck k) (hckD k) (dk k) (hdkD k) (hac₁.trans hk1) (hk2.trans hk3)
        (hk4.trans hd₁b)
    have hc_lim : Tendsto (fun k ↦ ∫ y in c₁..ck k, f y) atTop
        (𝓝 (∫ y in c₁..c, f y)) := by
      have hc_mem : c ∈ Icc c₁ d₁ := ⟨hc₁c.le, hlt.le.trans hdd₁.le⟩
      refine (hcont.continuousWithinAt hc_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hck_lim ?_)
      filter_upwards [hev_c1, hev_c2] with k hk1 hk2
      exact ⟨hk1.le, hk2.le.trans (by linarith)⟩
    have hd_lim : Tendsto (fun k ↦ ∫ y in c₁..dk k, f y) atTop
        (𝓝 (∫ y in c₁..d, f y)) := by
      have hd_mem : d ∈ Icc c₁ d₁ := ⟨(hc₁c.trans hlt).le, hdd₁.le⟩
      refine (hcont.continuousWithinAt hd_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdk_lim ?_)
      filter_upwards [hev_d1, hev_d2] with k hk1 hk2
      exact ⟨(hc₁c.trans (by linarith : c < (c + d) / 2)).trans hk1 |>.le, hk2.le⟩
    have hdiff_lim := hd_lim.sub hc_lim
    have hdiff_zero : (∫ y in c₁..d, f y) - (∫ y in c₁..c, f y) = 0 :=
      tendsto_nhds_unique hdiff_lim
        (tendsto_const_nhds.congr' (hev_zero.mono fun k hk ↦ hk.symm))
    have hc_mem : c ∈ uIcc c₁ d₁ :=
      uIcc_of_le (show c₁ ≤ d₁ by linarith) ▸ ⟨hc₁c.le, hlt.le.trans hdd₁.le⟩
    have hd_mem : d ∈ uIcc c₁ d₁ :=
      uIcc_of_le (show c₁ ≤ d₁ by linarith) ▸ ⟨(hc₁c.trans hlt).le, hdd₁.le⟩
    rw [intervalIntegral.integral_interval_sub_left
      (hI.mono_set (uIcc_subset_uIcc_left hd_mem))
      (hI.mono_set (uIcc_subset_uIcc_left hc_mem))] at hdiff_zero
    exact hdiff_zero
  have hcover : Ioo a b =
      ⋃ n : ℕ, Ioc (a + (b - a) / (n + 3 : ℝ)) (b - (b - a) / (n + 3 : ℝ)) := by
    ext y
    simp only [mem_Ioo, mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨hay, hyb⟩
      have hmin : 0 < min (y - a) (b - y) := lt_min (sub_pos.mpr hay) (sub_pos.mpr hyb)
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / min (y - a) (b - y))
      have hdiv : (b - a) / (n + 3 : ℝ) < min (y - a) (b - y) := by
        rw [div_lt_iff₀ (by positivity)]
        have hn' : (b - a) < (n : ℝ) * min (y - a) (b - y) :=
          (div_lt_iff₀ hmin).mp hn
        nlinarith [hmin]
      exact ⟨n, by linarith [hdiv.trans_le (min_le_left _ _)],
        by linarith [hdiv.trans_le (min_le_right _ _)]⟩
    · rintro ⟨n, h1, h2⟩
      have hpos : 0 < (b - a) / (n + 3 : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
      exact ⟨by linarith, by linarith⟩
  rw [hcover, ae_eq_restrict_iUnion_iff]
  intro n
  let ε : ℝ := (b - a) / (n + 3 : ℝ)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hab) (by positivity)
  have _h3 : (3 : ℝ) ≤ (n + 3 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  have h2ε : 2 * ε < b - a := by
    rw [show 2 * ε = (2 / (n + 3 : ℝ)) * (b - a) by dsimp [ε]; ring]
    have hlt1 : 2 / (n + 3 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith [sub_pos.mpr hab]
  exact ae_eq_zero_Ioc_of_forall_intervalIntegral_eq_zero (by linarith)
    (hf_int (a + ε) (b - ε) (by linarith) (by linarith) (by linarith))
    (hint_sub (by linarith) (by linarith) (by linarith))

private lemma continuous_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal μ v) := by
  rw [gaussianPDFReal_def]
  exact continuous_const.mul
    (Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const _))

/-- If `φ : ℝ → ℝ` is measurable and `y ↦ φ y * gaussianPDFReal μ v y` is integrable against
Lebesgue measure (`v ≠ 0`), then `φ` is locally integrable on `ℝ`. -/
theorem locallyIntegrable_of_integrable_mul_gaussianPDFReal {φ : ℝ → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hmeas : Measurable φ)
    (hint : Integrable (fun y ↦ φ y * gaussianPDFReal μ v y) volume) :
    LocallyIntegrable φ volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  by_cases hKne : K.Nonempty
  · obtain ⟨y₀, _, hy₀_min⟩ :=
      hK.exists_isMinOn hKne (continuous_gaussianPDFReal μ v).continuousOn
    let c : ℝ := gaussianPDFReal μ v y₀
    have hc : 0 < c := gaussianPDFReal_pos μ v y₀ hv
    refine ((hint.norm.const_mul c⁻¹).integrableOn (s := K)).mono'
      hmeas.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' hK.measurableSet]
    refine Eventually.of_forall fun y hy ↦ ?_
    calc
      ‖φ y‖ = c⁻¹ * (|φ y| * c) := by rw [Real.norm_eq_abs]; field_simp
      _ ≤ c⁻¹ * (|φ y| * gaussianPDFReal μ v y) := by gcongr; exact hy₀_min hy
      _ = c⁻¹ * ‖φ y * gaussianPDFReal μ v y‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  · rw [not_nonempty_iff_eq_empty.mp hKne]
    exact integrableOn_empty

/-- If `φ : ℝ → ℝ` is measurable and `y ↦ φ y * gaussianPDFReal μ v y` is integrable against
Lebesgue measure (`v ≠ 0`), then `φ` is interval-integrable on every `[a, b]`. -/
theorem intervalIntegrable_of_integrable_mul_gaussianPDFReal {φ : ℝ → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hmeas : Measurable φ)
    (hint : Integrable (fun y ↦ φ y * gaussianPDFReal μ v y) volume) (a b : ℝ) :
    IntervalIntegrable φ volume a b :=
  ((locallyIntegrable_of_integrable_mul_gaussianPDFReal hv hmeas hint).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

end IntervalRecovery

end PaperLib.MeasureTheory

/-! ### Gaussian unimodality and elicitability/identifiability of the mean -/

namespace PaperLib.Statistics

section GaussianAndMean

/-- Every non-degenerate real Gaussian density `gaussianPDFReal μ v` (`v ≠ 0`) is a probability
density with respect to Lebesgue measure. -/
theorem gaussianPDFReal_isProbDensity {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbDensity volume (gaussianPDFReal μ v) :=
  isProbDensity_iff.2
    ⟨(measurable_gaussianPDFReal μ v).aemeasurable,
      ae_of_all _ (gaussianPDFReal_nonneg μ v),
      integrable_gaussianPDFReal μ v,
      integral_gaussianPDFReal_eq_one μ hv⟩

/-- Every real Gaussian density `gaussianPDFReal μ v` is smooth (`C^∞`). -/
theorem gaussianPDFReal_contDiff (μ : ℝ) (v : ℝ≥0) {n : ℕ∞} :
    ContDiff ℝ n (gaussianPDFReal μ v) := by
  rw [gaussianPDFReal_def]
  exact contDiff_const.mul
    (Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).pow 2).neg.div_const _))

private lemma gaussianPDFReal_strictMonoOn {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMonoOn (gaussianPDFReal μ v) (Iic μ) := by
  intro x _ y hy hxy
  have _hv_pos : (0 : ℝ) < 2 * v := by
    have : 0 < v := pos_iff_ne_zero.mpr hv
    positivity
  have _hpre : 0 < (√(2 * π * v))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hsq : (y - μ) ^ 2 < (x - μ) ^ 2 := by nlinarith [mem_Iic.mp hy]
  simp only [gaussianPDFReal_def]
  gcongr

private lemma gaussianPDFReal_strictAntiOn {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    StrictAntiOn (gaussianPDFReal μ v) (Ici μ) := by
  intro x hx y _ hxy
  have _hv_pos : (0 : ℝ) < 2 * v := by
    have : 0 < v := pos_iff_ne_zero.mpr hv
    positivity
  have _hpre : 0 < (√(2 * π * v))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hsq : (x - μ) ^ 2 < (y - μ) ^ 2 := by nlinarith [mem_Ici.mp hx]
  simp only [gaussianPDFReal_def]
  gcongr

/-- Every non-degenerate Gaussian density `gaussianPDFReal μ v` (`v ≠ 0`) is strictly unimodal. -/
theorem gaussianPDFReal_isStrictlyUnimodal {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    IsStrictlyUnimodal (gaussianPDFReal μ v) :=
  isStrictlyUnimodal_of_strictMonoOn_strictAntiOn
    (gaussianPDFReal_strictMonoOn hv) (gaussianPDFReal_strictAntiOn hv)

/-- The unique local maximizer of `gaussianPDFReal μ v` (`v ≠ 0`) is its mean `μ`. -/
@[simp]
theorem gaussianPDFReal_uniqueLocalMax {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    uniqueLocalMax (gaussianPDFReal μ v) (gaussianPDFReal_isStrictlyUnimodal hv) = μ := by
  refine (eq_uniqueLocalMax_of_isLocalMax (gaussianPDFReal_isStrictlyUnimodal hv) ?_).symm
  refine Eventually.of_forall fun y ↦ ?_
  rcases le_total y μ with hy | hy
  · exact (gaussianPDFReal_strictMonoOn hv).monotoneOn hy (mem_Iic.mpr le_rfl) hy
  · exact (gaussianPDFReal_strictAntiOn hv).antitoneOn (mem_Ici.mpr le_rfl) hy hy

/-- The mode set of `gaussianPDFReal μ v` (`v ≠ 0`) is the singleton `{μ}`. -/
@[simp]
theorem gaussianPDFReal_modeSet {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    modeSet (gaussianPDFReal μ v) = {μ} := by
  rw [modeSet_eq_singleton_uniqueLocalMax (gaussianPDFReal_isProbDensity hv)
    (gaussianPDFReal_contDiff μ v (n := 0)).continuous (gaussianPDFReal_isStrictlyUnimodal hv),
    gaussianPDFReal_uniqueLocalMax hv]

/-- The symmetric bimodal Gaussian mixture `(1/2) * N(-4, 1) + (1/2) * N(4, 1)` is a smooth
probability density on `ℝ` that is not unimodal. -/
theorem bimodalGaussianMix_not_isUnimodal :
    let g : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * gaussianPDFReal (-4) 1 y +
      (1 / 2 : ℝ) * gaussianPDFReal 4 1 y
    IsProbDensity volume g ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧ ¬ IsUnimodal g := by
  intro g
  have hg_meas : Measurable g :=
    ((measurable_gaussianPDFReal (-4) 1).const_mul _).add
      ((measurable_gaussianPDFReal 4 1).const_mul _)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp [g]
    have h1 := gaussianPDFReal_nonneg (-4) 1 y
    have h2 := gaussianPDFReal_nonneg 4 1 y
    positivity
  have hg_int : Integrable g volume :=
    ((integrable_gaussianPDFReal (-4) 1).const_mul _).add
      ((integrable_gaussianPDFReal 4 1).const_mul _)
  have hg_one : ∫ y, g y ∂volume = 1 := by
    dsimp [g]
    rw [integral_add ((integrable_gaussianPDFReal (-4) 1).const_mul _)
      ((integrable_gaussianPDFReal 4 1).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_gaussianPDFReal_eq_one (-4) one_ne_zero,
      integral_gaussianPDFReal_eq_one 4 one_ne_zero]
    norm_num
  have hg_prob : IsProbDensity volume g :=
    isProbDensity_iff.2 ⟨hg_meas.aemeasurable, ae_of_all _ hg_nn, hg_int, hg_one⟩
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_const.mul (gaussianPDFReal_contDiff (-4) 1)).add
      (contDiff_const.mul (gaussianPDFReal_contDiff 4 1))
  have hg_not_uni : ¬ IsUnimodal g := by
    intro huni
    obtain ⟨m, hmono, hanti⟩ := isUnimodal_iff.mp huni
    have hc : 0 < (√(2 * π))⁻¹ := by positivity
    have hexp8 : Real.exp (-8 : ℝ) < 1 / 4 := by
      have hgt : (4 : ℝ) < Real.exp 8 := lt_trans (by norm_num) (Real.add_one_lt_exp (by norm_num))
      rw [Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos 8) (by norm_num)).mpr (by norm_num at *; linarith)
    have h0_lt_neg4 : g 0 < g (-4) := by
      have hval0 : g 0 = (√(2 * π))⁻¹ * Real.exp (-8 : ℝ) := by
        simp only [g, gaussianPDFReal_def, NNReal.coe_one, mul_one]
        norm_num
        ring
      have hval4 : (1 / 2 : ℝ) * (√(2 * π))⁻¹ ≤ g (-4) := by
        have hpos2 : 0 ≤ (1 / 2 : ℝ) * gaussianPDFReal 4 1 (-4) :=
          mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _)
        simp only [g, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
          mul_one] at hpos2 ⊢
        linarith
      have h14 : (√(2 * π))⁻¹ * Real.exp (-8 : ℝ) < (1 / 2 : ℝ) * (√(2 * π))⁻¹ := by
        nlinarith [hexp8, hc]
      linarith
    have h0_lt_pos4 : g 0 < g 4 := by
      have hval0 : g 0 = (√(2 * π))⁻¹ * Real.exp (-8 : ℝ) := by
        simp only [g, gaussianPDFReal_def, NNReal.coe_one, mul_one]
        norm_num
        ring
      have hval4 : (1 / 2 : ℝ) * (√(2 * π))⁻¹ ≤ g 4 := by
        have hpos1 : 0 ≤ (1 / 2 : ℝ) * gaussianPDFReal (-4) 1 4 :=
          mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _)
        simp only [g, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
          mul_one] at hpos1 ⊢
        linarith
      have h14 : (√(2 * π))⁻¹ * Real.exp (-8 : ℝ) < (1 / 2 : ℝ) * (√(2 * π))⁻¹ := by
        nlinarith [hexp8, hc]
      linarith
    rcases le_total 0 m with hm | hm
    · exact h0_lt_neg4.not_ge (hmono (mem_Iic.mpr (by linarith)) (mem_Iic.mpr hm) (by norm_num))
    · exact h0_lt_pos4.not_ge (hanti (mem_Ici.mpr hm) (mem_Ici.mpr (by linarith)) (by norm_num))
  exact ⟨hg_prob, hg_smooth, hg_not_uni⟩

/-- The **mean functional** `f ↦ {∫ y, y * f y ∂volume}` for real-valued probability densities on
`ℝ`. -/
@[expose] noncomputable def meanSet (f : ℝ → ℝ) : Set ℝ :=
  {∫ y, y * f y ∂volume}

theorem meanSet_def (f : ℝ → ℝ) : meanSet f = {∫ y, y * f y ∂volume} := rfl

@[simp, grind =]
theorem mem_meanSet_iff {f : ℝ → ℝ} {x : ℝ} : x ∈ meanSet f ↔ x = ∫ y, y * f y ∂volume :=
  Iff.rfl

/-- Every non-degenerate Gaussian density `gaussianPDFReal μ v` (`v ≠ 0`) has finite first
moment. -/
theorem gaussianPDFReal_integrable_mul (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun y ↦ y * gaussianPDFReal μ v y) volume := by
  have hid : Integrable id (gaussianReal μ v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  rw [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def μ v,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (measurable_gaussianPDFReal μ v).aemeasurable
      (ae_of_all _ (gaussianPDFReal_nonneg μ v))] at hid
  simpa [smul_eq_mul, mul_comm] using hid

/-- Every non-degenerate Gaussian density `gaussianPDFReal μ v` (`v ≠ 0`) has finite second
moment. -/
theorem gaussianPDFReal_integrable_sq_mul (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun y ↦ y ^ 2 * gaussianPDFReal μ v y) volume := by
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def μ v,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (measurable_gaussianPDFReal μ v).aemeasurable
      (ae_of_all _ (gaussianPDFReal_nonneg μ v))] at hsq
  simpa [smul_eq_mul, mul_comm] using hsq

/-- The mean set of `gaussianPDFReal μ v` (`v ≠ 0`) is the singleton `{μ}`. -/
@[simp]
theorem gaussianPDFReal_meanSet (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    meanSet (gaussianPDFReal μ v) = {μ} := by
  have hm := integral_id_gaussianReal (μ := μ) (v := v)
  rw [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def μ v,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (measurable_gaussianPDFReal μ v).aemeasurable
      (ae_of_all _ (gaussianPDFReal_nonneg μ v)) (fun y : ℝ ↦ y)] at hm
  have heq : (fun y : ℝ ↦ y * gaussianPDFReal μ v y) =
      fun y : ℝ ↦ gaussianPDFReal μ v y • y := by
    ext y; simp [smul_eq_mul, mul_comm]
  rw [meanSet, heq, hm]

/-- The linear moment function `v (x, y) := x - y` strictly identifies the mean functional on
the class of Lebesgue probability densities with finite first moment. -/
theorem linearIdentFun_isStrictlyIdentifiable_mean :
    let F₁ : Set (ℝ → ℝ) := {f | IsProbDensity volume f ∧ Integrable (fun y ↦ y * f y) volume}
    IsStrictlyIdentifiable volume F₁ meanSet (fun p ↦ p.1 - p.2) := by
  intro F₁
  refine isStrictlyIdentifiable_iff.2 ⟨measurable_fst.sub measurable_snd, fun f hf x ↦ ?_⟩
  rcases hf with ⟨hf_prob, hf_m1⟩
  have hfun : (fun y ↦ (x - y) * f y) = fun y ↦ x * f y - y * f y := by
    ext y; ring
  have hint : Integrable (fun y ↦ (x - y) * f y) volume := by
    rw [hfun]
    exact (hf_prob.integrable.const_mul x).sub hf_m1
  refine ⟨hint, ?_⟩
  have heval : ∫ y, (x - y) * f y ∂volume = x - ∫ y, y * f y ∂volume := by
    rw [hfun, integral_sub (hf_prob.integrable.const_mul x) hf_m1, integral_const_mul,
      hf_prob.integral_eq_one, mul_one]
  rw [heval, sub_eq_zero, mem_meanSet_iff]

/-- The squared loss `s (x, y) := (x - y) ^ 2` is strictly consistent for the mean functional on
the class of Lebesgue probability densities with finite second moment. -/
theorem squaredLoss_isStrictlyConsistent_mean :
    let F₂ : Set (ℝ → ℝ) :=
      {f | IsProbDensity volume f ∧ Integrable (fun y ↦ y ^ 2 * f y) volume}
    IsStrictlyConsistent volume F₂ meanSet (fun p ↦ (p.1 - p.2) ^ 2) := by
  intro F₂
  refine isStrictlyConsistent_iff.2
    ⟨(measurable_fst.sub measurable_snd).pow_const 2, fun f hf x ↦ ?_⟩
  rcases hf with ⟨hf_prob, hf_m2⟩
  have hf_m1 : Integrable (fun y ↦ y * f y) volume := by
    have hdom : Integrable (fun y ↦ f y + y ^ 2 * f y) volume := hf_prob.integrable.add hf_m2
    refine hdom.mono'
      (measurable_id'.aemeasurable.mul hf_prob.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hf_prob.ae_nonneg] with y hy
    have habs : |y| ≤ 1 + y ^ 2 := by
      rcases le_total |y| 1 with h | h
      · linarith [sq_nonneg y]
      · have hsq : |y| ≤ |y| ^ 2 := le_self_pow₀ h (by norm_num)
        rw [sq_abs] at hsq
        linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy]
    calc
      |y| * f y ≤ (1 + y ^ 2) * f y := mul_le_mul_of_nonneg_right habs hy
      _ = f y + y ^ 2 * f y := by ring
  have hint : ∀ z : ℝ, Integrable (fun y ↦ (z - y) ^ 2 * f y) volume := fun z ↦ by
    have hfun : (fun y ↦ (z - y) ^ 2 * f y) =
        fun y ↦ (z ^ 2 * f y - 2 * z * (y * f y)) + y ^ 2 * f y := by
      ext y; ring
    rw [hfun]
    exact ((hf_prob.integrable.const_mul _).sub (hf_m1.const_mul _)).add hf_m2
  refine ⟨hint x, fun t ht ↦ ?_⟩
  rw [mem_meanSet_iff] at ht
  have hdiff : ∫ y, (x - y) ^ 2 * f y ∂volume - ∫ y, (t - y) ^ 2 * f y ∂volume = (x - t) ^ 2 := by
    rw [← integral_sub (hint x) (hint t)]
    have hsub : (fun y ↦ (x - y) ^ 2 * f y - (t - y) ^ 2 * f y) =
        fun y ↦ (x - t) ^ 2 * f y + 2 * (x - t) * (t * f y - y * f y) := by
      ext y; ring
    have hint1 : Integrable (fun y ↦ (x - t) ^ 2 * f y) volume := hf_prob.integrable.const_mul _
    have hint2 : Integrable (fun y ↦ 2 * (x - t) * (t * f y - y * f y)) volume :=
      ((hf_prob.integrable.const_mul t).sub hf_m1).const_mul _
    rw [hsub, integral_add hint1 hint2, integral_const_mul, hf_prob.integral_eq_one, mul_one,
      integral_const_mul, integral_sub (hf_prob.integrable.const_mul t) hf_m1,
      integral_const_mul, hf_prob.integral_eq_one, mul_one, ← ht, sub_self, mul_zero, add_zero]
  constructor
  · linarith [sq_nonneg (x - t)]
  · intro heq
    have hsq0 : (x - t) ^ 2 = 0 := by linarith
    have hxt : x = t := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [hxt]
    exact ht

end GaussianAndMean

/-! ### Smooth strictly unimodal uniform approximants -/

section SmoothApprox

private noncomputable def bumpCutoff (a b : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition ((n + 1 : ℝ) * (y - a) + 1) *
    Real.smoothTransition ((n + 1 : ℝ) * (b - y) + 1)

private lemma bumpCutoff_nonneg (a b : ℝ) (n : ℕ) (y : ℝ) : 0 ≤ bumpCutoff a b n y :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bumpCutoff_le_one (a b : ℝ) (n : ℕ) (y : ℝ) : bumpCutoff a b n y ≤ 1 := by
  calc
    bumpCutoff a b n y
      ≤ 1 * Real.smoothTransition ((n + 1 : ℝ) * (b - y) + 1) :=
        mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _)
    _ ≤ 1 := by rw [one_mul]; exact Real.smoothTransition.le_one _

private lemma bumpCutoff_contDiff (a b : ℝ) (n : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (bumpCutoff a b n) := by
  unfold bumpCutoff
  have h1 : ContDiff ℝ k (fun y : ℝ ↦ (n + 1 : ℝ) * (y - a) + 1) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const
  have h2 : ContDiff ℝ k (fun y : ℝ ↦ (n + 1 : ℝ) * (b - y) + 1) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).add contDiff_const
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

private lemma bumpCutoff_eq_one_of_mem_Icc {a b : ℝ} (n : ℕ) {y : ℝ} (hy : y ∈ Icc a b) :
    bumpCutoff a b n y = 1 := by
  have _hn : (0 : ℝ) ≤ n + 1 := by positivity
  have h1 : 1 ≤ (n + 1 : ℝ) * (y - a) + 1 := by nlinarith [hy.1]
  have h2 : 1 ≤ (n + 1 : ℝ) * (b - y) + 1 := by nlinarith [hy.2]
  simp [bumpCutoff, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

private lemma bumpCutoff_eq_zero_of_notMem_Icc {a b : ℝ} (n : ℕ) {y : ℝ}
    (hy : y ∉ Icc (a - 1) (b + 1)) : bumpCutoff a b n y = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hy
  have _hn : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  rcases hy with hlt | hgt
  · have harg : (n + 1 : ℝ) * (y - a) + 1 ≤ 0 := by nlinarith
    simp [bumpCutoff, Real.smoothTransition.zero_of_nonpos harg]
  · have harg : (n + 1 : ℝ) * (b - y) + 1 ≤ 0 := by nlinarith
    simp [bumpCutoff, Real.smoothTransition.zero_of_nonpos harg]

/-- Unnormalized smooth strictly unimodal approximant to `1_[a, b]` with mode at `m ∈ [a, b]`:
`smoothTransition ((n + 1) * (y - a) + 1) * smoothTransition ((n + 1) * (b - y) + 1) +`
`(n + 1)⁻¹ * exp (-(y - m)^2 / 2)`. -/
@[expose] noncomputable def unnormalizedSmoothApprox (a b m : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition ((n + 1 : ℝ) * (y - a) + 1) *
    Real.smoothTransition ((n + 1 : ℝ) * (b - y) + 1) +
      ((n + 1 : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / 2)

theorem unnormalizedSmoothApprox_def (a b m : ℝ) (n : ℕ) (y : ℝ) :
    unnormalizedSmoothApprox a b m n y =
      Real.smoothTransition ((n + 1 : ℝ) * (y - a) + 1) *
        Real.smoothTransition ((n + 1 : ℝ) * (b - y) + 1) +
          ((n + 1 : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / 2) := rfl

private lemma unnormalizedSmoothApprox_eq_bumpCutoff (a b m : ℝ) (n : ℕ) (y : ℝ) :
    unnormalizedSmoothApprox a b m n y =
      bumpCutoff a b n y + ((n + 1 : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / 2) := rfl

/-- Normalized smooth strictly unimodal probability density approximating `(b - a)⁻¹ * 1_[a, b]`
with unique mode `m ∈ [a, b]`. -/
@[expose] noncomputable def smoothUnimodalApprox (a b m : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  unnormalizedSmoothApprox a b m n y / ∫ t, unnormalizedSmoothApprox a b m n t ∂volume

theorem smoothUnimodalApprox_def (a b m : ℝ) (n : ℕ) (y : ℝ) :
    smoothUnimodalApprox a b m n y =
      unnormalizedSmoothApprox a b m n y / ∫ t, unnormalizedSmoothApprox a b m n t ∂volume := rfl

private lemma gaussianKernel_eq (m y : ℝ) :
    Real.exp (-(y - m) ^ 2 / 2) = √(2 * π * (1 : ℝ≥0)) * gaussianPDFReal m 1 y := by
  rw [gaussianPDFReal_def]
  have hpos : 0 < √(2 * π * (1 : ℝ≥0)) := by positivity
  simp only [NNReal.coe_one, mul_one] at hpos ⊢
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma integrable_gaussianKernel (m : ℝ) :
    Integrable (fun y ↦ Real.exp (-(y - m) ^ 2 / 2)) volume := by
  have hfun : (fun y ↦ Real.exp (-(y - m) ^ 2 / 2)) =
      fun y ↦ √(2 * π * (1 : ℝ≥0)) * gaussianPDFReal m 1 y := by
    ext y; exact gaussianKernel_eq m y
  rw [hfun]
  exact (integrable_gaussianPDFReal m 1).const_mul _

private lemma unnormalizedSmoothApprox_pos (a b m : ℝ) (n : ℕ) (y : ℝ) :
    0 < unnormalizedSmoothApprox a b m n y := by
  rw [unnormalizedSmoothApprox_eq_bumpCutoff]
  have hb := bumpCutoff_nonneg a b n y
  have htail : 0 < ((n + 1 : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / 2) := by positivity
  linarith

private lemma unnormalizedSmoothApprox_contDiff (a b m : ℝ) (n : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (unnormalizedSmoothApprox a b m n) := by
  have hfun : unnormalizedSmoothApprox a b m n =
      fun y ↦ bumpCutoff a b n y + ((n + 1 : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / 2) := rfl
  rw [hfun]
  have h1 : ContDiff ℝ k (bumpCutoff a b n) := bumpCutoff_contDiff a b n (k := k)
  have h2 : ContDiff ℝ k (fun y : ℝ ↦ ((n + 1 : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / 2)) :=
    contDiff_const.mul
      (Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).pow 2).neg.div_const 2))
  exact h1.add h2

private lemma unnormalizedSmoothApprox_bound (a b m : ℝ) (n : ℕ) (y : ℝ) :
    unnormalizedSmoothApprox a b m n y ≤
      (Real.exp ((max |a - 1 - m| |b + 1 - m|) ^ 2 / 2) + 1) *
        Real.exp (-(y - m) ^ 2 / 2) := by
  let R : ℝ := max |a - 1 - m| |b + 1 - m|
  have hcut : bumpCutoff a b n y ≤ Real.exp (R ^ 2 / 2) * Real.exp (-(y - m) ^ 2 / 2) := by
    by_cases hy : y ∈ Icc (a - 1) (b + 1)
    · have habs : |y - m| ≤ R := abs_le.mpr
        ⟨by have : -R ≤ -|a - 1 - m| := neg_le_neg (le_max_left _ _)
            linarith [hy.1, neg_abs_le (a - 1 - m)],
         by have : |b + 1 - m| ≤ R := le_max_right _ _
            linarith [hy.2, le_abs_self (b + 1 - m)]⟩
      have hsq : (y - m) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (y - m)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hexp : Real.exp (-R ^ 2 / 2) ≤ Real.exp (-(y - m) ^ 2 / 2) := by
        gcongr
      calc
        bumpCutoff a b n y ≤ 1 := bumpCutoff_le_one a b n y
        _ = Real.exp (R ^ 2 / 2) * Real.exp (-R ^ 2 / 2) := by
          rw [← Real.exp_add, show R ^ 2 / 2 + -R ^ 2 / 2 = 0 by ring, Real.exp_zero]
        _ ≤ Real.exp (R ^ 2 / 2) * Real.exp (-(y - m) ^ 2 / 2) := by gcongr
    · rw [bumpCutoff_eq_zero_of_notMem_Icc n hy]
      positivity
  have htail : ((n + 1 : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / 2) ≤ 1 * Real.exp (-(y - m) ^ 2 / 2) := by
    have hinv : ((n + 1 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    gcongr
  rw [unnormalizedSmoothApprox_eq_bumpCutoff]
  linarith

private lemma unnormalizedSmoothApprox_integrable (a b m : ℝ) (n : ℕ) :
    Integrable (unnormalizedSmoothApprox a b m n) volume := by
  refine ((integrable_gaussianKernel m).const_mul
    (Real.exp ((max |a - 1 - m| |b + 1 - m|) ^ 2 / 2) + 1)).mono'
    (unnormalizedSmoothApprox_contDiff a b m n (k := 0)).continuous.measurable.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (unnormalizedSmoothApprox_pos a b m n y)]
  exact unnormalizedSmoothApprox_bound a b m n y

private lemma sub_le_integral_unnormalizedSmoothApprox {a b : ℝ} (hab : a ≤ b) (m : ℝ)
    (n : ℕ) : b - a ≤ ∫ t, unnormalizedSmoothApprox a b m n t ∂volume := by
  have hint := unnormalizedSmoothApprox_integrable a b m n
  have h1 : ∀ t ∈ Icc a b, (1 : ℝ) ≤ unnormalizedSmoothApprox a b m n t := fun t ht ↦ by
    rw [unnormalizedSmoothApprox_eq_bumpCutoff, bumpCutoff_eq_one_of_mem_Icc n ht]
    have htail : 0 ≤ ((n + 1 : ℝ))⁻¹ * Real.exp (-(t - m) ^ 2 / 2) := by positivity
    linarith
  have hset : ∫ _ in Icc a b, (1 : ℝ) ∂volume ≤
      ∫ t in Icc a b, unnormalizedSmoothApprox a b m n t ∂volume :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint.integrableOn
      measurableSet_Icc h1
  have huniv : ∫ t in Icc a b, unnormalizedSmoothApprox a b m n t ∂volume ≤
      ∫ t, unnormalizedSmoothApprox a b m n t ∂volume :=
    setIntegral_le_integral hint (ae_of_all _ fun y ↦ (unnormalizedSmoothApprox_pos a b m n y).le)
  have hconst : ∫ _ in Icc a b, (1 : ℝ) ∂volume = b - a := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hab]
  linarith

private lemma integral_unnormalizedSmoothApprox_pos {a b : ℝ} (hab : a < b) (m : ℝ) (n : ℕ) :
    0 < ∫ t, unnormalizedSmoothApprox a b m n t ∂volume :=
  lt_of_lt_of_le (sub_pos.mpr hab) (sub_le_integral_unnormalizedSmoothApprox hab.le m n)

private lemma unnormalizedSmoothApprox_strictMonoOn {a b m : ℝ} (hm : m ∈ Icc a b) (n : ℕ) :
    StrictMonoOn (unnormalizedSmoothApprox a b m n) (Iic m) := by
  intro x _ y hy hxy
  have _hn : (0 : ℝ) ≤ n + 1 := by positivity
  have hbx : 1 ≤ (n + 1 : ℝ) * (b - x) + 1 := by nlinarith [mem_Iic.mp hy, hm.2]
  have hby : 1 ≤ (n + 1 : ℝ) * (b - y) + 1 := by nlinarith [mem_Iic.mp hy, hm.2]
  have hcut : bumpCutoff a b n x ≤ bumpCutoff a b n y := by
    simp only [bumpCutoff, Real.smoothTransition.one_of_one_le hbx,
      Real.smoothTransition.one_of_one_le hby, mul_one]
    exact Real.smoothTransition.monotone (by nlinarith)
  have hsq : (y - m) ^ 2 < (x - m) ^ 2 := by nlinarith [mem_Iic.mp hy]
  have htail : ((n + 1 : ℝ))⁻¹ * Real.exp (-(x - m) ^ 2 / 2) <
      ((n + 1 : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / 2) := by
    have _hinv : (0 : ℝ) < ((n + 1 : ℝ))⁻¹ := by positivity
    gcongr
  rw [unnormalizedSmoothApprox_eq_bumpCutoff, unnormalizedSmoothApprox_eq_bumpCutoff]
  linarith

private lemma unnormalizedSmoothApprox_strictAntiOn {a b m : ℝ} (hm : m ∈ Icc a b) (n : ℕ) :
    StrictAntiOn (unnormalizedSmoothApprox a b m n) (Ici m) := by
  intro x hx y _ hxy
  have _hn : (0 : ℝ) ≤ n + 1 := by positivity
  have hax : 1 ≤ (n + 1 : ℝ) * (x - a) + 1 := by nlinarith [mem_Ici.mp hx, hm.1]
  have hay : 1 ≤ (n + 1 : ℝ) * (y - a) + 1 := by nlinarith [mem_Ici.mp hx, hm.1]
  have hcut : bumpCutoff a b n y ≤ bumpCutoff a b n x := by
    simp only [bumpCutoff, Real.smoothTransition.one_of_one_le hax,
      Real.smoothTransition.one_of_one_le hay, one_mul]
    exact Real.smoothTransition.monotone (by nlinarith)
  have hsq : (x - m) ^ 2 < (y - m) ^ 2 := by nlinarith [mem_Ici.mp hx]
  have htail : ((n + 1 : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / 2) <
      ((n + 1 : ℝ))⁻¹ * Real.exp (-(x - m) ^ 2 / 2) := by
    have _hinv : (0 : ℝ) < ((n + 1 : ℝ))⁻¹ := by positivity
    gcongr
  rw [unnormalizedSmoothApprox_eq_bumpCutoff, unnormalizedSmoothApprox_eq_bumpCutoff]
  linarith

/-- For every `a, b, m : ℝ` and `n : ℕ`, `smoothUnimodalApprox a b m n` is smooth (`C^∞`). -/
theorem contDiff_smoothUnimodalApprox (a b m : ℝ) (n : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (smoothUnimodalApprox a b m n) :=
  (unnormalizedSmoothApprox_contDiff a b m n (k := k)).div_const _

/-- For `a < b`, `smoothUnimodalApprox a b m n` is strictly positive everywhere. -/
theorem pos_smoothUnimodalApprox {a b : ℝ} (hab : a < b) (m : ℝ) (n : ℕ) (y : ℝ) :
    0 < smoothUnimodalApprox a b m n y :=
  div_pos (unnormalizedSmoothApprox_pos a b m n y) (integral_unnormalizedSmoothApprox_pos hab m n)

/-- For `a < b`, `smoothUnimodalApprox a b m n` is a probability density with respect to Lebesgue
measure on `ℝ`. -/
theorem isProbDensity_smoothUnimodalApprox {a b : ℝ} (hab : a < b) (m : ℝ) (n : ℕ) :
    IsProbDensity volume (smoothUnimodalApprox a b m n) := by
  have hZ := integral_unnormalizedSmoothApprox_pos hab m n
  have hint := (unnormalizedSmoothApprox_integrable a b m n).div_const
    (∫ t, unnormalizedSmoothApprox a b m n t ∂volume)
  refine isProbDensity_iff.2 ⟨hint.aemeasurable,
    ae_of_all _ (fun y ↦ (pos_smoothUnimodalApprox hab m n y).le), hint, ?_⟩
  unfold smoothUnimodalApprox
  rw [integral_div]
  exact div_self hZ.ne'

/-- When `a < b` and `m ∈ [a, b]`, `smoothUnimodalApprox a b m n` is strictly increasing on
`(-∞, m]`. -/
theorem strictMonoOn_smoothUnimodalApprox {a b m : ℝ} (hab : a < b) (hm : m ∈ Icc a b) (n : ℕ) :
    StrictMonoOn (smoothUnimodalApprox a b m n) (Iic m) := by
  have hZ := integral_unnormalizedSmoothApprox_pos hab m n
  intro x hx y hy hxy
  exact div_lt_div_of_pos_right (unnormalizedSmoothApprox_strictMonoOn hm n hx hy hxy) hZ

/-- When `a < b` and `m ∈ [a, b]`, `smoothUnimodalApprox a b m n` is strictly decreasing on
`[m, +∞)`. -/
theorem strictAntiOn_smoothUnimodalApprox {a b m : ℝ} (hab : a < b) (hm : m ∈ Icc a b) (n : ℕ) :
    StrictAntiOn (smoothUnimodalApprox a b m n) (Ici m) := by
  have hZ := integral_unnormalizedSmoothApprox_pos hab m n
  intro x hx y hy hxy
  exact div_lt_div_of_pos_right (unnormalizedSmoothApprox_strictAntiOn hm n hx hy hxy) hZ

/-- When `a < b` and `m ∈ [a, b]`, `smoothUnimodalApprox a b m n` is strictly unimodal. -/
theorem isStrictlyUnimodal_smoothUnimodalApprox {a b m : ℝ} (hab : a < b) (hm : m ∈ Icc a b)
    (n : ℕ) : IsStrictlyUnimodal (smoothUnimodalApprox a b m n) :=
  isStrictlyUnimodal_of_strictMonoOn_strictAntiOn
    (strictMonoOn_smoothUnimodalApprox hab hm n) (strictAntiOn_smoothUnimodalApprox hab hm n)

/-- When `a < b` and `m ∈ [a, b]`, the unique local maximizer of `smoothUnimodalApprox a b m n`
is `m`. -/
@[simp]
theorem uniqueLocalMax_smoothUnimodalApprox {a b m : ℝ} (hab : a < b) (hm : m ∈ Icc a b)
    (n : ℕ) :
    uniqueLocalMax (smoothUnimodalApprox a b m n)
      (isStrictlyUnimodal_smoothUnimodalApprox hab hm n) = m := by
  refine (eq_uniqueLocalMax_of_isLocalMax
    (isStrictlyUnimodal_smoothUnimodalApprox hab hm n) ?_).symm
  refine Eventually.of_forall fun y ↦ ?_
  rcases le_total y m with hy | hy
  · exact (strictMonoOn_smoothUnimodalApprox hab hm n).monotoneOn hy (mem_Iic.mpr le_rfl) hy
  · exact (strictAntiOn_smoothUnimodalApprox hab hm n).antitoneOn (mem_Ici.mpr le_rfl) hy hy

/-- When `a < b` and `m ∈ [a, b]`, `modeSet (smoothUnimodalApprox a b m n) = {m}`. -/
@[simp]
theorem modeSet_smoothUnimodalApprox {a b m : ℝ} (hab : a < b) (hm : m ∈ Icc a b) (n : ℕ) :
    modeSet (smoothUnimodalApprox a b m n) = {m} := by
  rw [modeSet_eq_singleton_uniqueLocalMax (isProbDensity_smoothUnimodalApprox hab m n)
    (contDiff_smoothUnimodalApprox a b m n (k := 0)).continuous
    (isStrictlyUnimodal_smoothUnimodalApprox hab hm n),
    uniqueLocalMax_smoothUnimodalApprox hab hm n]

/-- Global Gaussian domination: for `a < b` and `m : ℝ`, there exists `C > 0` depending only on
`a, b, m` such that `smoothUnimodalApprox a b m n y ≤ C * gaussianPDFReal m 1 y` for all `n` and
all `y`. -/
theorem exists_bound_smoothUnimodalApprox_le_gaussian {a b : ℝ} (hab : a < b) (m : ℝ) :
    ∃ C > 0, ∀ (n : ℕ) (y : ℝ), smoothUnimodalApprox a b m n y ≤ C * gaussianPDFReal m 1 y := by
  let K : ℝ := Real.exp ((max |a - 1 - m| |b + 1 - m|) ^ 2 / 2) + 1
  let C : ℝ := K * √(2 * π * (1 : ℝ≥0)) / (b - a)
  have hK : 0 < K := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hC : 0 < C := div_pos (mul_pos hK (by positivity)) hba
  refine ⟨C, hC, fun n y ↦ ?_⟩
  have hZ : b - a ≤ ∫ t, unnormalizedSmoothApprox a b m n t ∂volume :=
    sub_le_integral_unnormalizedSmoothApprox hab.le m n
  have hnum := unnormalizedSmoothApprox_bound a b m n y
  rw [gaussianKernel_eq m y] at hnum
  have hnum_nn : 0 ≤ K * (√(2 * π * (1 : ℝ≥0)) * gaussianPDFReal m 1 y) :=
    mul_nonneg hK.le (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
  unfold smoothUnimodalApprox
  calc
    unnormalizedSmoothApprox a b m n y / ∫ t, unnormalizedSmoothApprox a b m n t ∂volume
      ≤ (K * (√(2 * π * (1 : ℝ≥0)) * gaussianPDFReal m 1 y)) / (b - a) :=
      div_le_div₀ hnum_nn hnum hba hZ
    _ = C * gaussianPDFReal m 1 y := by dsimp [C]; ring

private lemma tendsto_unnormalizedSmoothApprox {a b m : ℝ} (y : ℝ) :
    Tendsto (fun n : ℕ ↦ unnormalizedSmoothApprox a b m n y) atTop
      (𝓝 ((Icc a b).indicator (fun _ ↦ (1 : ℝ)) y)) := by
  have htail : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.exp (-(y - m) ^ 2 / 2))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hinv.mul tendsto_const_nhds
  by_cases hy : y ∈ Icc a b
  · rw [indicator_of_mem hy]
    have hcut : ∀ n : ℕ, bumpCutoff a b n y = 1 := fun n ↦ bumpCutoff_eq_one_of_mem_Icc n hy
    simp_rw [unnormalizedSmoothApprox_eq_bumpCutoff, hcut]
    simpa using tendsto_const_nhds.add htail
  · rw [indicator_of_notMem hy]
    have hcut_ev : ∀ᶠ n : ℕ in atTop, bumpCutoff a b n y = 0 := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with hlt | hgt
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (a - y))
        rw [eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        have hn_pos : (1 : ℝ) / (a - y) < n + 1 :=
          lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have harg : (n + 1 : ℝ) * (y - a) + 1 ≤ 0 := by
          have h1 : 1 < (n + 1 : ℝ) * (a - y) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn_pos
          linarith
        simp [bumpCutoff, Real.smoothTransition.zero_of_nonpos harg]
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - b))
        rw [eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        have hn_pos : (1 : ℝ) / (y - b) < n + 1 :=
          lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have harg : (n + 1 : ℝ) * (b - y) + 1 ≤ 0 := by
          have h1 : 1 < (n + 1 : ℝ) * (y - b) := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hn_pos
          linarith
        simp [bumpCutoff, Real.smoothTransition.zero_of_nonpos harg]
    have hcut : Tendsto (fun n : ℕ ↦ bumpCutoff a b n y) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hcut_ev.mono fun n hn ↦ hn.symm)
    simp_rw [unnormalizedSmoothApprox_eq_bumpCutoff]
    simpa using hcut.add htail

private lemma tendsto_integral_unnormalizedSmoothApprox {a b m : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ ↦ ∫ y, unnormalizedSmoothApprox a b m n y ∂volume) atTop (𝓝 (b - a)) := by
  let K : ℝ := Real.exp ((max |a - 1 - m| |b + 1 - m|) ^ 2 / 2) + 1
  have hlim : Tendsto (fun n : ℕ ↦ ∫ y, unnormalizedSmoothApprox a b m n y ∂volume) atTop
      (𝓝 (∫ y, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) y ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ K * Real.exp (-(y - m) ^ 2 / 2))
      (fun n ↦ (unnormalizedSmoothApprox_contDiff a b m n
        (k := 0)).continuous.measurable.aestronglyMeasurable)
      ((integrable_gaussianKernel m).const_mul K)
      (fun n ↦ ae_of_all _ fun y ↦ ?_)
      (ae_of_all _ fun y ↦ tendsto_unnormalizedSmoothApprox y)
    rw [Real.norm_eq_abs, abs_of_pos (unnormalizedSmoothApprox_pos a b m n y)]
    exact unnormalizedSmoothApprox_bound a b m n y
  have hint_ind : ∫ y, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) y ∂volume = b - a := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le hab.le]
  rwa [hint_ind] at hlim

/-- Pointwise limit: for `a < b`, `smoothUnimodalApprox a b m n y → (b - a)⁻¹ * 1_[a, b] y`
as `n → ∞` for every `y : ℝ`. -/
theorem tendsto_smoothUnimodalApprox {a b : ℝ} (hab : a < b) (m y : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothUnimodalApprox a b m n y) atTop
      (𝓝 ((b - a)⁻¹ * (Icc a b).indicator (fun _ ↦ (1 : ℝ)) y)) := by
  have hnum := tendsto_unnormalizedSmoothApprox (a := a) (b := b) (m := m) y
  have hden := tendsto_integral_unnormalizedSmoothApprox (a := a) (b := b) (m := m) hab
  have hdiv : Tendsto (fun n : ℕ ↦ smoothUnimodalApprox a b m n y)
      atTop (𝓝 ((Icc a b).indicator (fun _ ↦ (1 : ℝ)) y / (b - a))) :=
    hnum.div hden (sub_pos.mpr hab).ne'
  rw [div_eq_inv_mul] at hdiv
  exact hdiv

/-- Dominated limit theorem for smooth unimodal approximants: whenever `φ : ℝ → ℝ` is
measurable and `y ↦ φ y * gaussianPDFReal m 1 y` is integrable against Lebesgue measure, for any
`a < b` and `m : ℝ`,
`∫ y, φ y * smoothUnimodalApprox a b m n y ∂volume → (b - a)⁻¹ * ∫ y in a..b, φ y`. -/
theorem tendsto_integral_mul_smoothUnimodalApprox {a b m : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hmeas : Measurable φ) (hint : Integrable (fun y ↦ φ y * gaussianPDFReal m 1 y) volume) :
    Tendsto (fun n : ℕ ↦ ∫ y, φ y * smoothUnimodalApprox a b m n y ∂volume) atTop
      (𝓝 ((b - a)⁻¹ * ∫ y in a..b, φ y)) := by
  obtain ⟨C, _, hC⟩ := exists_bound_smoothUnimodalApprox_le_gaussian hab m
  have hmeas_seq : ∀ n : ℕ,
      AEStronglyMeasurable (fun y ↦ φ y * smoothUnimodalApprox a b m n y) volume := fun n ↦
    (hmeas.mul (contDiff_smoothUnimodalApprox a b m n
      (k := 0)).continuous.measurable).aestronglyMeasurable
  have hdom : Integrable (fun y ↦ C * ‖φ y * gaussianPDFReal m 1 y‖) volume := hint.norm.const_mul C
  have hbound : ∀ n : ℕ, ∀ᵐ y ∂volume,
      ‖φ y * smoothUnimodalApprox a b m n y‖ ≤ C * ‖φ y * gaussianPDFReal m 1 y‖ := fun n ↦
    ae_of_all _ fun y ↦ by
      have hpos : 0 ≤ smoothUnimodalApprox a b m n y := (pos_smoothUnimodalApprox hab m n y).le
      have hgnn : 0 ≤ gaussianPDFReal m 1 y := gaussianPDFReal_nonneg m 1 y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hgnn]
      calc
        |φ y| * smoothUnimodalApprox a b m n y
          ≤ |φ y| * (C * gaussianPDFReal m 1 y) :=
          mul_le_mul_of_nonneg_left (hC n y) (abs_nonneg _)
        _ = C * (|φ y| * gaussianPDFReal m 1 y) := by ring
  have hlim_pw : ∀ᵐ y ∂volume, Tendsto (fun n : ℕ ↦ φ y * smoothUnimodalApprox a b m n y) atTop
      (𝓝 ((b - a)⁻¹ * (Icc a b).indicator φ y)) :=
    ae_of_all _ fun y ↦ by
      have hpw := (tendsto_smoothUnimodalApprox hab m y).const_mul (φ y)
      convert hpw using 2
      by_cases hy : y ∈ Icc a b <;> simp [hy, mul_comm]
  have hdct := tendsto_integral_of_dominated_convergence _ hmeas_seq hdom hbound hlim_pw
  have hrhs : ∫ y, (b - a)⁻¹ * (Icc a b).indicator φ y ∂volume =
      (b - a)⁻¹ * ∫ y in a..b, φ y := by
    rw [integral_const_mul, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab.le]
  rwa [hrhs] at hdct

end SmoothApprox

end PaperLib.Statistics
