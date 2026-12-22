module

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.Persistence
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.PostHitDisintegration
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.SignChanges
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion

import PaperLib.Probability.Concentration.TusnadyDyadicCoupling
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-!
# Komlós–Major–Tusnády (KMT) Strong Brownian-Bridge Coupling for the Empirical Process

Formalizes Komlós–Major–Tusnády (1975, *Z. Wahrsch. Verw. Gebiete* 32, 111–131, Theorem 3): the
`O(log n / √n)` strong Brownian-bridge coupling of the uniform empirical process on `[0, 1]`
(proved under standard Lean axioms via Tusnády's dyadic binomial–normal quantile coupling),
together with
almost-sure, `L¹`, Kolmogorov–Smirnov, and continuous-CDF consequences, base-case witness theorems,
and hypothesis-sharpness counterexamples.

## Main declarations

* `uniformUnitMeasure`, `isProbabilityMeasure_uniformUnitMeasure`, `uniformUnitMeasure_real_Iic`:
  uniform probability measure on `[0, 1]` and its CDF.
* `uniformEmpiricalCdf`, `uniformEmpiricalBridge`, `kmtEmpiricalMaxDeviation`,
  `kmtEmpiricalMaxDeviation_eq_iSup_rat`, `aemeasurable_kmtEmpiricalMaxDeviation`,
  `kolmogorovSmirnovStat`, `abs_kolmogorovSmirnovStat_sub_le`, `empiricalBridge_cdf_transfer_le`:
  empirical process setup, countable rational reduction, measurability, and deterministic transfers.
* `komlos_major_tusnady_empirical_bridge`: KMT empirical-bridge strong coupling theorem.
* `kmt_empirical_bridge_ae_eventually_le_of_tail`, `kmt_empirical_bridge_ae_tendsto_zero_of_tail`,
  `kmt_empirical_bridge_integral_le_of_tail`: Borel–Cantelli and layer-cake transfers.
* `komlos_major_tusnady_empirical_bridge_ae_eventually_le`,
  `komlos_major_tusnady_empirical_bridge_ae_tendsto_zero`,
  `komlos_major_tusnady_empirical_bridge_integral_le`,
  `komlos_major_tusnady_kolmogorov_smirnov_coupling`,
  `komlos_major_tusnady_continuous_cdf_transfer`: KMT strong-coupling consequences.
* `ae_uniformEmpiricalBridge_zero`, `ae_uniformEmpiricalBridge_one`,
  `integral_uniformEmpiricalBridge`, `covariance_uniformEmpiricalBridge_eq_brownianBridge`,
  `kmtEmpiricalMaxDeviation_one_le_runningMax`, `kmt_empirical_bridge_one_step_coupling`:
  base-case witness theorems.
* `not_kmt_empirical_bridge_dirac_half`, `not_kmt_empirical_bridge_identical_copies`:
  hypothesis-sharpness counterexamples.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Uniform measure, empirical CDF, empirical bridge, and coupling deviations -/

section SetupAPI

/-- The uniform probability measure on the closed unit interval `[0, 1] ⊆ ℝ`. -/
noncomputable def uniformUnitMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Definitional unfolding of `uniformUnitMeasure`. -/
lemma uniformUnitMeasure_def : uniformUnitMeasure = volume.restrict (Icc (0 : ℝ) 1) := by rfl

/-- `uniformUnitMeasure` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure :=
  ⟨by rw [uniformUnitMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Exact CDF of `uniformUnitMeasure`: `uniformUnitMeasure.real (Iic t) = max 0 (min t 1)`. -/
theorem uniformUnitMeasure_real_Iic (t : ℝ) :
    uniformUnitMeasure.real (Iic t) = max 0 (min t 1) := by
  rw [measureReal_def, uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Iic,
    show Iic t ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) (min t 1) by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto,
    Real.volume_Icc, sub_zero]
  rcases le_total 0 (min t 1) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]

/-- For `t ∈ [0, 1]`, `uniformUnitMeasure.real (Iic t) = t`. -/
theorem uniformUnitMeasure_real_Iic_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    uniformUnitMeasure.real (Iic t) = t := by
  rw [uniformUnitMeasure_real_Iic, min_eq_left ht.2, max_eq_right ht.1]

/-- For `t < 0`, `uniformUnitMeasure.real (Iic t) = 0`. -/
theorem uniformUnitMeasure_real_Iic_of_lt_zero {t : ℝ} (ht : t < 0) :
    uniformUnitMeasure.real (Iic t) = 0 := by
  rw [uniformUnitMeasure_real_Iic, min_eq_left (ht.le.trans zero_le_one), max_eq_left ht.le]

/-- For `1 ≤ t`, `uniformUnitMeasure.real (Iic t) = 1`. -/
theorem uniformUnitMeasure_real_Iic_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    uniformUnitMeasure.real (Iic t) = 1 := by
  rw [uniformUnitMeasure_real_Iic, min_eq_right ht, max_eq_right zero_le_one]

private lemma ae_uniformUnit_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU : ∀ k, HasLaw (U k) uniformUnitMeasure P) :
    ∀ᵐ ω ∂P, ∀ k, U k ω ∈ Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun k ↦ by
  rw [ae_iff, (hU k).measure_eq (p := fun x : ℝ ↦ x ∉ Ioo (0 : ℝ) 1) measurableSet_Ioo.compl,
    show {x : ℝ | x ∉ Ioo (0 : ℝ) 1} = (Ioo (0 : ℝ) 1)ᶜ from rfl,
    uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ioo.compl]
  refine measure_mono_null (fun x ⟨hx_not, hx0, hx1⟩ ↦ ?_)
    ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)
  rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hx_not
  exact hx_not.imp (fun h ↦ le_antisymm h hx0) (fun h ↦ le_antisymm hx1 h)

variable {Ω : Type*}

/-- Empirical CDF `F_n(t, ω) = n⁻¹ ∑_{k < n} 1_{U_k(ω) ≤ t}` of the first `n` observations. -/
noncomputable def uniformEmpiricalCdf (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U k ω)

/-- Definitional unfolding of `uniformEmpiricalCdf`. -/
lemma uniformEmpiricalCdf_def (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    uniformEmpiricalCdf U n t ω =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U k ω) := by rfl

/-- For sample size `n = 0`, the empirical CDF vanishes identically. -/
@[simp, grind =] lemma uniformEmpiricalCdf_zero (U : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    uniformEmpiricalCdf U 0 t ω = 0 := by simp [uniformEmpiricalCdf_def]

/-- The empirical CDF is nonnegative everywhere. -/
lemma uniformEmpiricalCdf_nonneg (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    0 ≤ uniformEmpiricalCdf U n t ω := mul_nonneg (by positivity)
  (Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- The empirical CDF is bounded above by `1`. -/
lemma uniformEmpiricalCdf_le_one (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    uniformEmpiricalCdf U n t ω ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ ↦
      indicator_le_self' (fun _ _ ↦ zero_le_one) (U k ω)).trans_eq (by simp))
        (by positivity)).trans_eq (inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne')

private lemma abs_uniformEmpiricalCdf_sub_le_one (U : ℕ → Ω → ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ω : Ω) : |uniformEmpiricalCdf U n t ω - t| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [uniformEmpiricalCdf_nonneg U n t ω,
    uniformEmpiricalCdf_le_one U n t ω, ht.1, ht.2]

/-- For every `n` and `ω`, `t ↦ uniformEmpiricalCdf U n t ω` is nondecreasing. -/
lemma monotone_uniformEmpiricalCdf (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Monotone (fun t ↦ uniformEmpiricalCdf U n t ω) := fun _ _ hst ↦
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
    indicator_le_indicator_of_subset (Iic_subset_Iic.mpr hst) (fun _ ↦ zero_le_one) (U k ω))
    (by positivity)

/-- For every `n`, `t`, and `ω`, `s ↦ uniformEmpiricalCdf U n s ω` is right-continuous at `t`. -/
lemma continuousWithinAt_Ici_uniformEmpiricalCdf (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    ContinuousWithinAt (fun s ↦ uniformEmpiricalCdf U n s ω) (Ici t) t := by
  have hev_ind : ∀ k ∈ Finset.range n, ∀ᶠ s in 𝓝[≥] t,
      (Iic s).indicator (fun _ ↦ (1 : ℝ)) (U k ω) =
        (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U k ω) := fun k _ ↦ by
    rcases le_or_gt (U k ω) t with hle | hgt
    · filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
      rw [indicator_of_mem (mem_Iic.mpr (hle.trans hs)), indicator_of_mem (mem_Iic.mpr hle)]
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with s (hs : s < U k ω)
      rw [indicator_of_notMem (not_le.mpr hs), indicator_of_notMem (not_le.mpr hgt)]
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [(Finset.eventually_all (Finset.range n)).mpr hev_ind] with s hs
  simp only [uniformEmpiricalCdf_def]; congr 1; exact Finset.sum_congr rfl hs

/-- Measurability of `uniformEmpiricalCdf U n t` when every coordinate `U k` is measurable. -/
lemma measurable_uniformEmpiricalCdf [MeasurableSpace Ω] {U : ℕ → Ω → ℝ}
    (hU : ∀ k, Measurable (U k)) (n : ℕ) (t : ℝ) : Measurable (uniformEmpiricalCdf U n t) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range n) fun k _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (hU k))

private lemma aemeasurable_uniformEmpiricalCdf [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → ℝ}
    (hU : ∀ k, AEMeasurable (U k) P) (n : ℕ) (t : ℝ) :
    AEMeasurable (uniformEmpiricalCdf U n t) P := by
  rw [show uniformEmpiricalCdf U n t = (fun _ ↦ (n : ℝ)⁻¹) *
      ∑ k ∈ Finset.range n, fun ω ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U k ω) by
    ext ω; simp [uniformEmpiricalCdf_def, Finset.sum_apply]]
  exact aemeasurable_const.mul (Finset.aemeasurable_sum (Finset.range n) fun k _ ↦
    (measurable_const.indicator measurableSet_Iic).comp_aemeasurable (hU k))

/-- Uniform empirical bridge process `α_n(t, ω) = √n * (F_n(t, ω) - t)`. -/
noncomputable def uniformEmpiricalBridge (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (n : ℝ) * (uniformEmpiricalCdf U n t ω - t)

/-- Definitional unfolding of `uniformEmpiricalBridge`. -/
lemma uniformEmpiricalBridge_def (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    uniformEmpiricalBridge U n t ω =
      Real.sqrt (n : ℝ) * (uniformEmpiricalCdf U n t ω - t) := by rfl

/-- For sample size `n = 0`, the uniform empirical bridge vanishes identically. -/
@[simp, grind =] lemma uniformEmpiricalBridge_zero (U : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    uniformEmpiricalBridge U 0 t ω = 0 := by simp [uniformEmpiricalBridge_def]

/-- Measurability of `uniformEmpiricalBridge U n t` when every coordinate `U k` is measurable. -/
lemma measurable_uniformEmpiricalBridge [MeasurableSpace Ω] {U : ℕ → Ω → ℝ}
    (hU : ∀ k, Measurable (U k)) (n : ℕ) (t : ℝ) : Measurable (uniformEmpiricalBridge U n t) :=
  measurable_const.mul ((measurable_uniformEmpiricalCdf hU n t).sub measurable_const)

private lemma aemeasurable_uniformEmpiricalBridge [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU : ∀ k, AEMeasurable (U k) P) (n : ℕ) (t : ℝ) :
    AEMeasurable (uniformEmpiricalBridge U n t) P :=
  aemeasurable_const.mul ((aemeasurable_uniformEmpiricalCdf hU n t).sub aemeasurable_const)

/-- Uniform supremum deviation `sup_{t ∈ [0, 1]} |α_n(t, ω) - B(t, ω)|` between
`uniformEmpiricalBridge U n` and `B : ℝ≥0 → Ω → ℝ`. -/
noncomputable def kmtEmpiricalMaxDeviation (U : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  sSup ((fun t : Icc (0 : ℝ) 1 ↦ |uniformEmpiricalBridge U n t.val ω -
      B ⟨t.val, t.property.1⟩ ω|) '' univ)

/-- Definitional unfolding of `kmtEmpiricalMaxDeviation`. -/
lemma kmtEmpiricalMaxDeviation_def (U : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kmtEmpiricalMaxDeviation U B n ω =
      sSup ((fun t : Icc (0 : ℝ) 1 ↦
        |uniformEmpiricalBridge U n t.val ω - B ⟨t.val, t.property.1⟩ ω|) '' univ) := by rfl

/-- The empirical bridge supremum deviation `kmtEmpiricalMaxDeviation` is nonnegative. -/
lemma kmtEmpiricalMaxDeviation_nonneg (U : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ kmtEmpiricalMaxDeviation U B n ω := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

private lemma bddAbove_abs_bridge_Icc {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) :
    BddAbove ((fun t : Icc (0 : ℝ) 1 ↦ |B ⟨t.val, t.property.1⟩ ω|) '' univ) :=
  (isCompact_univ.image (continuous_abs.comp
    (hcont.comp (Continuous.nonnegMk continuous_subtypeVal _)))).bddAbove

private lemma bddAbove_kmtEmpiricalMaxDeviation_set (U : ℕ → Ω → ℝ) {B : ℝ≥0 → Ω → ℝ} (n : ℕ)
    {ω : Ω} (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) :
    BddAbove ((fun t : Icc (0 : ℝ) 1 ↦
      |uniformEmpiricalBridge U n t.val ω - B ⟨t.val, t.property.1⟩ ω|) '' univ) := by
  obtain ⟨M, hM⟩ := bddAbove_abs_bridge_Icc hcont
  refine ⟨Real.sqrt (n : ℝ) + M, fun _ ⟨t, _, ht⟩ ↦ ht ▸ (abs_sub _ _).trans (add_le_add ?_
    (hM ⟨t, mem_univ t, rfl⟩))⟩
  rw [uniformEmpiricalBridge_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (abs_uniformEmpiricalCdf_sub_le_one U n t.property ω)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- Pointwise domination: for a continuous path `B · ω` and every `t ∈ [0, 1]`,
`|uniformEmpiricalBridge U n t ω - B t ω| ≤ kmtEmpiricalMaxDeviation U B n ω`. -/
lemma abs_sub_le_kmtEmpiricalMaxDeviation (U : ℕ → Ω → ℝ) {B : ℝ≥0 → Ω → ℝ} (n : ℕ) {ω : Ω}
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |uniformEmpiricalBridge U n t ω - B ⟨t, ht.1⟩ ω| ≤ kmtEmpiricalMaxDeviation U B n ω :=
  le_csSup (bddAbove_kmtEmpiricalMaxDeviation_set U n hcont) ⟨⟨t, ht⟩, mem_univ _, rfl⟩

/-- Upper-bound characterization of `kmtEmpiricalMaxDeviation` on continuous paths `B · ω`. -/
lemma kmtEmpiricalMaxDeviation_le_iff (U : ℕ → Ω → ℝ) {B : ℝ≥0 → Ω → ℝ} (n : ℕ) {ω : Ω}
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) {r : ℝ} :
    kmtEmpiricalMaxDeviation U B n ω ≤ r ↔
      ∀ t : Icc (0 : ℝ) 1, |uniformEmpiricalBridge U n t.val ω - B ⟨t.val, t.property.1⟩ ω| ≤
          r := by
  rw [kmtEmpiricalMaxDeviation_def,
    csSup_le_iff (bddAbove_kmtEmpiricalMaxDeviation_set U n hcont)
      ⟨_, ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _, rfl⟩⟩]
  simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]

/-- **Countable rational supremum reduction**: for any continuous path `B · ω`, right-continuity
of `uniformEmpiricalCdf` implies that `kmtEmpiricalMaxDeviation U B n ω` equals the countable
supremum over rationals `q ∈ [0, 1]`. -/
theorem kmtEmpiricalMaxDeviation_eq_iSup_rat (U : ℕ → Ω → ℝ) {B : ℝ≥0 → Ω → ℝ} (n : ℕ) {ω : Ω}
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) :
    kmtEmpiricalMaxDeviation U B n ω =
      ⨆ q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1},
        |uniformEmpiricalBridge U n (q : ℝ) ω - B ⟨(q : ℝ), q.property.1⟩ ω| := by
  let Q := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}
  let g : Q → ℝ := fun q ↦ |uniformEmpiricalBridge U n (q : ℝ) ω - B ⟨(q : ℝ), q.property.1⟩ ω|
  have hQ_ne : Nonempty Q := ⟨⟨0, by norm_num⟩⟩
  have hg_bdd : BddAbove (range g) := ⟨kmtEmpiricalMaxDeviation U B n ω,
    fun _ ⟨q, hq⟩ ↦ hq ▸ abs_sub_le_kmtEmpiricalMaxDeviation U n hcont q.property⟩
  refine le_antisymm ((kmtEmpiricalMaxDeviation_le_iff U n hcont).mpr fun t ↦ ?_)
    (ciSup_le fun q ↦ abs_sub_le_kmtEmpiricalMaxDeviation U n hcont q.property)
  rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
  · simpa only [g, Rat.cast_one, ht1] using le_ciSup hg_bdd ⟨1, by norm_num⟩
  · let h : ℝ → ℝ := fun s ↦ |uniformEmpiricalBridge U n s ω - B (Real.toNNReal s) ω|
    have hh_cwa : ContinuousWithinAt h (Ici t.val) t.val :=
      continuous_abs.continuousAt.comp_continuousWithinAt <|
        (continuousWithinAt_const.mul ((continuousWithinAt_Ici_uniformEmpiricalCdf U n t.val ω).sub
          continuousWithinAt_id)).sub (hcont.comp continuous_real_toNNReal).continuousWithinAt
    have hnn : ∀ s (hs : 0 ≤ s), Real.toNNReal s = ⟨s, hs⟩ := fun s hs ↦
      NNReal.coe_injective (Real.coe_toNNReal s hs)
    rw [show |uniformEmpiricalBridge U n t.val ω - B ⟨t.val, t.property.1⟩ ω| = h t.val by
      simp only [h, hnn t.val t.property.1]]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hh_cwa ε hε)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_min ht1 (lt_add_of_pos_right t.val hδ))
    have hq_mem : (q : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨t.property.1.trans hq_gt.le, (hq_lt.trans_le (min_le_left _ _)).le⟩
    have hdist : |h (q : ℝ) - h t.val| < ε := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]
      linarith [hq_lt.trans_le (min_le_right _ _)], hq_gt.le⟩
    have hle_sup : h (q : ℝ) ≤ ⨆ r : Q, g r := by
      simpa only [h, g, hnn (q : ℝ) hq_mem.1] using le_ciSup hg_bdd ⟨q, hq_mem⟩
    linarith [(abs_lt.mp hdist).1]

/-- Almost-everywhere measurability of `kmtEmpiricalMaxDeviation U (brownianBridge 1 W) n`
under `IsBrownianReal W P` and `∀ k, AEMeasurable (U k) P`, via countable rational reduction. -/
theorem aemeasurable_kmtEmpiricalMaxDeviation [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hU : ∀ k, AEMeasurable (U k) P) (hW : IsBrownianReal W P) (n : ℕ) :
    AEMeasurable (kmtEmpiricalMaxDeviation U (brownianBridge 1 W) n) P := by
  let Q := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}
  let g : Q → Ω → ℝ := fun q ω ↦
    |uniformEmpiricalBridge U n (q : ℝ) ω - brownianBridge 1 W ⟨(q : ℝ), q.property.1⟩ ω|
  have hsup_meas : AEMeasurable (fun ω ↦ (⨆ q : Q, ENNReal.ofReal (g q ω)).toReal) P :=
    ENNReal.measurable_toReal.comp_aemeasurable <| AEMeasurable.iSup fun q ↦
      ENNReal.measurable_ofReal.comp_aemeasurable <| continuous_abs.measurable.comp_aemeasurable
        ((aemeasurable_uniformEmpiricalBridge hU n (q : ℝ)).sub
          (hasLaw_brownianBridge_of_le hW.toIsPreBrownianReal (zero_lt_one : (0 : ℝ≥0) < 1)
            (NNReal.coe_le_coe.mp
              (show ((⟨(q : ℝ), q.property.1⟩ : ℝ≥0) : ℝ) ≤
                  (1 : ℝ≥0) from q.property.2))).aemeasurable)
  refine hsup_meas.congr ?_
  filter_upwards [ae_continuous_brownianBridge hW 1] with ω hcont
  rw [kmtEmpiricalMaxDeviation_eq_iSup_rat U n hcont]
  have hQ_ne : Nonempty Q := ⟨⟨0, by norm_num⟩⟩
  have hg_bdd : BddAbove (range (fun q : Q ↦ g q ω)) :=
    ⟨kmtEmpiricalMaxDeviation U (brownianBridge 1 W) n ω, fun _ ⟨q, hq⟩ ↦
      hq ▸ abs_sub_le_kmtEmpiricalMaxDeviation U n hcont q.property⟩
  have htop : (⨆ q : Q, ENNReal.ofReal (g q ω)) ≤ ENNReal.ofReal (⨆ q : Q, g q ω) :=
    iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_ciSup hg_bdd q)
  refine le_antisymm ((ENNReal.toReal_mono ENNReal.ofReal_ne_top htop).trans_eq
    (ENNReal.toReal_ofReal (le_ciSup_of_le hg_bdd ⟨0, by norm_num⟩ (abs_nonneg _))))
    (ciSup_le fun q ↦ ?_)
  have hle := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htop)
    (le_iSup (fun r : Q ↦ ENNReal.ofReal (g r ω)) q)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hle

/-- Two-sided Kolmogorov–Smirnov statistic `D_n(ω) = sup_{t ∈ [0, 1]} |F_n(t, ω) - t|`. -/
noncomputable def kolmogorovSmirnovStat (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun t : Icc (0 : ℝ) 1 ↦ |uniformEmpiricalCdf U n t.val ω - t.val|) '' univ)

/-- Definitional unfolding of `kolmogorovSmirnovStat`. -/
lemma kolmogorovSmirnovStat_def (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kolmogorovSmirnovStat U n ω =
      sSup ((fun t : Icc (0 : ℝ) 1 ↦ |uniformEmpiricalCdf U n t.val ω - t.val|) '' univ) := by rfl

/-- The Kolmogorov–Smirnov statistic is nonnegative. -/
lemma kolmogorovSmirnovStat_nonneg (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ kolmogorovSmirnovStat U n ω :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- The Kolmogorov–Smirnov statistic is bounded above by `1`. -/
lemma kolmogorovSmirnovStat_le_one (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kolmogorovSmirnovStat U n ω ≤ 1 :=
  csSup_le ⟨_, ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _, rfl⟩⟩ fun _ ⟨t, _, ht⟩ ↦
    ht ▸ abs_uniformEmpiricalCdf_sub_le_one U n t.property ω

/-- **Deterministic Kolmogorov–Smirnov triangle-inequality coupling**: for `1 ≤ n` and any
continuous path `B · ω`, the distance between `kolmogorovSmirnovStat U n ω` and
`(√n)⁻¹ * sup_{t ∈ [0, 1]} |B(t, ω)|` is bounded by `kmtEmpiricalMaxDeviation U B n ω / √n`. -/
theorem abs_kolmogorovSmirnovStat_sub_le (U : ℕ → Ω → ℝ) {B : ℝ≥0 → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {ω : Ω} (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) :
    |kolmogorovSmirnovStat U n ω -
        (Real.sqrt (n : ℝ))⁻¹ *
          sSup ((fun t : Icc (0 : ℝ) 1 ↦ |B ⟨t.val, t.property.1⟩ ω|) '' univ)| ≤
      kmtEmpiricalMaxDeviation U B n ω / Real.sqrt (n : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let M : ℝ := sSup ((fun t : Icc (0 : ℝ) 1 ↦ |B ⟨t.val, t.property.1⟩ ω|) '' univ)
  let Δ : ℝ := kmtEmpiricalMaxDeviation U B n ω
  have hKS_bdd :
      BddAbove ((fun t : Icc (0 : ℝ) 1 ↦ |uniformEmpiricalCdf U n t.val ω - t.val|) '' univ) :=
    ⟨1, fun _ ⟨t, _, ht⟩ ↦ ht ▸ abs_uniformEmpiricalCdf_sub_le_one U n t.property ω⟩
  have hle1 : kolmogorovSmirnovStat U n ω ≤ (Real.sqrt (n : ℝ))⁻¹ * M + Δ / Real.sqrt (n : ℝ) := by
    refine csSup_le ⟨_, ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨t, -, rfl⟩; dsimp only
    have htri : |uniformEmpiricalBridge U n t.val ω| ≤ M + Δ := by
      linarith [abs_sub_le_kmtEmpiricalMaxDeviation U n hcont t.property,
        le_csSup (bddAbove_abs_bridge_Icc hcont) ⟨t, mem_univ _, rfl⟩,
        abs_sub_abs_le_abs_sub (uniformEmpiricalBridge U n t.val ω) (B ⟨t.val, t.property.1⟩ ω)]
    rw [show |uniformEmpiricalCdf U n t.val ω - t.val| =
        (Real.sqrt (n : ℝ))⁻¹ * |uniformEmpiricalBridge U n t.val ω| by
      rw [uniformEmpiricalBridge_def, abs_mul, abs_of_pos hsqrt_pos, ← mul_assoc,
        inv_mul_cancel₀ hsqrt_pos.ne', one_mul], div_eq_inv_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left htri (by positivity)
  have hle2 : (Real.sqrt (n : ℝ))⁻¹ * M ≤ kolmogorovSmirnovStat U n ω + Δ / Real.sqrt (n : ℝ) := by
    have hM_le : M ≤ Real.sqrt (n : ℝ) * kolmogorovSmirnovStat U n ω + Δ := by
      refine csSup_le ⟨_, ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _, rfl⟩⟩ ?_
      rintro _ ⟨t, -, rfl⟩; dsimp only
      have hbr : |uniformEmpiricalBridge U n t.val ω| ≤
          Real.sqrt (n : ℝ) * kolmogorovSmirnovStat U n ω := by
        rw [uniformEmpiricalBridge_def, abs_mul, abs_of_pos hsqrt_pos]
        exact mul_le_mul_of_nonneg_left (le_csSup hKS_bdd ⟨t, mem_univ _, rfl⟩) hsqrt_pos.le
      have htri := abs_sub_abs_le_abs_sub (B ⟨t.val, t.property.1⟩ ω)
          (uniformEmpiricalBridge U n t.val ω)
      rw [abs_sub_comm] at htri
      linarith [abs_sub_le_kmtEmpiricalMaxDeviation U n hcont t.property]
    have hmul := mul_le_mul_of_nonneg_left hM_le (show 0 ≤ (Real.sqrt (n : ℝ))⁻¹ by positivity)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul] at hmul
    rwa [div_eq_inv_mul]
  rw [abs_le]; constructor <;> linarith

/-- **Deterministic quantile-transfer bound**: for any `F : ℝ → ℝ` with values in `[0, 1]`,
any continuous path `B · ω`, and samples `X, U` satisfying `X k ω ≤ x ↔ U k ω ≤ F x` for all
`k < n` and `x : ℝ`, the empirical process of `X` coupled with `B ∘ F` is bounded pointwise by
`kmtEmpiricalMaxDeviation U B n ω`. -/
theorem empiricalBridge_cdf_transfer_le {F : ℝ → ℝ} (hF_range : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    {U X : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω))
    (hiff : ∀ k < n, ∀ x : ℝ, X k ω ≤ x ↔ U k ω ≤ F x) (x : ℝ) :
    |Real.sqrt (n : ℝ) * (uniformEmpiricalCdf X n x ω - F x) - B ⟨F x, (hF_range x).1⟩ ω| ≤
      kmtEmpiricalMaxDeviation U B n ω := by
  have hcdf : uniformEmpiricalCdf X n x ω = uniformEmpiricalCdf U n (F x) ω := by
    simp only [uniformEmpiricalCdf_def]; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp only [indicator, mem_Iic, hiff k (Finset.mem_range.mp hk) x]
  rw [hcdf, ← uniformEmpiricalBridge_def]
  exact abs_sub_le_kmtEmpiricalMaxDeviation U n hcont (hF_range x)

end SetupAPI

/-! ### KMT empirical-bridge theorem, transfers, and corollaries -/

section MainTheoremAndCorollaries

private lemma measureReal_le_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} {Q : Ω → Prop}
    (hQ : ∀ᵐ ω ∂P, Q ω) (himp : ∀ ω, ω ∈ A → Q ω → ω ∈ B) : P.real A ≤ P.real B := by
  have hsub : A ⊆ B ∪ {ω | ¬ Q ω} := fun ω hA ↦ (em (Q ω)).imp (himp ω hA) id
  exact ((measureReal_mono (μ := P) hsub).trans (measureReal_union_le B {ω | ¬ Q ω})).trans_eq
    (by simp only [measureReal_def, ae_iff.mp hQ, ENNReal.toReal_zero, add_zero])

private lemma tendsto_mul_log_div_sqrt (a : ℝ) :
    Tendsto (fun n : ℕ ↦ a * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
  simpa only [mul_zero, mul_div_assoc] using hnat.const_mul a

/-- **Komlós–Major–Tusnády (KMT) empirical-bridge strong coupling theorem**
(Komlós–Major–Tusnády 1975, *Z. Wahrsch. Verw. Gebiete* 32, 111–131). There exist universal
positive constants `C, K, lam` and a probability space carrying an i.i.d. uniform `[0, 1]`
sequence `U` and a sequence of standard real Brownian motions `W` such that for all `n ≥ 1` and
`x ≥ 0`, the uniform deviation `kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n` exceeds
`(C * Real.log n + x) / Real.sqrt n` with probability at most `K * Real.exp (-lam * x)`. -/
theorem komlos_major_tusnady_empirical_bridge :
    ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ),
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (U : ℕ → Ω → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ),
        iIndepFun U P ∧
        (∀ k, HasLaw (U k) uniformUnitMeasure P) ∧
        (∀ n, IsBrownianReal (W n) P) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
              kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω} ≤
            K * Real.exp (-lam * x) := by
  obtain ⟨C, hC, K, hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, htail⟩ :=
    tusnady_empirical_bridge_coupling
  refine ⟨C, hC, K, hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep,
    fun k ↦ by simpa only [uniformUnitMeasure_def] using hU_law k, hW, fun n hn x hx ↦ ?_⟩
  refine (measureReal_le_of_ae_imp (ae_continuous_brownianBridge (hW n) 1)
    fun ω hω hcont ↦ ?_).trans (htail n hn x hx)
  rw [Set.mem_ofPred_eq, kmtEmpiricalMaxDeviation_eq_iSup_rat U n hcont] at hω
  simpa only [Set.mem_ofPred_eq, uniformEmpiricalBridge_def, uniformEmpiricalCdf_def] using hω

/-- **standard Lean axioms Borel–Cantelli transfer**: any coupling `(U, B)` satisfying the KMT
empirical-bridge
tail bound with `K ≥ 0`, `lam > 0` satisfies
`kmtEmpiricalMaxDeviation U (B n) n ω ≤ (C + 2 / lam) * Real.log n / Real.sqrt n` eventually a.s. -/
theorem kmt_empirical_bridge_ae_eventually_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    {C K lam : ℝ} (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
          kmtEmpiricalMaxDeviation U (B n) n ω} ≤
        K * Real.exp (-lam * x)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      kmtEmpiricalMaxDeviation U (B n) n ω ≤
        (C + 2 / lam) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
  let A : ℕ → Set Ω := fun n ↦
    {ω | (C + 2 / lam) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) <
      kmtEmpiricalMaxDeviation U (B n) n ω}
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 1 else K * (1 / ((n : ℝ) ^ 2))
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    exact (((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left K).comp_injective
      Nat.succ_injective).congr fun n ↦ by simp [g]
  have hle_enn : ∀ n, P (A n) ≤ ENNReal.ofReal (g n) := fun n ↦ by
    by_cases hn0 : n = 0
    · subst hn0; simpa [g] using prob_le_one (μ := P) (s := A 0)
    · have hn : 1 ≤ n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 := htail n hn ((2 / lam) * Real.log (n : ℝ))
        (mul_nonneg (by positivity) (Real.log_nonneg (Nat.one_le_cast.mpr hn)))
      have hexp : Real.exp (-lam * ((2 / lam) * Real.log (n : ℝ))) = 1 / ((n : ℝ) ^ 2) := by
        rw [show -lam * ((2 / lam) * Real.log (n : ℝ)) = (-2 : ℝ) * Real.log (n : ℝ) by
          field_simp [hlam.ne'], mul_comm, Real.exp_mul, Real.exp_log hnpos]
        norm_cast; simp [zpow_neg, one_div]
      rw [hexp] at h1
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (A n)), ← measureReal_def,
        show A n = {ω | (C * Real.log (n : ℝ) + (2 / lam) * Real.log (n : ℝ)) /
          Real.sqrt (n : ℝ) < kmtEmpiricalMaxDeviation U (B n) n ω} by
            ext ω; simp only [A, mem_ofPred_eq, add_mul],
        show g n = K * (1 / ((n : ℝ) ^ 2)) from ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
      exact ENNReal.ofReal_le_ofReal h1
  have htsum_ne_top : ∑' n, P (A n) ≠ ∞ := ne_top_of_le_ne_top (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by dsimp only [g]; split_ifs <;> positivity)
      hg_sum]; exact ENNReal.ofReal_ne_top) (tsum_le_tsum hle_enn)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_limsup_atTop_eq_zero htsum_ne_top)
  rw [limsup_eq_iInf_iSup_of_nat]
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
  intro N; by_contra hnone; push Not at hnone
  exact hω (eventually_atTop.mpr ⟨N, fun n hn ↦ not_lt.mp (hnone n hn)⟩)

/-- **standard Lean axioms Donsker-scale transfer**: any coupling `(U, B)` satisfying the KMT
empirical-bridge
tail bound satisfies `kmtEmpiricalMaxDeviation U (B n) n ω → 0` almost surely. -/
theorem kmt_empirical_bridge_ae_tendsto_zero_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    {C K lam : ℝ} (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
          kmtEmpiricalMaxDeviation U (B n) n ω} ≤
        K * Real.exp (-lam * x)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kmtEmpiricalMaxDeviation U (B n) n ω) atTop (𝓝 0) := by
  filter_upwards [kmt_empirical_bridge_ae_eventually_le_of_tail hK hlam htail] with ω hω
  exact squeeze_zero' (Eventually.of_forall fun n ↦ kmtEmpiricalMaxDeviation_nonneg U (B n) n ω)
    hω (tendsto_mul_log_div_sqrt (C + 2 / lam))

private lemma integrable_and_integral_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_meas : AEMeasurable f P)
    {a K lam : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | a + x < f ω} ≤ K * Real.exp (-lam * x)) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ a + K / lam := by
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) a, P {ω | t < f ω} ≤ ENNReal.ofReal a :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_eq
      (by simp [Real.volume_Ioc])
  have hpart2 : ∫⁻ t in Ioi a, P {ω | t < f ω} ≤ ENNReal.ofReal (K / lam) := by
    have hmap : Measure.map (fun x : ℝ ↦ a + x) (volume.restrict (Ioi (0 : ℝ))) =
        volume.restrict (Ioi a) := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.map_apply (measurable_const_add a) hs,
        Measure.restrict_apply ((measurable_const_add a) hs),
        show (fun x : ℝ ↦ a + x) ⁻¹' s ∩ Ioi 0 = (fun x : ℝ ↦ a + x) ⁻¹' (s ∩ Ioi a) by
          ext x; simp,
        (measurePreserving_add_left volume a).measure_preimage
          (hs.inter measurableSet_Ioi).nullMeasurableSet]
    rw [← hmap, lintegral_map (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦
      lt_of_le_of_lt hst h) (measurable_const_add a)]
    have hle : ∫⁻ x in Ioi (0 : ℝ), P {ω | a + x < f ω} ≤
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K * Real.exp (-lam * x)) :=
      setLIntegral_mono' measurableSet_Ioi fun x hx ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal (htail x (le_of_lt hx))
    refine hle.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul K)
      (Eventually.of_forall fun _ ↦ by positivity),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
    congr 1; simp [div_eq_mul_inv]
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal (a + K / lam) := by
    rw [lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hf_nn) hf_meas,
      ← Ioc_union_Ioi_eq_Ioi ha, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      ENNReal.ofReal_add ha (by positivity)]
    exact add_le_add hpart1 hpart2
  have hint : Integrable f P := ⟨hf_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, show (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) from
      funext fun ω ↦ Real.eNorm_eq_ofReal (hf_nn ω)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **standard Lean axioms `L¹` layer-cake transfer**: any coupling `(U, W)` satisfying the KMT
empirical-bridge tail bound satisfies `Integrable (kmtEmpiricalMaxDeviation ...)` and
`∫ kmtEmpiricalMaxDeviation ... ≤ (C * Real.log n + K / lam) / √n` for every `n ≥ 1`. -/
theorem kmt_empirical_bridge_integral_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hU : ∀ k, AEMeasurable (U k) P) (hW : ∀ n, IsBrownianReal (W n) P)
    {C K lam : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
          kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω} ≤
        K * Real.exp (-lam * x)) :
    ∀ n : ℕ, 1 ≤ n →
      Integrable (kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n) P ∧
        ∫ ω, kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω ∂P ≤
          (C * Real.log (n : ℝ) + K / lam) / Real.sqrt (n : ℝ) := fun n hn ↦ by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hres := integrable_and_integral_le_of_exp_tail
    (kmtEmpiricalMaxDeviation_nonneg U (brownianBridge 1 (W n)) n)
    (aemeasurable_kmtEmpiricalMaxDeviation hU (hW n) n)
    (div_nonneg (mul_nonneg hC (Real.log_nonneg (Nat.one_le_cast.mpr hn))) hsqrt_pos.le)
    hK (mul_pos hlam hsqrt_pos) (fun y hy ↦ by
      rw [show {ω | C * Real.log (n : ℝ) / Real.sqrt (n : ℝ) + y <
            kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω} =
          {ω | (C * Real.log (n : ℝ) + Real.sqrt (n : ℝ) * y) / Real.sqrt (n : ℝ) <
            kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω} by
          ext ω; simp only [mem_ofPred_eq, add_div, mul_div_cancel_left₀ _ hsqrt_pos.ne'],
        show -(lam * Real.sqrt (n : ℝ)) * y = -lam * (Real.sqrt (n : ℝ) * y) by ring]
      exact htail n hn (Real.sqrt (n : ℝ) * y) (mul_nonneg hsqrt_pos.le hy))
  exact ⟨hres.1, hres.2.trans_eq (by rw [add_div, div_div])⟩

/-- **Almost-sure `O(log n / √n)` empirical-bridge strong coupling.** -/
theorem komlos_major_tusnady_empirical_bridge_ae_eventually_le :
    ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ),
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (U : ℕ → Ω → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ),
        iIndepFun U P ∧ (∀ k, HasLaw (U k) uniformUnitMeasure P) ∧
        (∀ n, IsBrownianReal (W n) P) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
              kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω} ≤
            K * Real.exp (-lam * x)) ∧
        ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
          kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω ≤
            (C + 2 / lam) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
  obtain ⟨C, hC, K, hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, hkmt⟩ :=
    komlos_major_tusnady_empirical_bridge
  exact ⟨C, hC, K, hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, hkmt,
    kmt_empirical_bridge_ae_eventually_le_of_tail hK.le hlam hkmt⟩

/-- **Donsker-scale almost-sure empirical invariance.** -/
theorem komlos_major_tusnady_empirical_bridge_ae_tendsto_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : ℕ → Ω → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ),
      iIndepFun U P ∧ (∀ k, HasLaw (U k) uniformUnitMeasure P) ∧
      (∀ n, IsBrownianReal (W n) P) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω) atTop (𝓝 0) := by
  obtain ⟨_, _, K, hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, hkmt⟩ :=
    komlos_major_tusnady_empirical_bridge
  exact ⟨Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW,
    kmt_empirical_bridge_ae_tendsto_zero_of_tail hK.le hlam hkmt⟩

/-- **`L¹` expected empirical-bridge deviation bound.** -/
theorem komlos_major_tusnady_empirical_bridge_integral_le :
    ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ),
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (U : ℕ → Ω → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ),
        iIndepFun U P ∧ (∀ k, HasLaw (U k) uniformUnitMeasure P) ∧
        (∀ n, IsBrownianReal (W n) P) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
              kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω} ≤
            K * Real.exp (-lam * x)) ∧
        ∀ n : ℕ, 1 ≤ n →
          Integrable (kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n) P ∧
            ∫ ω, kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω ∂P ≤
              (C * Real.log (n : ℝ) + K / lam) / Real.sqrt (n : ℝ) := by
  obtain ⟨C, hC, K, hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, hkmt⟩ :=
    komlos_major_tusnady_empirical_bridge
  exact ⟨C, hC, K, hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, hkmt,
    kmt_empirical_bridge_integral_le_of_tail (fun k ↦ (hU_law k).aemeasurable) hW
      hC.le hK.le hlam hkmt⟩

/-- **Kolmogorov–Smirnov strong coupling at rate `O(log n / n)`.**
Couples `kolmogorovSmirnovStat U n` with `(√n)⁻¹ * sup_{t ∈ [0, 1]} |brownianBridge 1 (W n) t|`,
yielding both the exponential tail bound at scale `(C * log n + x) / n` and the a.s. rate
`(C + 2 / lam) * log n / n`. -/
theorem komlos_major_tusnady_kolmogorov_smirnov_coupling :
    ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ),
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (U : ℕ → Ω → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ),
        iIndepFun U P ∧ (∀ k, HasLaw (U k) uniformUnitMeasure P) ∧
        (∀ n, IsBrownianReal (W n) P) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | (C * Real.log (n : ℝ) + x) / (n : ℝ) <
              |kolmogorovSmirnovStat U n ω -
                (Real.sqrt (n : ℝ))⁻¹ *
                  sSup ((fun t : Icc (0 : ℝ) 1 ↦
                    |brownianBridge 1 (W n) ⟨t.val, t.property.1⟩ ω|) '' univ)|} ≤
            K * Real.exp (-lam * x)) ∧
        ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
          |kolmogorovSmirnovStat U n ω -
              (Real.sqrt (n : ℝ))⁻¹ *
                sSup ((fun t : Icc (0 : ℝ) 1 ↦
                  |brownianBridge 1 (W n) ⟨t.val, t.property.1⟩ ω|) '' univ)| ≤
            (C + 2 / lam) * Real.log (n : ℝ) / (n : ℝ) := by
  obtain ⟨C, hC, K, hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, hkmt⟩ :=
    komlos_major_tusnady_empirical_bridge
  refine ⟨C, hC, K, hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, ?_, ?_⟩
  · intro n hn x hx
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    refine (measureReal_le_of_ae_imp (ae_continuous_brownianBridge (hW n) 1)
      fun ω hω hcont ↦ ?_).trans (hkmt n hn x hx)
    have hlt := lt_of_lt_of_le hω (abs_kolmogorovSmirnovStat_sub_le U hn hcont)
    rw [show (C * Real.log (n : ℝ) + x) / (n : ℝ) =
      ((C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) by
        rw [div_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]] at hlt
    exact (div_lt_div_iff_of_pos_right hsqrt_pos).mp hlt
  · filter_upwards [kmt_empirical_bridge_ae_eventually_le_of_tail hK.le hlam hkmt,
      ae_all_iff.mpr fun n ↦ ae_continuous_brownianBridge (hW n) 1] with ω hω hcont
    filter_upwards [hω, eventually_ge_atTop 1] with n hn_le hn1
    exact ((abs_kolmogorovSmirnovStat_sub_le U hn1 (hcont n)).trans
      (div_le_div_of_nonneg_right hn_le (Real.sqrt_nonneg _))).trans_eq
      (by rw [div_div, Real.mul_self_sqrt (Nat.cast_nonneg n)])

/-- **Continuous-CDF KMT empirical-bridge transfer via the quantile transform.**
For any continuous nondecreasing CDF `F : ℝ → ℝ` with `Tendsto F atBot (𝓝 0)` and
`Tendsto F atTop (𝓝 1)`, constructs i.i.d. `X` with CDF `F` and `X k ω ≤ x ↔ U k ω ≤ F x` a.s.,
transferring the uniform KMT empirical-bridge bound to `brownianBridge 1 (W n) ∘ F`. -/
theorem komlos_major_tusnady_continuous_cdf_transfer
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_mono : Monotone F)
    (hF_bot : Tendsto F atBot (𝓝 0)) (hF_top : Tendsto F atTop (𝓝 1)) :
    ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ),
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (U X : ℕ → Ω → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k x, P.real {ω | X k ω ≤ x} = F x) ∧
        (∀ n, IsBrownianReal (W n) P) ∧
        (∀ᵐ ω ∂P, ∀ k x, X k ω ≤ x ↔ U k ω ≤ F x) ∧
        (∀ᵐ ω ∂P, ∀ (n : ℕ) (x : ℝ),
          |Real.sqrt (n : ℝ) * (uniformEmpiricalCdf X n x ω - F x) -
              brownianBridge 1 (W n) (Real.toNNReal (F x)) ω| ≤
            kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
              sSup ((fun y : ℝ ↦
                |Real.sqrt (n : ℝ) * (uniformEmpiricalCdf X n y ω - F y) -
                  brownianBridge 1 (W n) (Real.toNNReal (F y)) ω|) '' univ)} ≤
            K * Real.exp (-lam * x) := by
  have hF_range : ∀ x : ℝ, F x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_of_tendsto hF_bot ((eventually_le_atBot x).mono fun _ hy ↦ hF_mono hy),
      ge_of_tendsto hF_top ((eventually_ge_atTop x).mono fun _ hy ↦ hF_mono hy)⟩
  let q : ℝ → ℝ := fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then sInf {y : ℝ | u ≤ F y} else 0
  have hq_iff : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, q u ≤ x ↔ u ≤ F x := fun u hu x ↦ by
    rw [show q u = sInf {y : ℝ | u ≤ F y} from ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    have hne : {y : ℝ | u ≤ F y}.Nonempty :=
      let ⟨y, hy⟩ := (hF_top.eventually (lt_mem_nhds hu.2)).exists; ⟨y, hy.le⟩
    have hbdd : BddBelow {y : ℝ | u ≤ F y} := by
      obtain ⟨a, ha⟩ := (hF_bot.eventually (gt_mem_nhds hu.1)).exists
      refine ⟨a, fun y hy ↦ ?_⟩; by_contra hlt
      exact absurd (lt_of_le_of_lt hy
        (lt_of_le_of_lt (hF_mono (not_le.mp hlt).le) ha)) (lt_irrefl u)
    exact ⟨fun hle ↦ ((isClosed_le continuous_const hF_cont).csInf_mem hne hbdd).trans
      (hF_mono hle), fun hle ↦ csInf_le hbdd hle⟩
  have hq_meas : Measurable q := measurable_of_Iic fun x ↦ by
    rw [show q ⁻¹' Iic x =
        (Ioo (0 : ℝ) 1 ∩ Iic (F x)) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ if 0 ≤ x then univ else ∅) by
      ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simp [hu, hq_iff u hu x]
      · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, hu, false_and,
          not_false_eq_true, true_and, false_or]
        rw [show q u = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hu]
        split_ifs with hx <;> simp [hx]]
    exact (measurableSet_Ioo.inter measurableSet_Iic).union
      (measurableSet_Ioo.compl.inter (by split_ifs <;> simp))
  obtain ⟨C, hC, K, hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, hkmt⟩ :=
    komlos_major_tusnady_empirical_bridge
  let X : ℕ → Ω → ℝ := fun k ω ↦ q (U k ω)
  have hU_Ioo := ae_uniformUnit_Ioo hU_law
  have hpt : ∀ (n : ℕ) {ω : Ω}, (∀ k, U k ω ∈ Ioo (0 : ℝ) 1) →
      Continuous (fun t ↦ brownianBridge 1 (W n) t ω) → ∀ x : ℝ,
        |Real.sqrt (n : ℝ) * (uniformEmpiricalCdf X n x ω - F x) -
            brownianBridge 1 (W n) (Real.toNNReal (F x)) ω| ≤
          kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω := fun n {ω} hUω hcont x ↦ by
    rw [show Real.toNNReal (F x) = ⟨F x, (hF_range x).1⟩ from
      NNReal.coe_injective (Real.coe_toNNReal _ (hF_range x).1)]
    exact empiricalBridge_cdf_transfer_le hF_range hcont (fun k _ y ↦ hq_iff (U k ω) (hUω k) y) x
  refine ⟨C, hC, K, hK, lam, hlam, Ω, mΩ, P, hP, U, X, W,
    hU_indep.comp (fun _ ↦ q) fun _ ↦ hq_meas, fun k x ↦ ?_, hW,
    hU_Ioo.mono fun ω hω k x ↦ hq_iff (U k ω) (hω k) x,
    (hU_Ioo.and (ae_all_iff.mpr fun n ↦ ae_continuous_brownianBridge (hW n) 1)).mono
      fun ω ⟨hUω, hcont⟩ n x ↦ hpt n hUω (hcont n) x, fun n hn x hx ↦ ?_⟩
  · have hae_set : {ω | X k ω ≤ x} =ᵐ[P] {ω | U k ω ≤ F x} :=
      hU_Ioo.mono fun ω hω ↦ hq_iff (U k ω) (hω k) x
    rw [measureReal_congr hae_set,
      (hU_law k).measureReal_eq (p := fun u ↦ u ≤ F x) measurableSet_Iic]
    exact uniformUnitMeasure_real_Iic_of_mem (hF_range x)
  · refine (measureReal_le_of_ae_imp (hU_Ioo.and (ae_continuous_brownianBridge (hW n) 1))
      fun ω hω ⟨hUω, hcont⟩ ↦ ?_).trans (hkmt n hn x hx)
    change (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) < _ at hω
    exact lt_of_lt_of_le hω (csSup_le ⟨_, ⟨0, mem_univ _, rfl⟩⟩ fun _ ⟨y, _, hy⟩ ↦
      hy ▸ hpt n hUω hcont y)

end MainTheoremAndCorollaries

/-! ### Base-case (under standard Lean axioms) witness theorems -/

section BaseCaseWitnesses

/-- **Base Case 1a (under standard Lean axioms)**: for uniform `[0, 1]` variables `U`, the
empirical bridge vanishes
almost surely at `t = 0`. -/
theorem ae_uniformEmpiricalBridge_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU_law : ∀ k, HasLaw (U k) uniformUnitMeasure P) (n : ℕ) :
    ∀ᵐ ω ∂P, uniformEmpiricalBridge U n 0 ω = 0 := by
  filter_upwards [ae_uniformUnit_Ioo hU_law] with ω hω
  simp only [uniformEmpiricalBridge_def, uniformEmpiricalCdf_def, sub_zero]
  rw [Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (not_le.mpr (hω k).1) _, mul_zero, mul_zero]

/-- **Base Case 1b (under standard Lean axioms)**: for uniform `[0, 1]` variables `U`, the
empirical bridge vanishes
almost surely at `t = 1`. -/
theorem ae_uniformEmpiricalBridge_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU_law : ∀ k, HasLaw (U k) uniformUnitMeasure P) (n : ℕ) :
    ∀ᵐ ω ∂P, uniformEmpiricalBridge U n 1 ω = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Eventually.of_forall fun ω ↦ uniformEmpiricalBridge_zero U 1 ω
  · filter_upwards [ae_uniformUnit_Ioo hU_law] with ω hω
    simp only [uniformEmpiricalBridge_def, uniformEmpiricalCdf_def]
    rw [Finset.sum_congr rfl fun k _ ↦ indicator_of_mem (mem_Iic.mpr (hω k).2.le) _,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', sub_self, mul_zero]

private lemma integrable_indicator_Iic_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (t : ℝ) :
    Integrable (fun ω ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X ω)) P :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      exact indicator_le_self' (fun _ _ ↦ zero_le_one) _)

private lemma integral_indicator_Iic_uniformUnit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X uniformUnitMeasure P)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ ω, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X ω) ∂P = t := by
  rw [show (fun ω ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X ω)) =
      (Iic t).indicator (fun _ ↦ (1 : ℝ)) ∘ X from rfl,
    hX.integral_comp (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable,
    integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
    uniformUnitMeasure_real_Iic_of_mem ht]

/-- **Base Case 1c (under standard Lean axioms)**: for uniform `[0, 1]` variables `U` and every `t
∈ [0, 1]`,
`uniformEmpiricalBridge U n t` has exact expectation `0`. -/
theorem integral_uniformEmpiricalBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (hU_law : ∀ k, HasLaw (U k) uniformUnitMeasure P)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ ω, uniformEmpiricalBridge U n t ω ∂P = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [uniformEmpiricalBridge_zero]
  · have hint_k : ∀ k ∈ Finset.range n,
        Integrable (fun ω ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U k ω)) P :=
      fun k _ ↦ integrable_indicator_Iic_comp (hU_law k).aemeasurable t
    rw [show uniformEmpiricalBridge U n t = fun ω ↦ Real.sqrt (n : ℝ) * (((n : ℝ)⁻¹ *
          ∑ k ∈ Finset.range n, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U k ω)) - t) from rfl,
      integral_const_mul, integral_sub ((integrable_finsetSum _ hint_k).const_mul _)
        (integrable_const t), integral_const_mul, integral_finsetSum _ hint_k, integral_const,
      probReal_univ, one_smul]
    simp_rw [integral_indicator_Iic_uniformUnit (hU_law _) ht]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul, sub_self, mul_zero]

/-- **Base Case 1d (under standard Lean axioms)**: for i.i.d. uniform `[0, 1]` variables `U`,
every `n ≥ 1`, and
`s, t ∈ [0, 1]`, the uniform empirical bridge has the exact Brownian-bridge covariance kernel
`min s t - s * t`. -/
theorem covariance_uniformEmpiricalBridge_eq_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) uniformUnitMeasure P)
    {n : ℕ} (hn : 1 ≤ n) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    covariance (uniformEmpiricalBridge U n s) (uniformEmpiricalBridge U n t) P =
      min s t - s * t := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  let Z : ℕ → ℝ → Ω → ℝ := fun k u ω ↦ (Iic u).indicator (fun _ ↦ (1 : ℝ)) (U k ω) - u
  have hZ_int : ∀ k u, Integrable (Z k u) P := fun k u ↦
    (integrable_indicator_Iic_comp (hU_law k).aemeasurable u).sub (integrable_const u)
  have hZ_mean : ∀ k {u}, u ∈ Icc (0 : ℝ) 1 → ∫ ω, Z k u ω ∂P = 0 := fun k {u} hu ↦ by
    rw [show Z k u = fun ω ↦ (Iic u).indicator (fun _ ↦ (1 : ℝ)) (U k ω) - u from rfl,
      integral_sub (integrable_indicator_Iic_comp (hU_law k).aemeasurable u) (integrable_const u),
      integral_indicator_Iic_uniformUnit (hU_law k) hu, integral_const, probReal_univ, one_smul,
      sub_self]
  have hZ_prod_int : ∀ j k, Integrable (fun ω ↦ Z j s ω * Z k t ω) P := fun j k ↦
    (integrable_const (1 : ℝ)).mono'
      ((hZ_int j s).aestronglyMeasurable.mul (hZ_int k t).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        have hbdd : ∀ {k u} (hu : u ∈ Icc (0 : ℝ) 1), |Z k u ω| ≤ 1 := fun {k u} hu ↦ by
          have h0 : 0 ≤ (Iic u).indicator (fun _ ↦ (1 : ℝ)) (U k ω) :=
            indicator_nonneg (fun _ _ ↦ zero_le_one) _
          have h1 : (Iic u).indicator (fun _ ↦ (1 : ℝ)) (U k ω) ≤ 1 :=
            indicator_le_self' (fun _ _ ↦ zero_le_one) _
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hbdd hs) (hbdd ht) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hmemLp : ∀ {u}, u ∈ Icc (0 : ℝ) 1 → MemLp (uniformEmpiricalBridge U n u) 2 P := fun {u} hu ↦
    MemLp.of_bound (aemeasurable_uniformEmpiricalBridge (fun k ↦ (hU_law k).aemeasurable) n
      u).aestronglyMeasurable (Real.sqrt (n : ℝ)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, uniformEmpiricalBridge_def, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (abs_uniformEmpiricalCdf_sub_le_one U n hu ω)
          (Real.sqrt_nonneg _)).trans_eq (mul_one _))
  have hbridge_eq : ∀ u ω, uniformEmpiricalBridge U n u ω =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, Z k u ω := fun u ω ↦ by
    rw [uniformEmpiricalBridge_def, uniformEmpiricalCdf_def, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hsqrt_pos.ne', hnpos.ne']; rw [Real.sq_sqrt hnpos.le]
  rw [covariance_eq_sub (hmemLp hs) (hmemLp ht), integral_uniformEmpiricalBridge hU_law n hs,
    integral_uniformEmpiricalBridge hU_law n ht, mul_zero, sub_zero,
    show (uniformEmpiricalBridge U n s * uniformEmpiricalBridge U n t) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, Z j s ω * Z k t ω by
        ext ω; rw [Pi.mul_apply, hbridge_eq s ω, hbridge_eq t ω, mul_mul_mul_comm, ← mul_inv,
          Real.mul_self_sqrt hnpos.le, Finset.sum_mul_sum],
    integral_const_mul,
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hZ_prod_int j k]
  have hmin_mem : min s t ∈ Icc (0 : ℝ) 1 := ⟨le_min hs.1 ht.1, (min_le_left s t).trans hs.2⟩
  have hinner : ∀ j ∈ Finset.range n,
      (∫ ω, ∑ k ∈ Finset.range n, Z j s ω * Z k t ω ∂P) = min s t - s * t := fun j hj ↦ by
    rw [integral_finsetSum _ fun k _ ↦ hZ_prod_int j k, Finset.sum_eq_single j]
    · have hind_mul : ∀ x : ℝ,
          (Iic s).indicator (fun _ ↦ (1 : ℝ)) x * (Iic t).indicator (fun _ ↦ (1 : ℝ)) x =
            (Iic (min s t)).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
        simp only [indicator, mem_Iic, le_min_iff]; split_ifs <;> simp_all
      have hi1 := integrable_indicator_Iic_comp (hU_law j).aemeasurable (min s t)
      have hi2 := (integrable_indicator_Iic_comp (hU_law j).aemeasurable t).const_mul s
      have hi3 := (integrable_indicator_Iic_comp (hU_law j).aemeasurable s).const_mul t
      have hi12 : Integrable (fun ω ↦ (Iic (min s t)).indicator (fun _ ↦ (1 : ℝ)) (U j ω) -
          s * (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U j ω)) P := hi1.sub hi2
      have hi34 : Integrable (fun ω ↦
          t * (Iic s).indicator (fun _ ↦ (1 : ℝ)) (U j ω) - s * t) P :=
        hi3.sub (integrable_const (s * t))
      rw [show (fun ω ↦ Z j s ω * Z j t ω) = fun ω ↦
          ((Iic (min s t)).indicator (fun _ ↦ (1 : ℝ)) (U j ω) -
            s * (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U j ω)) -
          (t * (Iic s).indicator (fun _ ↦ (1 : ℝ)) (U j ω) - s * t) from funext fun ω ↦ by
            dsimp only [Z]; rw [sub_mul, mul_sub, mul_sub, hind_mul]; ring,
        integral_sub hi12 hi34, integral_sub hi1 hi2, integral_sub hi3 (integrable_const _),
        integral_const_mul, integral_const_mul,
        integral_indicator_Iic_uniformUnit (hU_law j) hmin_mem,
        integral_indicator_Iic_uniformUnit (hU_law j) ht,
        integral_indicator_Iic_uniformUnit (hU_law j) hs, integral_const, probReal_univ, one_smul]
      ring
    · intro k _ hkj
      have hind_jk : IndepFun (Z j s) (Z k t) P := (hU_indep.indepFun (Ne.symm hkj)).comp
        ((measurable_const.indicator measurableSet_Iic).sub measurable_const)
        ((measurable_const.indicator measurableSet_Iic).sub measurable_const)
      rw [hind_jk.integral_fun_mul_eq_mul_integral (hZ_int j s).aestronglyMeasurable
        (hZ_int k t).aestronglyMeasurable, hZ_mean j hs, hZ_mean k ht, mul_zero]
    · exact fun hnot ↦ absurd hj hnot
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul]

/-- **Base Case 2a (under standard Lean axioms)**: deterministic one-step running-maximum bound.
For any continuous
path `W · ω` and any `U`, `kmtEmpiricalMaxDeviation U (brownianBridge 1 W) 1 ω` is bounded by
`1 + 2 * max (processRunningMax W 1 ω) (processRunningMax (-W) 1 ω)`. -/
theorem kmtEmpiricalMaxDeviation_one_le_runningMax {Ω : Type*} (U : ℕ → Ω → ℝ)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (fun t : ℝ≥0 ↦ W t ω)) :
    kmtEmpiricalMaxDeviation U (brownianBridge 1 W) 1 ω ≤
      1 + 2 * max (processRunningMax W 1 ω) (processRunningMax (-W) 1 ω) := by
  have hB_cont : Continuous (fun t : ℝ≥0 ↦ brownianBridge 1 W t ω) := by
    simp_rw [brownianBridge_eq_min (zero_lt_one : (0 : ℝ≥0) < 1)]
    have hmin_cont : Continuous (fun t : ℝ≥0 ↦ min t 1) := continuous_id.min continuous_const
    exact (hcont.comp hmin_cont).sub
      (((NNReal.continuous_coe.comp hmin_cont).div_const (1 : ℝ)).mul continuous_const)
  rw [kmtEmpiricalMaxDeviation_le_iff U 1 hB_cont]; intro t
  have hM_abs : ∀ u ∈ Icc (0 : ℝ≥0) 1,
      |W u ω| ≤ max (processRunningMax W 1 ω) (processRunningMax (-W) 1 ω) := fun u hu ↦ by
    rw [abs_le]
    refine ⟨?_, (le_processRunningMax_of_mem_Icc hcont hu).trans (le_max_left _ _)⟩
    have hneg := le_processRunningMax_of_mem_Icc (X := -W) hcont.neg hu
    simp only [Pi.neg_apply] at hneg
    linarith [le_max_right (processRunningMax W 1 ω) (processRunningMax (-W) 1 ω)]
  have ht_nn : (⟨t.val, t.property.1⟩ : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp t.property.2
  have hB_le : |brownianBridge 1 W ⟨t.val, t.property.1⟩ ω| ≤
      2 * max (processRunningMax W 1 ω) (processRunningMax (-W) 1 ω) := by
    rw [brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht_nn, NNReal.coe_one, div_one]
    have hmul : |((⟨t.val, t.property.1⟩ : ℝ≥0) : ℝ) * W 1 ω| ≤ |W 1 ω| := by
      rw [abs_mul, abs_of_nonneg t.property.1]; exact mul_le_of_le_one_left
          (abs_nonneg _) t.property.2
    exact (abs_sub _ _).trans ((add_le_add (hM_abs ⟨t.val, t.property.1⟩ ⟨bot_le, ht_nn⟩)
      (hmul.trans (hM_abs 1 ⟨bot_le, le_rfl⟩))).trans_eq (two_mul _).symm)
  have hα_le : |uniformEmpiricalBridge U 1 t.val ω| ≤ 1 := by
    rw [uniformEmpiricalBridge_def, Nat.cast_one, Real.sqrt_one, one_mul]
    exact abs_uniformEmpiricalCdf_sub_le_one U 1 t.property ω
  exact (abs_sub _ _).trans (add_le_add hα_le hB_le)

private lemma gaussianReal_abs_ge_le {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real {x : ℝ | u ≤ |x|} ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  have hpos : (gaussianReal 0 1).real {x : ℝ | u ≤ x} ≤ Real.exp (-u ^ 2 / 2) := by
    have h := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) u hu
      (integrable_exp_mul_gaussianReal u)
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) u
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at hm
    rw [hm, ← Real.exp_add] at h
    simpa only [id_eq, show -u * u + u ^ 2 / 2 = -u ^ 2 / 2 by ring] using h
  have hlaw_neg : HasLaw (-id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := by
    simpa only [neg_zero] using
      gaussianReal_neg (μ := 0) (v := 1) (HasLaw.id (μ := gaussianReal 0 1))
  have hneg : (gaussianReal 0 1).real {x : ℝ | u ≤ -x} =
      (gaussianReal 0 1).real {x : ℝ | u ≤ x} :=
    hlaw_neg.measureReal_eq (p := fun y : ℝ ↦ u ≤ y) measurableSet_Ici
  have hsub : {x : ℝ | u ≤ |x|} ⊆ {x : ℝ | u ≤ x} ∪ {x : ℝ | u ≤ -x} := fun x hx ↦
    (le_total 0 x).imp (fun h ↦ by simpa [abs_of_nonneg h] using hx)
      (fun h ↦ by simpa [abs_of_nonpos h] using hx)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by rw [hneg]; linarith)

private lemma probReal_le_processRunningMax_eq_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hsm : ∀ t, StronglyMeasurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ processRunningMax W 1 ω} = (gaussianReal 0 1).real {y : ℝ | a ≤ |y|} := by
  rw [measureReal_def,
    (hW.isFilteredPreBrownianReal_natural hsm).measure_le_processRunningMax_eq_abs hcont h0
      (zero_lt_one : (0 : ℝ≥0) < 1) ha,
    ← measureReal_def,
    (hW.hasLaw_eval 1).measureReal_eq (p := fun y : ℝ ↦ a ≤ |y|)
      (measurableSet_le measurable_const continuous_abs.measurable)]

/-- **Base Case 2b (under standard Lean axioms): canonical one-step `n = 1` Gaussian and KMT
exponential-tail
coupling.**
On `(ℕ → ℝ) × (ℕ → C(unitInterval, ℝ))` carrying i.i.d. uniform `[0, 1]` variables `U` and
`gluedWienerProcess`, Bachelier's reflection law yields an explicit Gaussian tail bound for
`x > 1` and a KMT exponential tail bound with `K = 4 * Real.exp 1`, `lam = 1 / 2` for `x ≥ 0`. -/
theorem kmt_empirical_bridge_one_step_coupling :
    Nontrivial ((ℕ → ℝ) × (ℕ → C(unitInterval, ℝ))) ∧
      ∃ (P : Measure ((ℕ → ℝ) × (ℕ → C(unitInterval, ℝ)))) (_ : IsProbabilityMeasure P)
        (U : ℕ → ((ℕ → ℝ) × (ℕ → C(unitInterval, ℝ))) → ℝ)
        (W : ℝ≥0 → ((ℕ → ℝ) × (ℕ → C(unitInterval, ℝ))) → ℝ),
        iIndepFun U P ∧ (∀ k, HasLaw (U k) uniformUnitMeasure P) ∧
        IsBrownianReal W P ∧
        (∀ ω, kmtEmpiricalMaxDeviation U (brownianBridge 1 W) 1 ω ≤
          1 + 2 * max (processRunningMax W 1 ω) (processRunningMax (-W) 1 ω)) ∧
        (∀ x : ℝ, 1 < x →
          P.real {ω | x < kmtEmpiricalMaxDeviation U (brownianBridge 1 W) 1 ω} ≤
            4 * Real.exp (-((x - 1) / 2) ^ 2 / 2)) ∧
        (∀ (C x : ℝ), 0 ≤ x →
          P.real {ω | (C * Real.log (1 : ℝ) + x) / Real.sqrt (1 : ℝ) <
              kmtEmpiricalMaxDeviation U (brownianBridge 1 W) 1 ω} ≤
            (4 * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * x)) := by
  have _ : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  let P₁ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformUnitMeasure
  let P : Measure ((ℕ → ℝ) × (ℕ → C(unitInterval, ℝ))) := P₁.prod stdWienerInfinitePi
  let U : ℕ → ((ℕ → ℝ) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun k ω ↦ ω.1 k
  let W : ℝ≥0 → ((ℕ → ℝ) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun t ω ↦ gluedWienerProcess t ω.2
  have hmp1 : MeasurePreserving Prod.fst P P₁ := measurePreserving_fst
  have hU_indep : iIndepFun U P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hbase := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformUnitMeasure)
        (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id)) S (sets := sets) hsets
    simp only [id_eq] at hbase
    have hpre : ∀ i ∈ S,
        U i ⁻¹' sets i = Prod.fst ⁻¹' ((fun ω₁ : ℕ → ℝ ↦ ω₁ i) ⁻¹' sets i) := fun _ _ ↦ rfl
    have hmeas : ∀ i ∈ S, MeasurableSet ((fun ω₁ : ℕ → ℝ ↦ ω₁ i) ⁻¹' sets i) :=
      fun i hi ↦ measurable_pi_apply i (hsets i hi)
    rw [Set.iInter₂_congr hpre, ← Set.preimage_iInter₂,
      hmp1.measure_preimage (Finset.measurableSet_biInter S hmeas).nullMeasurableSet,
      show P₁ (⋂ i ∈ S, (fun ω₁ : ℕ → ℝ ↦ ω₁ i) ⁻¹' sets i) =
        ∏ i ∈ S, P₁ ((fun ω₁ : ℕ → ℝ ↦ ω₁ i) ⁻¹' sets i) from hbase]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hpre i hi, hmp1.measure_preimage (hmeas i hi).nullMeasurableSet]
  have hW_pre : IsPreBrownianReal W P :=
    ⟨fun I ↦ (isBrownianReal_gluedWienerProcess.hasLaw I).fun_comp measurePreserving_snd.hasLaw⟩
  have hW_cont : ∀ ω, Continuous (W · ω) := fun ω ↦ continuous_gluedWienerProcess ω.2
  have hW_sm : ∀ t, StronglyMeasurable (W t) := fun t ↦
    ((measurable_gluedWienerProcess t).comp measurable_snd).stronglyMeasurable
  have hpt : ∀ ω, kmtEmpiricalMaxDeviation U (brownianBridge 1 W) 1 ω ≤
      1 + 2 * max (processRunningMax W 1 ω) (processRunningMax (-W) 1 ω) :=
    fun ω ↦ kmtEmpiricalMaxDeviation_one_le_runningMax U (hW_cont ω)
  have hgauss : ∀ x : ℝ, 1 < x →
      P.real {ω | x < kmtEmpiricalMaxDeviation U (brownianBridge 1 W) 1 ω} ≤
        4 * Real.exp (-((x - 1) / 2) ^ 2 / 2) := fun x hx ↦ by
    let a : ℝ := (x - 1) / 2
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hsub : {ω | x < kmtEmpiricalMaxDeviation U (brownianBridge 1 W) 1 ω} ⊆
        {ω | a ≤ processRunningMax W 1 ω} ∪ {ω | a ≤ processRunningMax (-W) 1 ω} := fun ω hω ↦
      (lt_max_iff.mp (show a < max (processRunningMax W 1 ω) (processRunningMax (-W) 1 ω) by
        change x < _ at hω; dsimp only [a]; linarith [hpt ω])).imp le_of_lt le_of_lt
    have href1 := probReal_le_processRunningMax_eq_gaussian hW_pre hW_sm hW_cont
      (fun ω ↦ gluedWienerProcess_zero ω.2) ha
    have href2 := probReal_le_processRunningMax_eq_gaussian hW_pre.neg (fun t ↦ (hW_sm t).neg)
      (fun ω ↦ (hW_cont ω).neg) (fun ω ↦ by simp [W]) ha
    calc P.real {ω | x < kmtEmpiricalMaxDeviation U (brownianBridge 1 W) 1 ω}
        ≤ P.real {ω | a ≤ processRunningMax W 1 ω} +
          P.real {ω | a ≤ processRunningMax (-W) 1 ω} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ = 2 * (gaussianReal 0 1).real {y : ℝ | a ≤ |y|} := by rw [href1, href2]; ring
      _ ≤ 4 * Real.exp (-((x - 1) / 2) ^ 2 / 2) := by
        dsimp only [a]; linarith [gaussianReal_abs_ge_le ha]
  refine ⟨inferInstance, P, inferInstance, U, W, hU_indep, fun k ↦
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformUnitMeasure) k).comp hmp1).hasLaw,
    ⟨hW_pre, Eventually.of_forall hW_cont⟩, hpt, hgauss, fun C x hx ↦ ?_⟩
  simp only [Real.log_one, mul_zero, zero_add, Real.sqrt_one, div_one]
  rcases le_or_gt x 1 with hx1 | hx1
  · have hle1 : P.real {ω | x < kmtEmpiricalMaxDeviation U (brownianBridge 1 W) 1 ω} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    rw [mul_assoc, ← Real.exp_add]
    linarith [Real.one_le_exp (show 0 ≤ 1 + -(1 / 2 : ℝ) * x by linarith)]
  · refine (hgauss x hx1).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 3)]))
      (by norm_num)

end BaseCaseWitnesses

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

private lemma not_kmt_empirical_of_ae_abs_half
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hW : ∀ n, IsBrownianReal (W n) P) (C K : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (habs : ∀ n : ℕ, 16 ≤ n →
      ∀ᵐ ω ∂P, |uniformEmpiricalBridge U n (1 / 2) ω| = (1 / 2 : ℝ) * Real.sqrt (n : ℝ)) :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
          kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω} ≤
        K * Real.exp (-lam * x) := by
  intro hkmt
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      C * Real.log (n : ℝ) / Real.sqrt (n : ℝ) < (1 / 8 : ℝ) * Real.sqrt (n : ℝ) :=
    ((tendsto_mul_log_div_sqrt C).eventually (gt_mem_nhds zero_lt_one)).mp <|
      (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 8)).eventually_ge_atTop 1).mono fun _ h2 h1 ↦ h1.trans_le h2
  have hexp_ev : ∀ᶠ n : ℕ in atTop, K * Real.exp (-lam * ((1 / 8 : ℝ) * (n : ℝ))) < 3 / 4 := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-(lam * (1 / 8 : ℝ)) * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (by positivity)) tendsto_natCast_atTop_atTop)
    exact (by simpa only [mul_zero, neg_mul, mul_assoc] using h0.const_mul K :
      Tendsto (fun n : ℕ ↦ K * Real.exp (-lam * ((1 / 8 : ℝ) * (n : ℝ)))) atTop (𝓝 0)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4))
  obtain ⟨n, hn16, hlog_n, hexp_n⟩ := ((eventually_ge_atTop 16).and (hlog_ev.and hexp_ev)).exists
  let t₀ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have ht₀_le : t₀ ≤ 1 := NNReal.coe_le_coe.mp (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hB_sq_val : ∫ ω, brownianBridge 1 (W n) t₀ ω ^ 2 ∂P = 1 / 4 := by
    have hcov := covariance_brownianBridge_of_le (hW n).toIsPreBrownianReal
      (zero_lt_one : (0 : ℝ≥0) < 1) ht₀_le ht₀_le
    rw [covariance_eq_sub (memLp_brownianBridge (hW n).toIsPreBrownianReal 1 t₀ (by simp))
      (memLp_brownianBridge (hW n).toIsPreBrownianReal 1 t₀ (by simp)),
      integral_brownianBridge (hW n).toIsPreBrownianReal 1 t₀, mul_zero, sub_zero] at hcov
    rw [show (fun ω ↦ brownianBridge 1 (W n) t₀ ω ^ 2) =
      brownianBridge 1 (W n) t₀ * brownianBridge 1 (W n) t₀ from funext fun _ ↦ sq _,
      hcov, min_self, NNReal.coe_one, div_one, show (t₀ : ℝ) = 1 / 2 from rfl]
    norm_num
  have hmarkov : P.real {ω | 1 ≤ |brownianBridge 1 (W n) t₀ ω|} ≤ 1 / 4 := by
    have hsub_sq : {ω | 1 ≤ |brownianBridge 1 (W n) t₀ ω|} ⊆
        {ω | 1 ≤ brownianBridge 1 (W n) t₀ ω ^ 2} :=
      fun ω (hω : 1 ≤ |brownianBridge 1 (W n) t₀ ω|) ↦ by
        simpa only [mem_ofPred_eq, sq_abs, one_pow] using sq_le_sq' (by linarith) hω
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (memLp_brownianBridge (hW n).toIsPreBrownianReal 1 t₀ (by simp)).integrable_sq 1
    rw [one_mul, hB_sq_val] at hm; exact (measureReal_mono hsub_sq).trans hm
  have hgood_lb : (3 / 4 : ℝ) ≤ P.real {ω | |brownianBridge 1 (W n) t₀ ω| < 1} := by
    have huniv : (1 : ℝ) ≤ P.real {ω | |brownianBridge 1 (W n) t₀ ω| < 1} +
        P.real {ω | 1 ≤ |brownianBridge 1 (W n) t₀ ω|} :=
      (probReal_univ.symm.trans (congrArg P.real (by ext ω; simp [lt_or_ge]))).le.trans
        (measureReal_union_le _ _)
    linarith
  have hlb : (3 / 4 : ℝ) ≤ P.real {ω | (C * Real.log (n : ℝ) + (1 / 8 : ℝ) * (n : ℝ)) /
      Real.sqrt (n : ℝ) < kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω} := by
    refine hgood_lb.trans (measureReal_le_of_ae_imp
      ((habs n hn16).and (ae_continuous_brownianBridge (hW n) 1)) fun ω hω ⟨hα, hcont⟩ ↦ ?_)
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hn16)
    have hle := abs_sub_le_kmtEmpiricalMaxDeviation U n hcont (t := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    change |uniformEmpiricalBridge U n (1 / 2) ω - brownianBridge 1 (W n) t₀ ω| ≤ _ at hle
    have htri := abs_sub_abs_le_abs_sub (uniformEmpiricalBridge U n (1 / 2) ω)
      (brownianBridge 1 (W n) t₀ ω)
    rw [hα] at htri
    have hterm : (1 / 8 : ℝ) * (n : ℝ) / Real.sqrt (n : ℝ) = (1 / 8 : ℝ) * Real.sqrt (n : ℝ) := by
      rw [mul_div_assoc, Real.div_sqrt]
    change |brownianBridge 1 (W n) t₀ ω| < 1 at hω
    change (C * Real.log (n : ℝ) + (1 / 8 : ℝ) * (n : ℝ)) / Real.sqrt (n : ℝ) < _
    rw [add_div, hterm]; linarith
  linarith [hlb.trans (hkmt n (by omega) ((1 / 8 : ℝ) * (n : ℝ)) (by positivity))]

/-- **Sharpness 1 (under standard Lean axioms): dropping the uniform `[0, 1]` law hypothesis.**
If every `U k` has law `Measure.dirac (1 / 2)` instead of `uniformUnitMeasure`, the KMT
empirical-bridge tail bound fails for every Brownian sequence `W` and all `C, K : ℝ`, `lam > 0`. -/
theorem not_kmt_empirical_bridge_dirac_half
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hU : ∀ k, HasLaw (U k) (Measure.dirac (1 / 2 : ℝ)) P)
    (hW : ∀ n, IsBrownianReal (W n) P) (C K : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
          kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω} ≤
        K * Real.exp (-lam * x) := by
  refine not_kmt_empirical_of_ae_abs_half hW C K hlam fun n hn ↦ ?_
  filter_upwards [ae_all_iff.mpr fun k ↦ (hU k).ae_eq_of_dirac] with ω hω
  rw [uniformEmpiricalBridge_def, uniformEmpiricalCdf_def,
    Finset.sum_congr rfl fun k _ ↦ by rw [hω k, indicator_of_mem (mem_Iic.mpr le_rfl)],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_pos.mpr (by omega)).ne',
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm]

/-- **Sharpness 2 (under standard Lean axioms): dropping the independence hypothesis.**
If `∀ k, U k = U 0`, then `|uniformEmpiricalBridge U n (1 / 2) ω| = √n / 2` everywhere, refuting
the KMT empirical-bridge tail bound for every Brownian sequence `W` and all `C, K : ℝ`,
`lam > 0`. -/
theorem not_kmt_empirical_bridge_identical_copies
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hU_eq : ∀ k, U k = U 0) (hW : ∀ n, IsBrownianReal (W n) P)
    (C K : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | (C * Real.log (n : ℝ) + x) / Real.sqrt (n : ℝ) <
          kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω} ≤
        K * Real.exp (-lam * x) := by
  refine not_kmt_empirical_of_ae_abs_half hW C K hlam fun n hn ↦ Eventually.of_forall fun ω ↦ ?_
  have hcdf : uniformEmpiricalCdf U n (1 / 2) ω =
      (Iic (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U 0 ω) := by
    rw [uniformEmpiricalCdf_def, Finset.sum_congr rfl fun k _ ↦ by rw [hU_eq k],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_pos.mpr (by omega)).ne', one_mul]
  have habs_cdf : |uniformEmpiricalCdf U n (1 / 2) ω - 1 / 2| = 1 / 2 := by
    rw [hcdf]; by_cases hu : U 0 ω ≤ 1 / 2
    · rw [indicator_of_mem (mem_Iic.mpr hu)]; norm_num
    · rw [indicator_of_notMem (show U 0 ω ∉ Iic (1 / 2 : ℝ) from hu)]; norm_num
  rw [uniformEmpiricalBridge_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), habs_cdf, mul_comm]

end SharpnessCounterexamples

end ProbabilityTheory
