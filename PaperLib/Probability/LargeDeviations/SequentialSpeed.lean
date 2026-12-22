module

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Topology.Sets.Compacts

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Sequential Inverse-Speed Bridge and Optimal Large Deviation Rate Functionals

This module develops two complementary foundations for large deviation theory on top of
`TauCeti.Probability.LargeDeviations.Basic` (`HasLDP`, `IsGoodRateFunction`) and
`PaperLib.Probability.LargeDeviations.Basic` (`HasWeakLDP`, `IsExponentiallyTight`,
`AreExponentiallyEquivalent`):

1. **Sequential inverse-speed bridge (`invSpeed`)**: given a real diverging speed sequence
   `a : ℕ → ℝ` (typically `a n > 0` with `a n → +∞`), the canonical `ℝ≥0`-valued inverse speed
   `invSpeed a n := Real.toNNReal (a n)⁻¹` connects sequential `(a n)⁻¹ * log (μ n A)` formulations
   of weak/full LDPs and exponential tightness directly to `HasWeakLDP atTop (invSpeed a) μ I`,
   `HasLDP atTop (invSpeed a) μ I`, and `IsExponentiallyTight atTop (invSpeed a) μ` (including the
   compact-infimum `⨅ K : Compacts X, ... = ⊥` and real-threshold `∀ M : ℝ, ...` formulations).
2. **Optimal large deviation lower-bound and weak-upper-bound rate functionals**: for an arbitrary
   filter `l : Filter ι`, speed `ε : ι → ℝ≥0`, and family of measures `μ : ι → Measure X` on any
   topological measurable space `X`, we define
   `optimalLDLowerRate l ε μ x := ⨆ U ∈ 𝓝 x, (-liminf (fun i ↦ ε i * log (μ i U)) l).toENNReal`
   and `optimalLDUpperRate l ε μ x := ⨆ U ∈ 𝓝 x, (-limsup (fun i ↦ ε i * log (μ i U)) l).toENNReal`.
   Both functionals are unconditionally lower semicontinuous via
   `TauCeti.lowerSemicontinuous_iSup_nhds`, satisfy `optimalLDUpperRate ≤ optimalLDLowerRate`
   along any nontrivial filter, and admit local open-ball characterizations and right-hand limit
   formulas as `δ ↓ 0` on pseudometric spaces. We establish their sharp extremality properties:
   `optimalLDLowerRate` is the least lower semicontinuous rate function for the open-set LD lower
   bound (and even dominates any arbitrary `I` satisfying the open-set lower bound),
   `optimalLDUpperRate` is the greatest lower semicontinuous rate function for the compact-set weak
   upper bound on locally compact spaces (and for the closed-set upper bound on regular spaces), a
   weak LDP exists iff `optimalLDLowerRate = optimalLDUpperRate`, and indexed families of
   lower/weak-upper bounds improve via the lower semicontinuous envelope of the infimum and the
   pointwise supremum.

## Main declarations

- `invSpeed`, `invSpeed_def`, `coe_invSpeed_of_nonneg`, `invSpeed_pos`, `eventually_invSpeed_pos`,
  `tendsto_invSpeed_zero`, `invSpeed_mul_log_eq_of_pos`, `invSpeed_mul_log_of_pos_ne_top`,
  `isExponentiallyTight_iff_forall_real`, `isExponentiallyTight_iff_iInf_compacts_eq_bot`,
  `isExponentiallyTight_invSpeed_iff_iInf_compacts_eq_bot`, `hasWeakLDP_invSpeed_iff`,
  `hasLDP_invSpeed_iff`
- `optimalLDLowerRate`, `optimalLDLowerRate_def`, `optimalLDLowerRate_apply`,
  `optimalLDUpperRate`, `optimalLDUpperRate_def`, `optimalLDUpperRate_apply`,
  `lowerSemicontinuous_optimalLDLowerRate`, `lowerSemicontinuous_optimalLDUpperRate`,
  `optimalLDUpperRate_le_optimalLDLowerRate`, `optimalLDLowerRate_eq_iSup_isOpen`,
  `optimalLDUpperRate_eq_iSup_isOpen`, `optimalLDLowerRate_eq_iSup_ball`,
  `optimalLDUpperRate_eq_iSup_ball`, `tendsto_optimalLDLowerRate_ball`,
  `tendsto_optimalLDUpperRate_ball`
- `optimalLDLowerRate_lower_bound`, `optimalLDLowerRate_le_of_lower_bound`,
  `lower_bound_iff_optimalLDLowerRate_le`, `isLeast_lowerSemicontinuous_lower_bound`,
  `optimalLDUpperRate_upper_bound`, `le_optimalLDUpperRate_of_compact_upper_bound`,
  `le_optimalLDUpperRate_of_closed_upper_bound`,
  `compact_upper_bound_iff_le_optimalLDUpperRate`,
  `isGreatest_lowerSemicontinuous_compact_upper_bound`, `hasWeakLDP_iff_eq_optimalRates`,
  `exists_hasWeakLDP_iff_optimalLDLowerRate_eq_optimalLDUpperRate`, `HasLDP.eq_optimalRates`,
  `lower_bound_lscEnvelope_iInf`, `compact_upper_bound_iSup`
- `optimalLDLowerRate_dirac_real`, `optimalLDUpperRate_dirac_real`,
  `optimalLDLowerRate_escaping_dirac_real`, `optimalLDUpperRate_escaping_dirac_real`,
  `oscillatingDiracMeasure`, `instIsProbabilityMeasureOscillatingDiracMeasure`,
  `optimalLDUpperRate_oscillatingDiracMeasure_zero`,
  `optimalLDLowerRate_oscillatingDiracMeasure_zero`,
  `optimalLDUpperRate_lt_optimalLDLowerRate_oscillatingDiracMeasure`,
  `not_exists_hasWeakLDP_oscillatingDiracMeasure`
-/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### Sequential Inverse Speed and Bridge Lemmas -/

section SequentialSpeed

variable {ι X : Type*}

/-- Canonical `ℝ≥0`-valued inverse speed `Real.toNNReal (a n)⁻¹` associated to a real sequential
speed `a : ℕ → ℝ` (typically satisfying `a n > 0` and `a n → +∞`). -/
noncomputable def invSpeed (a : ℕ → ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (a n)⁻¹

/-- Definitional expansion of `invSpeed`. -/
theorem invSpeed_def (a : ℕ → ℝ) (n : ℕ) :
    invSpeed a n = Real.toNNReal (a n)⁻¹ :=
  (rfl)

/-- Coercing `invSpeed a n` to `ℝ` recovers `(a n)⁻¹` whenever `0 ≤ a n`. -/
@[simp, grind =]
theorem coe_invSpeed_of_nonneg {a : ℕ → ℝ} {n : ℕ} (ha : 0 ≤ a n) :
    (invSpeed a n : ℝ) = (a n)⁻¹ :=
  Real.coe_toNNReal _ (inv_nonneg.2 ha)

/-- `invSpeed a n` is strictly positive whenever `0 < a n`. -/
theorem invSpeed_pos {a : ℕ → ℝ} {n : ℕ} (ha : 0 < a n) :
    0 < invSpeed a n :=
  Real.toNNReal_pos.2 (inv_pos.2 ha)

/-- If `a n → +∞`, then `invSpeed a n` is eventually strictly positive along `atTop`. -/
theorem eventually_invSpeed_pos {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    ∀ᶠ n : ℕ in atTop, 0 < invSpeed a n :=
  (ha.eventually_gt_atTop 0).mono fun _ hn ↦ invSpeed_pos hn

/-- If `a n → +∞`, then `invSpeed a n → 0` in `ℝ≥0` along `atTop`. -/
theorem tendsto_invSpeed_zero {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (invSpeed a) atTop (𝓝 0) := by
  have h0 : Real.toNNReal 0 = 0 := Real.toNNReal_zero
  exact h0 ▸ tendsto_real_toNNReal (tendsto_inv_atTop_zero.comp ha)

/-- For `0 < a n`, multiplying `ENNReal.log p` by `invSpeed a n` agrees with
`((a n)⁻¹ : EReal) * ENNReal.log p`. -/
theorem invSpeed_mul_log_eq_of_pos {a : ℕ → ℝ} {n : ℕ} (ha : 0 < a n) (p : ℝ≥0∞) :
    ((invSpeed a n : ℝ) : EReal) * ENNReal.log p = (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log p := by
  rw [coe_invSpeed_of_nonneg ha.le]

/-- For `0 < a n` and finite positive `p : ℝ≥0∞`, `invSpeed a n * ENNReal.log p` equals the real
number `(a n)⁻¹ * Real.log p.toReal` coerced to `EReal`. -/
theorem invSpeed_mul_log_of_pos_ne_top {a : ℕ → ℝ} {n : ℕ} (ha : 0 < a n)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    ((invSpeed a n : ℝ) : EReal) * ENNReal.log p =
      (((a n)⁻¹ * Real.log p.toReal : ℝ) : EReal) := by
  rw [coe_invSpeed_of_nonneg ha.le, ENNReal.log_pos_real hp0 hp_top, ← EReal.coe_mul]

/-- Characterization of `IsExponentiallyTight` using real thresholds `M : ℝ`. -/
theorem isExponentiallyTight_iff_forall_real [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} :
    IsExponentiallyTight l ε μ ↔
      ∀ M : ℝ, ∃ K : Set X, IsCompact K ∧
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Kᶜ)) l < (-M : EReal) := by
  rw [isExponentiallyTight_def]
  refine ⟨fun h M ↦ ?_, fun h M ↦ by simpa using h (M : ℝ)⟩
  obtain ⟨K, hK, hKc⟩ := h (Real.toNNReal (max M 0))
  refine ⟨K, hK, hKc.trans_le ?_⟩
  rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff, neg_le_neg_iff,
    Real.coe_toNNReal _ (le_max_right M 0)]
  exact le_max_left M 0

/-- Characterization of `IsExponentiallyTight` as the infimum over `Compacts X` equalling `⊥`. -/
theorem isExponentiallyTight_iff_iInf_compacts_eq_bot [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} :
    IsExponentiallyTight l ε μ ↔
      (⨅ K : Compacts X,
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (K : Set X)ᶜ)) l) = ⊥ := by
  rw [isExponentiallyTight_iff_forall_real]
  refine ⟨fun h ↦ le_antisymm ?_ bot_le, fun h M ↦ ?_⟩
  · refine EReal.le_of_forall_lt_iff_le.1 fun z _ ↦ ?_
    obtain ⟨K, hK, hKc⟩ := h (-z)
    refine (iInf_le (fun C : Compacts X ↦
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (C : Set X)ᶜ)) l) ⟨K, hK⟩).trans ?_
    simpa using hKc.le
  · have hlt : (⨅ K : Compacts X,
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (K : Set X)ᶜ)) l) <
        (-M : EReal) := by
      rw [h, ← EReal.coe_neg]; exact EReal.bot_lt_coe _
    obtain ⟨K, hK⟩ := iInf_lt_iff.1 hlt
    exact ⟨K, K.isCompact, hK⟩

/-- Sequential speed formulation of exponential tightness via `invSpeed a`: for `a n → +∞`,
`IsExponentiallyTight atTop (invSpeed a) μ` holds iff the infimum over `K : Compacts X` of
`limsup (fun n ↦ (a n)⁻¹ * ENNReal.log (μ n Kᶜ)) atTop` equals `⊥`. -/
theorem isExponentiallyTight_invSpeed_iff_iInf_compacts_eq_bot [TopologicalSpace X]
    [MeasurableSpace X] {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {μ : ℕ → Measure X} :
    IsExponentiallyTight atTop (invSpeed a) μ ↔
      (⨅ K : Compacts X,
        limsup (fun n ↦ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (K : Set X)ᶜ)) atTop) = ⊥ := by
  rw [isExponentiallyTight_iff_iInf_compacts_eq_bot]
  have hcongr : ∀ K : Compacts X,
      limsup (fun n ↦ ((invSpeed a n : ℝ) : EReal) * ENNReal.log (μ n (K : Set X)ᶜ)) atTop =
      limsup (fun n ↦ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (K : Set X)ᶜ)) atTop :=
    fun K ↦ limsup_congr ((ha.eventually_gt_atTop 0).mono fun n hn ↦
      invSpeed_mul_log_eq_of_pos hn _)
  simp_rw [hcongr]

/-- Sequential bridge for `HasWeakLDP` with diverging real speed `a n → +∞`. -/
theorem hasWeakLDP_invSpeed_iff [TopologicalSpace X] [MeasurableSpace X] {a : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) {μ : ℕ → Measure X} {I : X → ℝ≥0∞} :
    HasWeakLDP atTop (invSpeed a) μ I ↔ LowerSemicontinuous I ∧
      (∀ G : Set X, IsOpen G →
        -(↑(sInf (I '' G)) : EReal) ≤
          liminf (fun n ↦ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n G)) atTop) ∧
      (∀ K : Set X, IsCompact K →
        limsup (fun n ↦ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n K)) atTop ≤
          -(↑(sInf (I '' K)) : EReal)) := by
  rw [hasWeakLDP_iff]
  have hinf : ∀ S : Set X,
      liminf (fun n ↦ ((invSpeed a n : ℝ) : EReal) * ENNReal.log (μ n S)) atTop =
      liminf (fun n ↦ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n S)) atTop :=
    fun S ↦ liminf_congr ((ha.eventually_gt_atTop 0).mono fun n hn ↦
      invSpeed_mul_log_eq_of_pos hn _)
  have hsup : ∀ S : Set X,
      limsup (fun n ↦ ((invSpeed a n : ℝ) : EReal) * ENNReal.log (μ n S)) atTop =
      limsup (fun n ↦ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n S)) atTop :=
    fun S ↦ limsup_congr ((ha.eventually_gt_atTop 0).mono fun n hn ↦
      invSpeed_mul_log_eq_of_pos hn _)
  simp_rw [hinf, hsup]

/-- Sequential bridge for `HasLDP` with diverging real speed `a n → +∞`. -/
theorem hasLDP_invSpeed_iff [TopologicalSpace X] [MeasurableSpace X] {a : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) {μ : ℕ → Measure X} {I : X → ℝ≥0∞} :
    HasLDP atTop (invSpeed a) μ I ↔ LowerSemicontinuous I ∧
      (∀ G : Set X, IsOpen G →
        -(↑(sInf (I '' G)) : EReal) ≤
          liminf (fun n ↦ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n G)) atTop) ∧
      (∀ F : Set X, IsClosed F →
        limsup (fun n ↦ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n F)) atTop ≤
          -(↑(sInf (I '' F)) : EReal)) := by
  rw [hasLDP_iff_sInf_image]
  have hinf : ∀ S : Set X,
      liminf (fun n ↦ ((invSpeed a n : ℝ) : EReal) * ENNReal.log (μ n S)) atTop =
      liminf (fun n ↦ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n S)) atTop :=
    fun S ↦ liminf_congr ((ha.eventually_gt_atTop 0).mono fun n hn ↦
      invSpeed_mul_log_eq_of_pos hn _)
  have hsup : ∀ S : Set X,
      limsup (fun n ↦ ((invSpeed a n : ℝ) : EReal) * ENNReal.log (μ n S)) atTop =
      limsup (fun n ↦ (((a n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n S)) atTop :=
    fun S ↦ limsup_congr ((ha.eventually_gt_atTop 0).mono fun n hn ↦
      invSpeed_mul_log_eq_of_pos hn _)
  simp_rw [hinf, hsup]

end SequentialSpeed

/-! ### Optimal Large Deviation Rate Functionals -/

section OptimalRates

variable {ι X : Type*}

private lemma neg_coe_toENNReal_le_of_nonpos {a : EReal} (ha : a ≤ 0) :
    -(((-a).toENNReal : ℝ≥0∞) : EReal) = a := by
  have hneg : 0 ≤ -a := EReal.neg_nonneg.2 ha
  rw [EReal.coe_toENNReal hneg, neg_neg]

private lemma mul_log_measure_le_zero [MeasurableSpace X] {e : ℝ≥0} {ν : Measure X}
    (hν : ν Set.univ ≤ 1) (A : Set X) :
    ((e : ℝ) : EReal) * ENNReal.log (ν A) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 e.val_nonneg)
    (ENNReal.log_le_zero_iff.2 ((measure_mono (subset_univ A)).trans hν))

private lemma liminf_mul_log_mono_set [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {A B : Set X} (hAB : A ⊆ B) :
    liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i A)) l ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i B)) l :=
  liminf_le_liminf (Eventually.of_forall fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hAB))
      (EReal.coe_nonneg.2 (ε i).val_nonneg))

private lemma limsup_mul_log_mono_set [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {A B : Set X} (hAB : A ⊆ B) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i A)) l ≤
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i B)) l :=
  limsup_le_limsup (Eventually.of_forall fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hAB))
      (EReal.coe_nonneg.2 (ε i).val_nonneg))

/-- The optimal large deviation lower-bound rate functional
`x ↦ ⨆ U ∈ 𝓝 x, (-liminf (fun i ↦ ε i * log (μ i U)) l).toENNReal`.
This is the minimal lower semicontinuous functional satisfying the open-set LD lower bound. -/
noncomputable def optimalLDLowerRate [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (x : X) : ℝ≥0∞ :=
  ⨆ U ∈ 𝓝 x, (-liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l).toENNReal

/-- Definitional expansion of `optimalLDLowerRate`. -/
theorem optimalLDLowerRate_def [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) :
    optimalLDLowerRate l ε μ =
      fun x ↦ ⨆ U ∈ 𝓝 x,
        (-liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l).toENNReal :=
  (rfl)

/-- Pointwise evaluation of `optimalLDLowerRate`. -/
theorem optimalLDLowerRate_apply [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (x : X) :
    optimalLDLowerRate l ε μ x =
      ⨆ U ∈ 𝓝 x, (-liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l).toENNReal :=
  (rfl)

/-- The optimal large deviation weak-upper-bound rate functional
`x ↦ ⨆ U ∈ 𝓝 x, (-limsup (fun i ↦ ε i * log (μ i U)) l).toENNReal`.
This is the maximal lower semicontinuous functional satisfying the compact-set weak upper bound
(on locally compact spaces) or closed-set upper bound (on regular spaces). -/
noncomputable def optimalLDUpperRate [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (x : X) : ℝ≥0∞ :=
  ⨆ U ∈ 𝓝 x, (-limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l).toENNReal

/-- Definitional expansion of `optimalLDUpperRate`. -/
theorem optimalLDUpperRate_def [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) :
    optimalLDUpperRate l ε μ =
      fun x ↦ ⨆ U ∈ 𝓝 x,
        (-limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l).toENNReal :=
  (rfl)

/-- Pointwise evaluation of `optimalLDUpperRate`. -/
theorem optimalLDUpperRate_apply [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (x : X) :
    optimalLDUpperRate l ε μ x =
      ⨆ U ∈ 𝓝 x, (-limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l).toENNReal :=
  (rfl)

/-- `optimalLDLowerRate l ε μ` is unconditionally lower semicontinuous on `X`. -/
theorem lowerSemicontinuous_optimalLDLowerRate [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) :
    LowerSemicontinuous (optimalLDLowerRate l ε μ) :=
  TauCeti.lowerSemicontinuous_iSup_nhds _

/-- `optimalLDUpperRate l ε μ` is unconditionally lower semicontinuous on `X`. -/
theorem lowerSemicontinuous_optimalLDUpperRate [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) :
    LowerSemicontinuous (optimalLDUpperRate l ε μ) :=
  TauCeti.lowerSemicontinuous_iSup_nhds _

/-- Along any nontrivial filter `l`, `optimalLDUpperRate l ε μ ≤ optimalLDLowerRate l ε μ`. -/
theorem optimalLDUpperRate_le_optimalLDLowerRate [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) [l.NeBot] (ε : ι → ℝ≥0) (μ : ι → Measure X) :
    optimalLDUpperRate l ε μ ≤ optimalLDLowerRate l ε μ :=
  fun _ ↦ iSup₂_mono fun _ _ ↦
    EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 liminf_le_limsup)

/-- Open-neighborhood representation of `optimalLDLowerRate`. -/
theorem optimalLDLowerRate_eq_iSup_isOpen [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (x : X) :
    optimalLDLowerRate l ε μ x =
      ⨆ (G : Set X) (_ : IsOpen G) (_ : x ∈ G),
        (-liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l).toENNReal := by
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) (iSup₂_le fun G hG ↦ iSup_le fun hxG ↦ ?_)
  · obtain ⟨G, hGU, hGopen, hxG⟩ := mem_nhds_iff.1 hU
    refine (EReal.toENNReal_le_toENNReal
      (EReal.neg_le_neg_iff.2 (liminf_mul_log_mono_set hGU))).trans ?_
    exact le_iSup₂_of_le G hGopen (le_iSup_of_le hxG le_rfl)
  · exact le_iSup₂_of_le G (hG.mem_nhds hxG) le_rfl

/-- Open-neighborhood representation of `optimalLDUpperRate`. -/
theorem optimalLDUpperRate_eq_iSup_isOpen [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (x : X) :
    optimalLDUpperRate l ε μ x =
      ⨆ (G : Set X) (_ : IsOpen G) (_ : x ∈ G),
        (-limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l).toENNReal := by
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) (iSup₂_le fun G hG ↦ iSup_le fun hxG ↦ ?_)
  · obtain ⟨G, hGU, hGopen, hxG⟩ := mem_nhds_iff.1 hU
    refine (EReal.toENNReal_le_toENNReal
      (EReal.neg_le_neg_iff.2 (limsup_mul_log_mono_set hGU))).trans ?_
    exact le_iSup₂_of_le G hGopen (le_iSup_of_le hxG le_rfl)
  · exact le_iSup₂_of_le G (hG.mem_nhds hxG) le_rfl

/-- Metric open-ball representation of `optimalLDLowerRate` on a pseudometric space. -/
theorem optimalLDLowerRate_eq_iSup_ball [PseudoMetricSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (x : X) :
    optimalLDLowerRate l ε μ x =
      ⨆ (δ : ℝ) (_ : 0 < δ),
        (-liminf (fun i ↦
          ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l).toENNReal := by
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) (iSup₂_le fun δ hδ ↦ ?_)
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hU
    exact (EReal.toENNReal_le_toENNReal
      (EReal.neg_le_neg_iff.2 (liminf_mul_log_mono_set hsub))).trans
      (le_iSup₂_of_le δ hδ le_rfl)
  · exact le_iSup₂_of_le (Metric.ball x δ) (Metric.ball_mem_nhds x hδ) le_rfl

/-- Metric open-ball representation of `optimalLDUpperRate` on a pseudometric space. -/
theorem optimalLDUpperRate_eq_iSup_ball [PseudoMetricSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (x : X) :
    optimalLDUpperRate l ε μ x =
      ⨆ (δ : ℝ) (_ : 0 < δ),
        (-limsup (fun i ↦
          ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l).toENNReal := by
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) (iSup₂_le fun δ hδ ↦ ?_)
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hU
    exact (EReal.toENNReal_le_toENNReal
      (EReal.neg_le_neg_iff.2 (limsup_mul_log_mono_set hsub))).trans
      (le_iSup₂_of_le δ hδ le_rfl)
  · exact le_iSup₂_of_le (Metric.ball x δ) (Metric.ball_mem_nhds x hδ) le_rfl

/-- Right-hand limit `δ ↓ 0` characterization of `optimalLDLowerRate` on a pseudometric space. -/
theorem tendsto_optimalLDLowerRate_ball [PseudoMetricSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (x : X) :
    Tendsto (fun δ : ℝ ↦
      (-liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l).toENNReal)
      (𝓝[>] 0) (𝓝 (optimalLDLowerRate l ε μ x)) := by
  rw [optimalLDLowerRate_eq_iSup_ball, tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · simp only [lt_iSup_iff, exists_prop] at hc
    obtain ⟨δ₀, hδ₀, hc₀⟩ := hc
    refine mem_of_superset (Ioo_mem_nhdsGT hδ₀) fun δ hδ ↦ hc₀.trans_le ?_
    exact EReal.toENNReal_le_toENNReal
      (EReal.neg_le_neg_iff.2 (liminf_mul_log_mono_set (Metric.ball_subset_ball hδ.2.le)))
  · refine mem_of_superset self_mem_nhdsWithin fun δ hδ ↦ ?_
    exact (le_iSup₂_of_le δ hδ le_rfl).trans_lt hc

/-- Right-hand limit `δ ↓ 0` characterization of `optimalLDUpperRate` on a pseudometric space. -/
theorem tendsto_optimalLDUpperRate_ball [PseudoMetricSpace X] [MeasurableSpace X]
    (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (x : X) :
    Tendsto (fun δ : ℝ ↦
      (-limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l).toENNReal)
      (𝓝[>] 0) (𝓝 (optimalLDUpperRate l ε μ x)) := by
  rw [optimalLDUpperRate_eq_iSup_ball, tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · simp only [lt_iSup_iff, exists_prop] at hc
    obtain ⟨δ₀, hδ₀, hc₀⟩ := hc
    refine mem_of_superset (Ioo_mem_nhdsGT hδ₀) fun δ hδ ↦ hc₀.trans_le ?_
    exact EReal.toENNReal_le_toENNReal
      (EReal.neg_le_neg_iff.2 (limsup_mul_log_mono_set (Metric.ball_subset_ball hδ.2.le)))
  · refine mem_of_superset self_mem_nhdsWithin fun δ hδ ↦ ?_
    exact (le_iSup₂_of_le δ hδ le_rfl).trans_lt hc

/-! ### Extremality of `optimalLDLowerRate` and `optimalLDUpperRate` -/

/-- `optimalLDLowerRate l ε μ` always satisfies the open-set LD lower bound when `μ i univ ≤ 1`
(in particular for sub-probability and probability measures) along a nontrivial filter `l`. -/
theorem optimalLDLowerRate_lower_bound [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    (hμ : ∀ i, μ i Set.univ ≤ 1) {G : Set X} (hG : IsOpen G) :
    -(↑(sInf (optimalLDLowerRate l ε μ '' G)) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := by
  rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
  refine le_iInf fun x ↦ ?_
  rw [EReal.coe_ennreal_iInf]
  refine le_iInf fun hxG ↦ EReal.neg_le.1 ?_
  have hle0 : liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l ≤ 0 :=
    (liminf_le_liminf (Eventually.of_forall fun i ↦ mul_log_measure_le_zero (hμ i) G)).trans_eq
      (liminf_const 0)
  have hmem :
      (-liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l).toENNReal ≤
        optimalLDLowerRate l ε μ x :=
    le_iSup₂_of_le G (hG.mem_nhds hxG) le_rfl
  calc
    -(optimalLDLowerRate l ε μ x : EReal)
      ≤ -(((-liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l).toENNReal :
            ℝ≥0∞) : EReal) :=
        EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hmem)
    _ = liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l :=
        neg_coe_toENNReal_le_of_nonpos hle0

/-- Any function `I : X → ℝ≥0∞` (without requiring lower semicontinuity) satisfying the open-set
LD lower bound dominates `optimalLDLowerRate l ε μ`. -/
theorem optimalLDLowerRate_le_of_lower_bound [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hlow : ∀ G : Set X, IsOpen G →
      -(↑(sInf (I '' G)) : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) :
    optimalLDLowerRate l ε μ ≤ I := fun x ↦ by
  rw [optimalLDLowerRate_eq_iSup_isOpen]
  refine iSup₂_le fun G hG ↦ iSup_le fun hxG ↦ ?_
  have h1 : -liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l ≤
      (↑(sInf (I '' G)) : EReal) :=
    EReal.neg_le.2 (hlow G hG)
  have h2 : (-liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l).toENNReal ≤
      sInf (I '' G) := by
    simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal h1
  exact h2.trans (sInf_le (mem_image_of_mem I hxG))

/-- Characterization of the open-set LD lower bound: `I : X → ℝ≥0∞` satisfies the open-set LD
lower bound iff `optimalLDLowerRate l ε μ ≤ I` (no lower semicontinuity assumption on `I` is
needed!). -/
theorem lower_bound_iff_optimalLDLowerRate_le [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    (hμ : ∀ i, μ i Set.univ ≤ 1) {I : X → ℝ≥0∞} :
    (∀ G : Set X, IsOpen G →
      -(↑(sInf (I '' G)) : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ↔
      optimalLDLowerRate l ε μ ≤ I := by
  refine ⟨optimalLDLowerRate_le_of_lower_bound, fun hle G hG ↦ ?_⟩
  refine (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)).trans
    (optimalLDLowerRate_lower_bound hμ hG)
  rw [sInf_image, sInf_image]
  exact iInf₂_mono fun x _ ↦ hle x

/-- **Minimality of `optimalLDLowerRate`**: `optimalLDLowerRate l ε μ` is the least lower
semicontinuous functional on `X` satisfying the open-set LD lower bound. -/
theorem isLeast_lowerSemicontinuous_lower_bound [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    (hμ : ∀ i, μ i Set.univ ≤ 1) :
    IsLeast {I : X → ℝ≥0∞ | LowerSemicontinuous I ∧
      ∀ G : Set X, IsOpen G →
        -(↑(sInf (I '' G)) : EReal) ≤
          liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l}
      (optimalLDLowerRate l ε μ) :=
  ⟨⟨lowerSemicontinuous_optimalLDLowerRate l ε μ, fun _ hG ↦ optimalLDLowerRate_lower_bound hμ hG⟩,
    fun _ ⟨_, hlow⟩ ↦ optimalLDLowerRate_le_of_lower_bound hlow⟩

/-- `optimalLDUpperRate l ε μ` always satisfies the compact-set weak LD upper bound whenever
`ε → 0` and `ε > 0` eventually along `l` (with `μ i univ ≤ 1` along `[l.NeBot]`). -/
theorem optimalLDUpperRate_upper_bound [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    (hμ : ∀ i, μ i Set.univ ≤ 1) {K : Set X} (hK : IsCompact K) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
      -(↑(sInf (optimalLDUpperRate l ε μ '' K)) : EReal) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i ∅)) =ᶠ[l] fun _ ↦ (⊥ : EReal) :=
      hε_pos.mono fun i hi ↦ by
        simp only [measure_empty, ENNReal.log_zero]
        exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hi))
    rw [limsup_congr hEq, limsup_const_bot]; exact bot_le
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases lt_or_ge (-z) 0 with hzn | hz0
  · have hle0 : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤ 0 :=
      (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_log_measure_le_zero (hμ i) K)).trans_eq
        (limsup_const 0)
    exact hle0.trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le
  · have hrz : ENNReal.ofReal (-z) < sInf (optimalLDUpperRate l ε μ '' K) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hz0,
        EReal.coe_neg]
      simpa using EReal.neg_lt_neg_iff.2 hz
    have hcover : ∀ x : K, ∃ G : Set X, IsOpen G ∧ (x : X) ∈ G ∧
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l ≤ (z : EReal) := fun x ↦ by
      have hlt_x : ENNReal.ofReal (-z) < optimalLDUpperRate l ε μ x :=
        hrz.trans_le (sInf_le (mem_image_of_mem _ x.property))
      rw [optimalLDUpperRate_eq_iSup_isOpen] at hlt_x
      simp only [lt_iSup_iff, exists_prop] at hlt_x
      obtain ⟨G, hGopen, hxG, hGlt⟩ := hlt_x
      refine ⟨G, hGopen, hxG, ?_⟩
      have hpos : (0 : EReal) < -limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l :=
        EReal.toENNReal_pos_iff.1 (lt_of_le_of_lt bot_le hGlt)
      have hcoe := EReal.coe_ennreal_lt_coe_ennreal_iff.2 hGlt
      rw [EReal.coe_toENNReal hpos.le, EReal.coe_ennreal_ofReal, max_eq_left hz0,
        EReal.coe_neg] at hcoe
      exact (EReal.neg_lt_neg_iff.1 (by simpa using hcoe)).le
    choose G hGopen hxG hGlim using hcover
    obtain ⟨s, hscover⟩ := hK.elim_finite_subcover (fun x : K ↦ G x) hGopen
      (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxG ⟨x, hx⟩⟩)
    have hsne : s.Nonempty := by
      obtain ⟨x, hx⟩ := hKne
      obtain ⟨y, hy⟩ := mem_iUnion₂.1 (hscover hx)
      exact ⟨y, hy.1⟩
    refine ((limsup_mul_log_mono_set hscover).trans_eq
      (limsup_mul_log_measure_biUnion_finset_of_nonempty hε μ hsne (fun x : K ↦ G x))).trans ?_
    exact Finset.sup_le fun x _ ↦ hGlim x

/-- On a locally compact space, any lower semicontinuous function `I : X → ℝ≥0∞` satisfying the
compact-set weak LD upper bound is bounded above by `optimalLDUpperRate l ε μ`. -/
theorem le_optimalLDUpperRate_of_compact_upper_bound [TopologicalSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I)
    (hub : ∀ K : Set X, IsCompact K →
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤ -(↑(sInf (I '' K)) : EReal)) :
    I ≤ optimalLDUpperRate l ε μ := fun x ↦ by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  lift c to ℝ≥0 using hc.ne_top
  have hU : {y : X | (c : ℝ≥0∞) < I y} ∈ 𝓝 x := (hI.isOpen_preimage (c : ℝ≥0∞)).mem_nhds hc
  obtain ⟨K, hxK, hKsub, hKcpt⟩ := local_compact_nhds hU
  have hc_le_sInf : (c : ℝ≥0∞) ≤ sInf (I '' K) :=
    le_sInf fun _ ⟨y, hyK, hEq⟩ ↦ hEq ▸ (hKsub hyK).le
  have hneg : ((c : ℝ≥0∞) : EReal) ≤
      -limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l := by
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.2 hc_le_sInf).trans ?_
    exact EReal.le_neg_of_le_neg (by simpa using hub K hKcpt)
  have hto : (c : ℝ≥0∞) ≤
      (-limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l).toENNReal := by
    simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hneg
  exact le_iSup₂_of_le K hxK hto

/-- On a regular space, any lower semicontinuous function `I : X → ℝ≥0∞` satisfying the closed-set
LD upper bound is bounded above by `optimalLDUpperRate l ε μ`. -/
theorem le_optimalLDUpperRate_of_closed_upper_bound [TopologicalSpace X] [RegularSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I)
    (hub : ∀ F : Set X, IsClosed F →
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤ -(↑(sInf (I '' F)) : EReal)) :
    I ≤ optimalLDUpperRate l ε μ := fun x ↦ by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  lift c to ℝ≥0 using hc.ne_top
  have hU : {y : X | (c : ℝ≥0∞) < I y} ∈ 𝓝 x := (hI.isOpen_preimage (c : ℝ≥0∞)).mem_nhds hc
  obtain ⟨F, ⟨hxF, hFclosed⟩, hFsub⟩ := (closed_nhds_basis x).mem_iff.1 hU
  have hc_le_sInf : (c : ℝ≥0∞) ≤ sInf (I '' F) :=
    le_sInf fun _ ⟨y, hyF, hEq⟩ ↦ hEq ▸ (hFsub hyF).le
  have hneg : ((c : ℝ≥0∞) : EReal) ≤
      -limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l := by
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.2 hc_le_sInf).trans ?_
    exact EReal.le_neg_of_le_neg (by simpa using hub F hFclosed)
  have hto : (c : ℝ≥0∞) ≤
      (-limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l).toENNReal := by
    simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hneg
  exact le_iSup₂_of_le F hxF hto

/-- On a locally compact space (with `ε → 0`, `ε > 0` eventually, `μ i univ ≤ 1`), a lower
semicontinuous function `I` satisfies the compact-set weak upper bound iff
`I ≤ optimalLDUpperRate l ε μ`. -/
theorem compact_upper_bound_iff_le_optimalLDUpperRate [TopologicalSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} (hμ : ∀ i, μ i Set.univ ≤ 1)
    {I : X → ℝ≥0∞} (hI : LowerSemicontinuous I) :
    (∀ K : Set X, IsCompact K →
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤ -(↑(sInf (I '' K)) : EReal)) ↔
      I ≤ optimalLDUpperRate l ε μ := by
  refine ⟨le_optimalLDUpperRate_of_compact_upper_bound hI, fun hle K hK ↦ ?_⟩
  refine (optimalLDUpperRate_upper_bound hε hε_pos hμ hK).trans ?_
  refine EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
  rw [sInf_image, sInf_image]
  exact iInf₂_mono fun x _ ↦ hle x

/-- **Maximality of `optimalLDUpperRate`**: on a locally compact space, `optimalLDUpperRate l ε μ`
is the greatest lower semicontinuous functional satisfying the compact-set weak LD upper bound. -/
theorem isGreatest_lowerSemicontinuous_compact_upper_bound [TopologicalSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    (hμ : ∀ i, μ i Set.univ ≤ 1) :
    IsGreatest {I : X → ℝ≥0∞ | LowerSemicontinuous I ∧
      ∀ K : Set X, IsCompact K →
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
          -(↑(sInf (I '' K)) : EReal)}
      (optimalLDUpperRate l ε μ) :=
  ⟨⟨lowerSemicontinuous_optimalLDUpperRate l ε μ,
      fun _ hK ↦ optimalLDUpperRate_upper_bound hε hε_pos hμ hK⟩,
    fun _ ⟨hI, hub⟩ ↦ le_optimalLDUpperRate_of_compact_upper_bound hI hub⟩

/-- **Characterization of `HasWeakLDP` via optimal rates**: on a locally compact space with
`ε → 0`, `ε > 0` eventually, and `μ i univ ≤ 1`, `HasWeakLDP l ε μ I` holds iff
`I = optimalLDLowerRate l ε μ` and `optimalLDLowerRate l ε μ = optimalLDUpperRate l ε μ`. -/
theorem hasWeakLDP_iff_eq_optimalRates [TopologicalSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} (hμ : ∀ i, μ i Set.univ ≤ 1)
    {I : X → ℝ≥0∞} :
    HasWeakLDP l ε μ I ↔
      I = optimalLDLowerRate l ε μ ∧ optimalLDLowerRate l ε μ = optimalLDUpperRate l ε μ := by
  rw [hasWeakLDP_iff]
  refine ⟨fun ⟨hI, hlow, hub⟩ ↦ ?_, fun ⟨hIeq, hEq⟩ ↦ ?_⟩
  · have h1 := optimalLDLowerRate_le_of_lower_bound hlow
    have h2 := le_optimalLDUpperRate_of_compact_upper_bound hI hub
    have h3 := optimalLDUpperRate_le_optimalLDLowerRate l ε μ
    exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm (h1.trans h2) h3⟩
  · subst hIeq
    refine ⟨lowerSemicontinuous_optimalLDLowerRate l ε μ,
      fun _ hG ↦ optimalLDLowerRate_lower_bound hμ hG, fun K hK ↦ ?_⟩
    exact hEq.symm ▸ optimalLDUpperRate_upper_bound hε hε_pos hμ hK

/-- **Existence of a weak LDP iff `optimalLDLowerRate = optimalLDUpperRate`** (Dembo–Zeitouni
Theorem 4.1.11 / Mariani Proposition 4.1). -/
theorem exists_hasWeakLDP_iff_optimalLDLowerRate_eq_optimalLDUpperRate [TopologicalSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    (hμ : ∀ i, μ i Set.univ ≤ 1) :
    (∃ I : X → ℝ≥0∞, HasWeakLDP l ε μ I) ↔
      optimalLDLowerRate l ε μ = optimalLDUpperRate l ε μ := by
  simp_rw [hasWeakLDP_iff_eq_optimalRates hε hε_pos hμ]
  exact ⟨fun ⟨_, _, hEq⟩ ↦ hEq, fun hEq ↦ ⟨optimalLDLowerRate l ε μ, rfl, hEq⟩⟩

/-- **Rate identification for a full LDP on a regular space**: if `HasLDP l ε μ I` holds on a
regular space along a nontrivial filter `l`, then `I = optimalLDLowerRate l ε μ` and
`optimalLDLowerRate l ε μ = optimalLDUpperRate l ε μ`. -/
theorem HasLDP.eq_optimalRates [TopologicalSpace X] [RegularSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) :
    I = optimalLDLowerRate l ε μ ∧ optimalLDLowerRate l ε μ = optimalLDUpperRate l ε μ := by
  obtain ⟨hI, hlow, hub⟩ := hasLDP_iff_sInf_image.1 h
  have h1 := optimalLDLowerRate_le_of_lower_bound hlow
  have h2 := le_optimalLDUpperRate_of_closed_upper_bound hI hub
  have h3 := optimalLDUpperRate_le_optimalLDLowerRate l ε μ
  exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm (h1.trans h2) h3⟩

/-! ### Improving Bounds Across Indexed Families -/

/-- **Improving LD lower bounds across an indexed family** (Mariani Corollary 4.2, part 1):
if `μ` satisfies the open-set LD lower bound for every `I α` (`α : κ`), then it also satisfies
the open-set LD lower bound for the lower semicontinuous envelope
`x ↦ ⨆ U ∈ 𝓝 x, ⨅ y ∈ U, ⨅ α, I α y`. -/
theorem lower_bound_lscEnvelope_iInf [TopologicalSpace X] [MeasurableSpace X]
    {κ : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    (hμ : ∀ i, μ i Set.univ ≤ 1) {I : κ → X → ℝ≥0∞}
    (hlow : ∀ α : κ, ∀ G : Set X, IsOpen G →
      -(↑(sInf (I α '' G)) : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) :
    LowerSemicontinuous (fun x ↦ ⨆ U ∈ 𝓝 x, ⨅ y ∈ U, ⨅ α : κ, I α y) ∧
      ∀ G : Set X, IsOpen G →
        -(↑(sInf ((fun x ↦ ⨆ U ∈ 𝓝 x, ⨅ y ∈ U, ⨅ α : κ, I α y) '' G)) : EReal) ≤
          liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := by
  have hlsc : LowerSemicontinuous (fun x ↦ ⨆ U ∈ 𝓝 x, ⨅ y ∈ U, ⨅ α : κ, I α y) :=
    TauCeti.lowerSemicontinuous_iSup_nhds _
  refine ⟨hlsc, (lower_bound_iff_optimalLDLowerRate_le hμ).2 fun x ↦ ?_⟩
  rw [optimalLDLowerRate_eq_iSup_isOpen]
  refine iSup₂_le fun G hG ↦ iSup_le fun hxG ↦
    le_iSup₂_of_le G (hG.mem_nhds hxG) (le_iInf₂ fun y hyG ↦ le_iInf fun α ↦ ?_)
  have h1 := EReal.toENNReal_le_toENNReal (EReal.neg_le.2 (hlow α G hG))
  exact (by simpa [EReal.toENNReal_coe] using h1 : _ ≤ sInf (I α '' G)).trans
    (sInf_le (mem_image_of_mem (I α) hyG))

/-- **Improving weak LD upper bounds across an indexed family** (Mariani Corollary 4.2, part 2):
on a locally compact space with `ε → 0`, `ε > 0` eventually, and `μ i univ ≤ 1`, if `μ` satisfies
the compact-set weak upper bound for every lower semicontinuous `I α` (`α : κ`), then it also
satisfies the compact-set weak upper bound for the lower semicontinuous supremum
`x ↦ ⨆ α, I α x`. -/
theorem compact_upper_bound_iSup [TopologicalSpace X] [LocallyCompactSpace X] [MeasurableSpace X]
    {κ : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} (hμ : ∀ i, μ i Set.univ ≤ 1)
    {I : κ → X → ℝ≥0∞} (hI : ∀ α, LowerSemicontinuous (I α))
    (hub : ∀ α : κ, ∀ K : Set X, IsCompact K →
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
        -(↑(sInf (I α '' K)) : EReal)) :
    LowerSemicontinuous (fun x ↦ ⨆ α : κ, I α x) ∧
      ∀ K : Set X, IsCompact K →
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
          -(↑(sInf ((fun x ↦ ⨆ α : κ, I α x) '' K)) : EReal) := by
  have hlsc : LowerSemicontinuous (fun x ↦ ⨆ α : κ, I α x) := lowerSemicontinuous_iSup hI
  refine ⟨hlsc, (compact_upper_bound_iff_le_optimalLDUpperRate hε hε_pos hμ hlsc).2 fun x ↦ ?_⟩
  exact iSup_le fun α ↦ le_optimalLDUpperRate_of_compact_upper_bound (hI α) (hub α) x

end OptimalRates

/-! ### Non-Vacuity and Separation Witnesses on `ℝ` -/

section Witnesses

private lemma tendsto_invSpeed_nat_add_one :
    Tendsto (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_invSpeed_zero (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma eventually_invSpeed_nat_add_one_pos :
    ∀ᶠ n : ℕ in atTop, 0 < invSpeed (fun k : ℕ ↦ (k : ℝ) + 1) n :=
  Eventually.of_forall fun _ ↦ invSpeed_pos (by positivity)

private lemma invSpeed_nat_add_one_eq :
    invSpeed (fun n : ℕ ↦ (n : ℝ) + 1) = fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹ := by
  ext n; rw [coe_invSpeed_of_nonneg (by positivity), NNReal.coe_inv]; push_cast; rfl

/-- For the constant Dirac mass `Measure.dirac x₀` on `ℝ`, `optimalLDLowerRate` equals the Dirac
rate `0` at `x₀` and `∞` elsewhere. -/
theorem optimalLDLowerRate_dirac_real (x₀ : ℝ) :
    optimalLDLowerRate atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
      (fun _ ↦ Measure.dirac x₀) = Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞) :=
  ((hasWeakLDP_iff_eq_optimalRates tendsto_invSpeed_nat_add_one eventually_invSpeed_nat_add_one_pos
    (fun _ ↦ by simp)).1 (invSpeed_nat_add_one_eq ▸ hasWeakLDP_dirac_real x₀)).1.symm

/-- For the constant Dirac mass `Measure.dirac x₀` on `ℝ`, `optimalLDUpperRate` equals the Dirac
rate `0` at `x₀` and `∞` elsewhere. -/
theorem optimalLDUpperRate_dirac_real (x₀ : ℝ) :
    optimalLDUpperRate atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
      (fun _ ↦ Measure.dirac x₀) = Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞) := by
  obtain ⟨h1, h2⟩ := (hasWeakLDP_iff_eq_optimalRates tendsto_invSpeed_nat_add_one
    eventually_invSpeed_nat_add_one_pos (fun _ ↦ by simp)).1
      (invSpeed_nat_add_one_eq ▸ hasWeakLDP_dirac_real x₀)
  exact h2.symm.trans h1.symm

/-- For the escaping Dirac masses `n ↦ Measure.dirac (n : ℝ)` on `ℝ`, `optimalLDLowerRate` is
identically `∞`. -/
theorem optimalLDLowerRate_escaping_dirac_real :
    optimalLDLowerRate atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
      (fun n : ℕ ↦ Measure.dirac (n : ℝ)) = fun _ : ℝ ↦ ∞ :=
  ((hasWeakLDP_iff_eq_optimalRates tendsto_invSpeed_nat_add_one eventually_invSpeed_nat_add_one_pos
    (fun _ ↦ by simp)).1 (invSpeed_nat_add_one_eq ▸ hasWeakLDP_escaping_dirac_real)).1.symm

/-- For the escaping Dirac masses `n ↦ Measure.dirac (n : ℝ)` on `ℝ`, `optimalLDUpperRate` is
identically `∞`. -/
theorem optimalLDUpperRate_escaping_dirac_real :
    optimalLDUpperRate atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
      (fun n : ℕ ↦ Measure.dirac (n : ℝ)) = fun _ : ℝ ↦ ∞ := by
  obtain ⟨h1, h2⟩ := (hasWeakLDP_iff_eq_optimalRates tendsto_invSpeed_nat_add_one
    eventually_invSpeed_nat_add_one_pos (fun _ ↦ by simp)).1
      (invSpeed_nat_add_one_eq ▸ hasWeakLDP_escaping_dirac_real)
  exact h2.symm.trans h1.symm

/-- Oscillating Dirac sequence on `ℝ`: `δ_0` at even indices and `δ_1` at odd indices. -/
noncomputable def oscillatingDiracMeasure (n : ℕ) : Measure ℝ :=
  if Even n then Measure.dirac (0 : ℝ) else Measure.dirac (1 : ℝ)

/-- Each `oscillatingDiracMeasure n` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureOscillatingDiracMeasure (n : ℕ) :
    IsProbabilityMeasure (oscillatingDiracMeasure n) := by
  dsimp [oscillatingDiracMeasure]; split_ifs <;> exact Measure.dirac.isProbabilityMeasure

/-- For `oscillatingDiracMeasure`, `optimalLDUpperRate` vanishes at `0`. -/
theorem optimalLDUpperRate_oscillatingDiracMeasure_zero :
    optimalLDUpperRate atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
      oscillatingDiracMeasure 0 = 0 := by
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) bot_le
  have hsup : (0 : EReal) ≤ limsup (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ) + 1) n : ℝ) : EReal) *
        ENNReal.log (oscillatingDiracMeasure n U)) atTop :=
    le_limsup_of_frequently_le (frequently_atTop.2 fun N ↦ ⟨2 * N, by omega, by
      simp [oscillatingDiracMeasure, show Even (2 * N) from ⟨N, by ring⟩,
        Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]⟩)
  exact (EReal.toENNReal_eq_zero_iff.2 (by simpa using EReal.neg_le_neg_iff.2 hsup)).le

/-- For `oscillatingDiracMeasure`, `optimalLDLowerRate` equals `∞` at `0`. -/
theorem optimalLDLowerRate_oscillatingDiracMeasure_zero :
    optimalLDLowerRate atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
      oscillatingDiracMeasure 0 = ∞ := by
  refine le_antisymm le_top (le_trans ?_
    (le_iSup₂_of_le (Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one) le_rfl))
  have hinf : liminf (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ) + 1) n : ℝ) : EReal) *
        ENNReal.log (oscillatingDiracMeasure n (Metric.ball (0 : ℝ) 1))) atTop = ⊥ :=
    le_bot_iff.1 (liminf_le_of_frequently_le (frequently_atTop.2 fun N ↦ ⟨2 * N + 1, by omega, by
      have hμ0 : oscillatingDiracMeasure (2 * N + 1) (Metric.ball (0 : ℝ) 1) = 0 := by
        simp [oscillatingDiracMeasure, Nat.not_even_iff_odd.2 ⟨N, rfl⟩,
          Measure.dirac_apply' (1 : ℝ) Metric.isOpen_ball.measurableSet]
      rw [hμ0, ENNReal.log_zero,
        EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 (invSpeed_pos (by positivity))))]⟩))
  simp [hinf]

/-- Strict separation witness on `ℝ`: for `oscillatingDiracMeasure`,
`optimalLDUpperRate < optimalLDLowerRate` at `0`. -/
theorem optimalLDUpperRate_lt_optimalLDLowerRate_oscillatingDiracMeasure :
    optimalLDUpperRate atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1)) oscillatingDiracMeasure 0 <
      optimalLDLowerRate atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1)) oscillatingDiracMeasure 0 := by
  rw [optimalLDUpperRate_oscillatingDiracMeasure_zero,
    optimalLDLowerRate_oscillatingDiracMeasure_zero]
  exact ENNReal.zero_lt_top

/-- Consequently, `oscillatingDiracMeasure` does not satisfy `HasWeakLDP` for any rate function
on `ℝ`. -/
theorem not_exists_hasWeakLDP_oscillatingDiracMeasure :
    ¬ ∃ I : ℝ → ℝ≥0∞,
        HasWeakLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1)) oscillatingDiracMeasure I := by
  rw [exists_hasWeakLDP_iff_optimalLDLowerRate_eq_optimalLDUpperRate
    tendsto_invSpeed_nat_add_one eventually_invSpeed_nat_add_one_pos (fun _ ↦ prob_le_one)]
  exact fun hEq ↦
    optimalLDUpperRate_lt_optimalLDLowerRate_oscillatingDiracMeasure.ne' (congrFun hEq 0)

end Witnesses

end TauCeti.Probability
