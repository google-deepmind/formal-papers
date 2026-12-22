module

public import PaperLib.Probability.MarkovProcess.Coalescent.Family
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import TauCeti.Probability.Independence.InfinitePi
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Subordinated Càdlàg Jump Paths and Uniformized CTMC Path Laws

This module constructs canonical Skorokhod-space path laws for finite-state continuous-time Markov
chains via Poisson uniformization:

* **Subordinated càdlàg jump paths**: `ProbabilityTheory.NonexplosiveJumpTimes`,
  `ProbabilityTheory.GoodJumpTimes`, and `ProbabilityTheory.pureJumpPath`, which subordinates a
  discrete state trajectory `y : ℕ → S` to inter-arrival times `τ : ℕ → ℝ≥0` via the renewal
  counting process and defaults to `SkorokhodSpace.const (y 0)` off `GoodJumpTimes`.
* **Skorokhod $J_1$ continuity and Borel measurability**:
  `ProbabilityTheory.continuousWithinAt_pureJumpPath`,
  `ProbabilityTheory.continuousOn_pureJumpPath`,
  `ProbabilityTheory.tendsto_pureJumpPath_of_eventually_good`,
  `ProbabilityTheory.measurable_pureJumpPath`, and
  `ProbabilityTheory.measurable_eval_skorokhodSpace`.
* **Uniformized CTMC path laws**: `ProbabilityTheory.ctmcClockRate`,
  `ProbabilityTheory.ctmcPathLaw`, `ProbabilityTheory.ctmcPathLaw_eq_map_prod`,
  `ProbabilityTheory.ae_goodJumpTimes_infinitePi_nnrealExpMeasure`,
  `ProbabilityTheory.ctmcPathLaw_map_eval_zero`, and `ProbabilityTheory.ctmcPathLaw_real_eval`.

## Main declarations

* `ProbabilityTheory.NonexplosiveJumpTimes`, `ProbabilityTheory.GoodJumpTimes`,
  `ProbabilityTheory.measurableSet_nonexplosiveJumpTimes`,
  `ProbabilityTheory.measurableSet_goodJumpTimes`: measurable sets of non-explosive and strictly
  positive non-explosive inter-arrival sequences.
* `ProbabilityTheory.pureJumpPath`, `ProbabilityTheory.continuousWithinAt_pureJumpPath`,
  `ProbabilityTheory.continuousOn_pureJumpPath`,
  `ProbabilityTheory.tendsto_pureJumpPath_of_eventually_good`,
  `ProbabilityTheory.measurable_pureJumpPath`, `ProbabilityTheory.measurable_eval_skorokhodSpace`:
  subordinated càdlàg jump path in `SkorokhodSpace S` and its Skorokhod $J_1$ continuity and
  measurability properties.
* `ProbabilityTheory.ctmcClockRate`, `ProbabilityTheory.ctmcPathLaw`,
  `ProbabilityTheory.instIsProbabilityMeasureCtmcPathLaw`,
  `ProbabilityTheory.ctmcPathLaw_eq_map_prod`,
  `ProbabilityTheory.ae_goodJumpTimes_infinitePi_nnrealExpMeasure`,
  `ProbabilityTheory.ctmcPathLaw_map_eval_zero`, `ProbabilityTheory.ctmcPathLaw_real_eval`:
  canonical CTMC path law on `SkorokhodSpace S` via Poisson uniformization and $\exp(t Q)$
  marginals.

## Formalization notes

None.

## References

* Thierry Huillet, Martin Möhle, *Asymptotic genealogies for a class of generalized
  Wright-Fisher models*, arXiv:2106.10939 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Subordinated càdlàg jump paths on `SkorokhodSpace S` -/

section PureJumpPath

private lemma isCadlag_renewalCountNat {E : Type*} [TopologicalSpace E]
    (y : ℕ → E) (τ : ℕ → ℝ≥0) :
    IsCadlag (fun t : ℝ≥0 ↦ y (TauCeti.Probability.renewalCountNat (fun k τ' ↦ τ' k) t τ)) := by
  let Tseq : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun k τ' ↦ τ' k
  refine
    { isRightContinuous := fun t ↦ tendsto_const_nhds.congr' <|
        ((TauCeti.Probability.eventually_renewalCountNat_eq_nhdsGE Tseq t τ).filter_mono
          (nhdsWithin_mono t Ioi_subset_Ici_self)).mono
          fun _ hs ↦ congrArg y hs.symm
      tendsto_nhdsLT := fun t ↦ ?_ }
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival Tseq n τ) atTop atTop
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · refine ⟨y 0, ?_⟩
      have h0 : Iio (0 : ℝ≥0) = ∅ := by ext x; simp
      rw [nhdsWithin, h0, principal_empty, inf_bot_eq]
      exact tendsto_bot
    · have hex : ∃ n, t ≤ TauCeti.Probability.arrival Tseq n τ :=
        (hω.eventually_ge_atTop t).exists
      classical
      let m := Nat.find hex
      have hm_pos : 0 < m := by
        have hm_ge : t ≤ TauCeti.Probability.arrival Tseq m τ := Nat.find_spec hex
        by_contra! hm0
        rw [Nat.le_zero.mp hm0, TauCeti.Probability.arrival_zero] at hm_ge
        exact not_lt_of_ge hm_ge ht
      obtain ⟨k, hmk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
      have hm_ge : t ≤ TauCeti.Probability.arrival Tseq (k + 1) τ := by
        have hspec : t ≤ TauCeti.Probability.arrival Tseq m τ := Nat.find_spec hex
        rwa [hmk] at hspec
      have hk_lt : TauCeti.Probability.arrival Tseq k τ < t :=
        not_le.mp (Nat.find_min hex (by change k < m; omega))
      let mid : ℝ≥0 := (TauCeti.Probability.arrival Tseq k τ + t) / 2
      have hmid_gt : TauCeti.Probability.arrival Tseq k τ < mid := by
        rw [← NNReal.coe_lt_coe]; dsimp only [mid]; push_cast
        have : (TauCeti.Probability.arrival Tseq k τ : ℝ) < (t : ℝ) := hk_lt
        linarith
      have hmid_lt : mid < t := by
        rw [← NNReal.coe_lt_coe]; dsimp only [mid]; push_cast
        have : (TauCeti.Probability.arrival Tseq k τ : ℝ) < (t : ℝ) := hk_lt
        linarith
      refine ⟨y (TauCeti.Probability.renewalCountNat Tseq mid τ), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hmid_lt] with s hs
      apply congrArg y
      have h1 : TauCeti.Probability.renewalCountNat Tseq mid τ = k :=
        (TauCeti.Probability.renewalCountNat_eq_iff hω).mpr ⟨hmid_gt.le, hmid_lt.trans_le hm_ge⟩
      have h2 : TauCeti.Probability.renewalCountNat Tseq s τ = k :=
        (TauCeti.Probability.renewalCountNat_eq_iff hω).mpr
          ⟨(hmid_gt.trans hs.1).le, hs.2.trans_le hm_ge⟩
      rw [h1, h2]
  · refine ⟨y 0, tendsto_const_nhds.congr' <| Filter.Eventually.of_forall fun s ↦ ?_⟩
    exact congrArg y (TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto Tseq hω s).symm

/-- The set of non-explosive inter-arrival sequences `τ : ℕ → ℝ≥0`. -/
@[expose]
def NonexplosiveJumpTimes : Set (ℕ → ℝ≥0) :=
  {τ | Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k τ' ↦ τ' k) n τ) atTop atTop}

lemma nonexplosiveJumpTimes_def :
    NonexplosiveJumpTimes =
      {τ | Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k τ' ↦ τ' k) n τ) atTop atTop} :=
  rfl

@[simp, grind =]
lemma mem_nonexplosiveJumpTimes_iff {τ : ℕ → ℝ≥0} :
    τ ∈ NonexplosiveJumpTimes ↔
      Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k τ' ↦ τ' k) n τ) atTop atTop :=
  Iff.rfl

/-- The set of strictly positive, non-explosive inter-arrival sequences `τ : ℕ → ℝ≥0`. -/
@[expose]
def GoodJumpTimes : Set (ℕ → ℝ≥0) :=
  {τ | (∀ k, 0 < τ k) ∧ τ ∈ NonexplosiveJumpTimes}

lemma goodJumpTimes_def :
    GoodJumpTimes = {τ | (∀ k, 0 < τ k) ∧ τ ∈ NonexplosiveJumpTimes} := rfl

@[simp, grind =]
lemma mem_goodJumpTimes_iff {τ : ℕ → ℝ≥0} :
    τ ∈ GoodJumpTimes ↔ (∀ k, 0 < τ k) ∧ τ ∈ NonexplosiveJumpTimes := Iff.rfl

/-- Every element of `GoodJumpTimes` has strictly positive inter-arrival times. -/
lemma GoodJumpTimes.pos {τ : ℕ → ℝ≥0} (h : τ ∈ GoodJumpTimes) (k : ℕ) : 0 < τ k := h.1 k

/-- Every element of `GoodJumpTimes` is non-explosive. -/
lemma GoodJumpTimes.nonexplosive {τ : ℕ → ℝ≥0} (h : τ ∈ GoodJumpTimes) :
    τ ∈ NonexplosiveJumpTimes := h.2

/-- Measurability of `ProbabilityTheory.NonexplosiveJumpTimes`. -/
theorem measurableSet_nonexplosiveJumpTimes : MeasurableSet NonexplosiveJumpTimes :=
  measurableSet_tendsto atTop
    (TauCeti.Probability.measurable_arrival fun k ↦ measurable_pi_apply k)

/-- Measurability of `ProbabilityTheory.GoodJumpTimes`. -/
theorem measurableSet_goodJumpTimes : MeasurableSet GoodJumpTimes := by
  have heq : GoodJumpTimes =
      (⋂ k : ℕ, {τ : ℕ → ℝ≥0 | (0 : ℝ≥0) < τ k}) ∩ NonexplosiveJumpTimes := by
    ext τ; simp [GoodJumpTimes]
  rw [heq]
  exact (MeasurableSet.iInter fun k ↦
    measurableSet_lt measurable_const (measurable_pi_apply k)).inter
    measurableSet_nonexplosiveJumpTimes

/-- Pure-jump càdlàg path in `SkorokhodSpace S` obtained by subordinating a discrete trajectory
`y : ℕ → S` to strictly positive non-explosive inter-arrival times `τ ∈ GoodJumpTimes`, and
defaulting to the constant path `SkorokhodSpace.const (y 0)` off `GoodJumpTimes`. -/
noncomputable def pureJumpPath {S : Type*} [TopologicalSpace S]
    (y : ℕ → S) (τ : ℕ → ℝ≥0) : SkorokhodSpace S := by
  classical
  exact if τ ∈ GoodJumpTimes then
    ⟨fun t ↦ y (TauCeti.Probability.renewalCountNat (fun k τ' ↦ τ' k) t τ),
      isCadlag_renewalCountNat y τ⟩
  else SkorokhodSpace.const (y 0)

/-- Pointwise evaluation of `ProbabilityTheory.pureJumpPath` for `τ ∈ GoodJumpTimes`. -/
@[simp, grind =]
lemma pureJumpPath_apply_of_good {S : Type*} [TopologicalSpace S]
    (y : ℕ → S) {τ : ℕ → ℝ≥0} (hτ : τ ∈ GoodJumpTimes) (t : ℝ≥0) :
    pureJumpPath y τ t = y (TauCeti.Probability.renewalCountNat (fun k τ' ↦ τ' k) t τ) := by
  classical
  simp [pureJumpPath, hτ]

/-- Off `GoodJumpTimes`, `pureJumpPath y τ` equals `SkorokhodSpace.const (y 0)`. -/
lemma pureJumpPath_of_not_good {S : Type*} [TopologicalSpace S]
    (y : ℕ → S) {τ : ℕ → ℝ≥0} (hτ : τ ∉ GoodJumpTimes) :
    pureJumpPath y τ = SkorokhodSpace.const (y 0) := by
  classical
  simp [pureJumpPath, hτ]

/-- Pointwise evaluation of `ProbabilityTheory.pureJumpPath` off `GoodJumpTimes`. -/
@[simp, grind =]
lemma pureJumpPath_apply_of_not_good {S : Type*} [TopologicalSpace S]
    (y : ℕ → S) {τ : ℕ → ℝ≥0} (hτ : τ ∉ GoodJumpTimes) (t : ℝ≥0) :
    pureJumpPath y τ t = y 0 := by
  rw [pureJumpPath_of_not_good y hτ, SkorokhodSpace.const_apply]

/-- At `t = 0`, `pureJumpPath y τ 0 = y 0` unconditionally for every `(y, τ)`. -/
@[simp, grind =]
theorem pureJumpPath_zero {S : Type*} [TopologicalSpace S] (y : ℕ → S) (τ : ℕ → ℝ≥0) :
    pureJumpPath y τ 0 = y 0 := by
  by_cases hτ : τ ∈ GoodJumpTimes
  · rw [pureJumpPath_apply_of_good y hτ]
    congr 1
    rw [TauCeti.Probability.renewalCountNat_eq_iff hτ.2]
    refine ⟨by simp, ?_⟩
    simpa [TauCeti.Probability.arrival_succ] using hτ.1 0
  · exact pureJumpPath_apply_of_not_good y hτ 0

private lemma strictMono_le_of_lt_succ {K : ℕ} {u : ℕ → ℝ≥0}
    (hustr : ∀ k < K, u k < u (k + 1)) {i j : ℕ} (hij : i ≤ j) (hjK : j ≤ K) :
    u i ≤ u j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have h1 : u i ≤ u (i + d) := ih (Nat.le_add_right i d) (by omega)
    exact h1.trans (hustr (i + d) (by omega)).le

private lemma exists_unique_interval_lt {K : ℕ} {u : ℕ → ℝ≥0} (hu0 : u 0 = 0)
    (hustr : ∀ k < K, u k < u (k + 1)) {t : ℝ≥0} (ht : t < u K) :
    ∃! k, k < K ∧ u k ≤ t ∧ t < u (k + 1) := by
  have hex : ∃ m, m < K ∧ t < u (m + 1) := by
    induction K with
    | zero => rw [hu0] at ht; exact (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ t) ht).elim
    | succ m ih =>
      by_cases hm : t < u m
      · obtain ⟨j, hj1, hj2⟩ := ih (fun k hk ↦ hustr k (Nat.lt_succ_of_lt hk)) hm
        exact ⟨j, Nat.lt_succ_of_lt hj1, hj2⟩
      · exact ⟨m, Nat.lt_succ_self m, ht⟩
  classical
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk_ge : u k ≤ t := by
    rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hpos
    · rw [← h0, hu0]; exact zero_le
    · obtain ⟨j, hkj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      have hmin := Nat.find_min hex (by omega : j < k)
      have hlt_K : j < K := by omega
      have hge_u : u (j + 1) ≤ t := not_lt.mp fun hlt ↦ hmin ⟨hlt_K, hlt⟩
      simpa [hkj] using hge_u
  refine ⟨k, ⟨hk_spec.1, hk_ge, hk_spec.2⟩, fun m ⟨hmK, hmu, htu⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge
      ((strictMono_le_of_lt_succ hustr (Nat.succ_le_of_lt hlt) hk_spec.1.le).trans hk_ge) htu
  · exact not_lt_of_ge
      ((strictMono_le_of_lt_succ hustr (Nat.succ_le_of_lt hgt) hmK.le).trans hmu) hk_spec.2

private noncomputable def piecewiseMap (K : ℕ) (u v : ℕ → ℝ≥0) (hu0 : u 0 = 0)
    (hustr : ∀ k < K, u k < u (k + 1)) (t : ℝ≥0) : ℝ≥0 := by
  classical
  exact if ht : t < u K then
    let k := (exists_unique_interval_lt hu0 hustr ht).choose
    Real.toNNReal ((v k : ℝ) + ((v (k + 1) : ℝ) - (v k : ℝ)) /
      ((u (k + 1) : ℝ) - (u k : ℝ)) * ((t : ℝ) - (u k : ℝ)))
  else Real.toNNReal ((v K : ℝ) + ((t : ℝ) - (u K : ℝ)))

private lemma piecewiseMap_of_mem {K : ℕ} {u v : ℕ → ℝ≥0} (hu0 : u 0 = 0)
    (hustr : ∀ k < K, u k < u (k + 1)) {t : ℝ≥0} {k : ℕ}
    (hkK : k < K) (huk : u k ≤ t) (htuk : t < u (k + 1)) :
    piecewiseMap K u v hu0 hustr t =
      Real.toNNReal ((v k : ℝ) + ((v (k + 1) : ℝ) - (v k : ℝ)) /
        ((u (k + 1) : ℝ) - (u k : ℝ)) * ((t : ℝ) - (u k : ℝ))) := by
  have htK : t < u K :=
    htuk.trans_le (strictMono_le_of_lt_succ hustr (Nat.succ_le_of_lt hkK) le_rfl)
  classical
  dsimp only [piecewiseMap]
  simp only [htK, ↓reduceDIte]
  have huniq := (exists_unique_interval_lt hu0 hustr htK).choose_spec.2 k ⟨hkK, huk, htuk⟩
  rw [← huniq]

private lemma piecewiseMap_of_ge {K : ℕ} {u v : ℕ → ℝ≥0} (hu0 : u 0 = 0)
    (hustr : ∀ k < K, u k < u (k + 1)) {t : ℝ≥0} (ht : u K ≤ t) :
    piecewiseMap K u v hu0 hustr t =
      Real.toNNReal ((v K : ℝ) + ((t : ℝ) - (u K : ℝ))) := by
  classical
  dsimp only [piecewiseMap]
  simp only [not_lt.mpr ht, ↓reduceDIte]

private lemma piecewiseMap_bounds {K : ℕ} {u v : ℕ → ℝ≥0} (hu0 : u 0 = 0)
    (hustr : ∀ k < K, u k < u (k + 1)) (hvstr : ∀ k < K, v k < v (k + 1))
    {t : ℝ≥0} {k : ℕ} (hkK : k < K) (huk : u k ≤ t) (htuk : t < u (k + 1)) :
    v k ≤ piecewiseMap K u v hu0 hustr t ∧ piecewiseMap K u v hu0 hustr t < v (k + 1) := by
  rw [piecewiseMap_of_mem hu0 hustr hkK huk htuk]
  have hdu : 0 < (u (k + 1) : ℝ) - (u k : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (hustr k hkK))
  have hdv : 0 < (v (k + 1) : ℝ) - (v k : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (hvstr k hkK))
  have hdt : 0 ≤ (t : ℝ) - (u k : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr huk)
  have hdt_lt : (t : ℝ) - (u k : ℝ) < (u (k + 1) : ℝ) - (u k : ℝ) :=
    sub_lt_sub_right (NNReal.coe_lt_coe.mpr htuk) _
  have hnonneg : 0 ≤ (v k : ℝ) + ((v (k + 1) : ℝ) - (v k : ℝ)) /
      ((u (k + 1) : ℝ) - (u k : ℝ)) * ((t : ℝ) - (u k : ℝ)) :=
    add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (div_nonneg hdv.le hdu.le) hdt)
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnonneg]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hdv.le hdu.le) hdt)
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hnonneg]
    have hfrac : ((v (k + 1) : ℝ) - (v k : ℝ)) / ((u (k + 1) : ℝ) - (u k : ℝ)) *
        ((t : ℝ) - (u k : ℝ)) < (v (k + 1) : ℝ) - (v k : ℝ) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hdu]
      exact mul_lt_mul_of_pos_left hdt_lt hdv
    linarith

private noncomputable def piecewiseTimeChange (K : ℕ) (a b : ℕ → ℝ≥0)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha_strict : ∀ k < K, a k < a (k + 1))
    (hb_strict : ∀ k < K, b k < b (k + 1)) : SkorokhodSpace.TimeChange := by
  have hinv : ∀ {u v : ℕ → ℝ≥0} (hu0 : u 0 = 0) (hv0 : v 0 = 0)
      (hustr : ∀ k < K, u k < u (k + 1)) (hvstr : ∀ k < K, v k < v (k + 1)) (t : ℝ≥0),
      piecewiseMap K v u hv0 hvstr (piecewiseMap K u v hu0 hustr t) = t := by
    intro u v hu0 hv0 hustr hvstr t
    by_cases ht : t < u K
    · obtain ⟨k, ⟨hkK, huk, htuk⟩, -⟩ := exists_unique_interval_lt hu0 hustr ht
      obtain ⟨hle_vk, hlt_vk1⟩ := piecewiseMap_bounds hu0 hustr hvstr hkK huk htuk
      rw [piecewiseMap_of_mem hv0 hvstr hkK hle_vk hlt_vk1,
        piecewiseMap_of_mem hu0 hustr hkK huk htuk]
      have hdu : (u (k + 1) : ℝ) - (u k : ℝ) ≠ 0 :=
        (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hustr k hkK))).ne'
      have hdv : (v (k + 1) : ℝ) - (v k : ℝ) ≠ 0 :=
        (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hvstr k hkK))).ne'
      have hdu_pos : 0 < (u (k + 1) : ℝ) - (u k : ℝ) :=
        sub_pos.mpr (NNReal.coe_lt_coe.mpr (hustr k hkK))
      have hdv_pos : 0 < (v (k + 1) : ℝ) - (v k : ℝ) :=
        sub_pos.mpr (NNReal.coe_lt_coe.mpr (hvstr k hkK))
      have hdt : 0 ≤ (t : ℝ) - (u k : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr huk)
      have hnonneg : 0 ≤ (v k : ℝ) + ((v (k + 1) : ℝ) - (v k : ℝ)) /
          ((u (k + 1) : ℝ) - (u k : ℝ)) * ((t : ℝ) - (u k : ℝ)) := by positivity
      apply NNReal.coe_injective
      have hinner : (u k : ℝ) + ((u (k + 1) : ℝ) - (u k : ℝ)) / ((v (k + 1) : ℝ) - (v k : ℝ)) *
          ((Real.toNNReal ((v k : ℝ) + ((v (k + 1) : ℝ) - (v k : ℝ)) /
            ((u (k + 1) : ℝ) - (u k : ℝ)) * ((t : ℝ) - (u k : ℝ))) : ℝ) - (v k : ℝ)) = (t : ℝ) := by
        rw [Real.coe_toNNReal _ hnonneg]; field_simp [hdu, hdv]; ring
      rw [hinner, Real.coe_toNNReal _ (NNReal.coe_nonneg t)]
    · have huK : u K ≤ t := not_lt.mp ht
      have hnonneg : 0 ≤ (v K : ℝ) + ((t : ℝ) - (u K : ℝ)) :=
        add_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huK))
      have hvK : v K ≤ piecewiseMap K u v hu0 hustr t := by
        rw [piecewiseMap_of_ge hu0 hustr huK, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hnonneg]
        linarith [sub_nonneg.mpr (NNReal.coe_le_coe.mpr huK)]
      rw [piecewiseMap_of_ge hv0 hvstr hvK, piecewiseMap_of_ge hu0 hustr huK]
      apply NNReal.coe_injective
      have hinner : (u K : ℝ) + ((Real.toNNReal ((v K : ℝ) + ((t : ℝ) - (u K : ℝ))) : ℝ) -
          (v K : ℝ)) = (t : ℝ) := by
        rw [Real.coe_toNNReal _ hnonneg]; ring
      rw [hinner, Real.coe_toNNReal _ (NNReal.coe_nonneg t)]
  have hmono : ∀ {u v : ℕ → ℝ≥0} (hu0 : u 0 = 0)
      (hustr : ∀ k < K, u k < u (k + 1)) (hvstr : ∀ k < K, v k < v (k + 1)),
      Monotone (piecewiseMap K u v hu0 hustr) := by
    intro u v hu0 hustr hvstr s t hst
    by_cases ht : t < u K
    · have hs : s < u K := hst.trans_lt ht
      obtain ⟨ks, ⟨hksK, hus, hsu⟩, -⟩ := exists_unique_interval_lt hu0 hustr hs
      obtain ⟨kt, ⟨hktK, hut, htu⟩, -⟩ := exists_unique_interval_lt hu0 hustr ht
      rcases lt_trichotomy ks kt with hlt | rfl | hgt
      · exact (piecewiseMap_bounds hu0 hustr hvstr hksK hus hsu).2.le.trans
          ((strictMono_le_of_lt_succ hvstr (Nat.succ_le_of_lt hlt) hktK.le).trans
            (piecewiseMap_bounds hu0 hustr hvstr hktK hut htu).1)
      · rw [piecewiseMap_of_mem hu0 hustr hksK hus hsu,
          piecewiseMap_of_mem hu0 hustr hksK hut htu]
        apply Real.toNNReal_mono
        have hdu : 0 < (u (ks + 1) : ℝ) - (u ks : ℝ) :=
          sub_pos.mpr (NNReal.coe_lt_coe.mpr (hustr ks hksK))
        have hdv : 0 < (v (ks + 1) : ℝ) - (v ks : ℝ) :=
          sub_pos.mpr (NNReal.coe_lt_coe.mpr (hvstr ks hksK))
        gcongr
      · exact absurd (hus.trans hst)
          (not_le_of_gt
            (htu.trans_le (strictMono_le_of_lt_succ hustr (Nat.succ_le_of_lt hgt) hksK.le)))
    · have huK_t : u K ≤ t := not_lt.mp ht
      have hnonneg : 0 ≤ (v K : ℝ) + ((t : ℝ) - (u K : ℝ)) :=
        add_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huK_t))
      have hvK_le : v K ≤ piecewiseMap K u v hu0 hustr t := by
        rw [piecewiseMap_of_ge hu0 hustr huK_t, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hnonneg]
        linarith [sub_nonneg.mpr (NNReal.coe_le_coe.mpr huK_t)]
      by_cases hs : s < u K
      · obtain ⟨ks, ⟨hksK, hus, hsu⟩, -⟩ := exists_unique_interval_lt hu0 hustr hs
        exact (piecewiseMap_bounds hu0 hustr hvstr hksK hus hsu).2.le.trans
          ((strictMono_le_of_lt_succ hvstr (Nat.succ_le_of_lt hksK) le_rfl).trans hvK_le)
      · rw [piecewiseMap_of_ge hu0 hustr (not_lt.mp hs), piecewiseMap_of_ge hu0 hustr huK_t]
        apply Real.toNNReal_mono
        have : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
        linarith
  exact
    { toFun := piecewiseMap K a b ha0 ha_strict
      invFun := piecewiseMap K b a hb0 hb_strict
      left_inv := hinv ha0 hb0 ha_strict hb_strict
      right_inv := hinv hb0 ha0 hb_strict ha_strict
      map_rel_iff' := fun {s t} ↦
        ⟨fun h ↦ by
          simpa [hinv ha0 hb0 ha_strict hb_strict s, hinv ha0 hb0 ha_strict hb_strict t]
            using hmono hb0 hb_strict ha_strict h,
          fun h ↦ hmono ha0 ha_strict hb_strict h⟩ }

private lemma piecewiseTimeChange_timeDistortion_lt {K : ℕ} {a b : ℕ → ℝ≥0}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha_strict : ∀ k < K, a k < a (k + 1))
    (hb_strict : ∀ k < K, b k < b (k + 1))
    {δ : ℝ} (hδ_pos : 0 < δ) (hclose : ∀ k ≤ K, |(b k : ℝ) - (a k : ℝ)| < δ)
    {T : ℝ≥0} (hTb : T < b K) :
    SkorokhodSpace.timeDistortion
      (piecewiseTimeChange K b a hb0 ha0 hb_strict ha_strict) T < δ := by
  let m : ℝ := Finset.sup' (Finset.range (K + 1)) (by simp)
    (fun k ↦ |(b k : ℝ) - (a k : ℝ)|)
  have hm_lt : m < δ := (Finset.sup'_lt_iff _).mpr fun k hk ↦
    hclose k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hm_le : SkorokhodSpace.timeDistortion
      (piecewiseTimeChange K b a hb0 ha0 hb_strict ha_strict) T ≤ max m (δ / 2) := by
    refine SkorokhodSpace.timeDistortion_le fun t ht ↦ ?_
    obtain ⟨k, ⟨hkK, hbk, htb⟩, -⟩ := exists_unique_interval_lt hb0 hb_strict (ht.trans_lt hTb)
    change |(piecewiseMap K b a hb0 hb_strict t : ℝ) - (t : ℝ)| ≤ max m (δ / 2)
    rw [piecewiseMap_of_mem hb0 hb_strict hkK hbk htb]
    have hdb : 0 < (b (k + 1) : ℝ) - (b k : ℝ) :=
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (hb_strict k hkK))
    let lam : ℝ := ((t : ℝ) - (b k : ℝ)) / ((b (k + 1) : ℝ) - (b k : ℝ))
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hbk)) hdb.le
    have hlam1 : lam < 1 := (div_lt_one hdb).mpr
      (sub_lt_sub_right (NNReal.coe_lt_coe.mpr htb) _)
    have hexpr : (a k : ℝ) + ((a (k + 1) : ℝ) - (a k : ℝ)) /
        ((b (k + 1) : ℝ) - (b k : ℝ)) * ((t : ℝ) - (b k : ℝ)) =
        (1 - lam) * (a k : ℝ) + lam * (a (k + 1) : ℝ) := by
      dsimp only [lam]; field_simp [hdb.ne']; ring
    have hnonneg : 0 ≤ (1 - lam) * (a k : ℝ) + lam * (a (k + 1) : ℝ) :=
      add_nonneg (mul_nonneg (by linarith) (NNReal.coe_nonneg _))
        (mul_nonneg hlam0 (NNReal.coe_nonneg _))
    rw [hexpr, Real.coe_toNNReal _ hnonneg]
    have ht_conv : (t : ℝ) = (1 - lam) * (b k : ℝ) + lam * (b (k + 1) : ℝ) := by
      dsimp only [lam]; field_simp [hdb.ne']; ring
    have hdiff : (1 - lam) * (a k : ℝ) + lam * (a (k + 1) : ℝ) - (t : ℝ) =
        (1 - lam) * ((a k : ℝ) - (b k : ℝ)) + lam * ((a (k + 1) : ℝ) - (b (k + 1) : ℝ)) := by
      rw [ht_conv]; ring
    have hmk : |(a k : ℝ) - (b k : ℝ)| ≤ m := by
      rw [abs_sub_comm]
      exact Finset.le_sup' (fun r ↦ |(b r : ℝ) - (a r : ℝ)|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkK))
    have hmk1 : |(a (k + 1) : ℝ) - (b (k + 1) : ℝ)| ≤ m := by
      rw [abs_sub_comm]
      exact Finset.le_sup' (fun r ↦ |(b r : ℝ) - (a r : ℝ)|)
        (Finset.mem_range.mpr (Nat.succ_lt_succ hkK))
    calc |(1 - lam) * (a k : ℝ) + lam * (a (k + 1) : ℝ) - (t : ℝ)|
        ≤ (1 - lam) * |(a k : ℝ) - (b k : ℝ)| + lam * |(a (k + 1) : ℝ) - (b (k + 1) : ℝ)| := by
          rw [hdiff]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
      _ ≤ (1 - lam) * m + lam * m :=
          add_le_add (mul_le_mul_of_nonneg_left hmk (by linarith))
            (mul_le_mul_of_nonneg_left hmk1 hlam0)
      _ = m := by ring
      _ ≤ max m (δ / 2) := le_max_left _ _
  exact hm_le.trans_lt (max_lt hm_lt (half_lt_self hδ_pos))

/-- **Skorokhod $J_1$ continuity of `pureJumpPath`** within `univ ×ˢ GoodJumpTimes` at any
point `(y, τ)` where `S` carries the discrete topology and `τ ∈ GoodJumpTimes`. -/
theorem continuousWithinAt_pureJumpPath {S : Type*} [PseudoMetricSpace S] [DiscreteTopology S]
    (y : ℕ → S) {τ : ℕ → ℝ≥0} (hτ : τ ∈ GoodJumpTimes) :
    ContinuousWithinAt (Function.uncurry (pureJumpPath (S := S)))
      (Set.univ ×ˢ GoodJumpTimes) (y, τ) := by
  let Tseq : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun k τ' ↦ τ' k
  rw [ContinuousWithinAt, SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]
  intro T ε hε
  obtain ⟨K₀, hK₀⟩ := (hτ.2.eventually_gt_atTop (T + 1)).exists
  let K : ℕ := max K₀ 1
  have harrK : T + 1 < TauCeti.Probability.arrival Tseq K τ :=
    hK₀.trans_le (TauCeti.Probability.monotone_arrival Tseq τ (le_max_left K₀ 1))
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hcont_arr : ∀ k,
      Continuous (fun τ' : ℕ → ℝ≥0 ↦ (TauCeti.Probability.arrival Tseq k τ' : ℝ)) := fun k ↦ by
    refine NNReal.continuous_coe.comp ?_
    induction k with
    | zero =>
      simp only [funext (TauCeti.Probability.arrival_zero Tseq)]
      exact continuous_const
    | succ k ih =>
      simp only [funext (TauCeti.Probability.arrival_succ Tseq k)]
      exact ih.add (continuous_apply k)
  let Uy : Set (ℕ → S) := {y' | ∀ k ≤ K, y' k = y k}
  have hUy_open : IsOpen Uy := by
    have heq : Uy = ⋂ k ∈ Finset.range (K + 1), (fun y' : ℕ → S ↦ y' k) ⁻¹' {y k} := by
      ext y'; simp [Uy]
    rw [heq]
    exact isOpen_biInter_finset fun k _ ↦ (isOpen_discrete _).preimage (continuous_apply k)
  let Uτ : Set (ℕ → ℝ≥0) :=
    {τ' | (∀ k < K, 0 < τ' k) ∧
      ∀ k ≤ K, |(TauCeti.Probability.arrival Tseq k τ' : ℝ) -
        (TauCeti.Probability.arrival Tseq k τ : ℝ)| < δ}
  have hUτ_open : IsOpen Uτ := by
    have heq : Uτ =
        (⋂ k ∈ Finset.range K, (fun τ' : ℕ → ℝ≥0 ↦ τ' k) ⁻¹' Ioi 0) ∩
        (⋂ k ∈ Finset.range (K + 1),
          (fun τ' : ℕ → ℝ≥0 ↦
            |(TauCeti.Probability.arrival Tseq k τ' : ℝ) -
              (TauCeti.Probability.arrival Tseq k τ : ℝ)|) ⁻¹' Iio δ) := by
      ext τ'; simp [Uτ]
    rw [heq]
    exact (isOpen_biInter_finset fun k _ ↦ isOpen_Ioi.preimage (continuous_apply k)).inter
      (isOpen_biInter_finset fun k _ ↦ isOpen_Iio.preimage
        (continuous_abs.comp ((hcont_arr k).sub continuous_const)))
  have hnhds : Uy ×ˢ Uτ ∈ 𝓝 (y, τ) :=
    (hUy_open.prod hUτ_open).mem_nhds
      ⟨fun _ _ ↦ rfl, fun k _ ↦ hτ.1 k, fun k _ ↦ by simp [hδ]⟩
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with p hp hgood
  rcases p with ⟨y', τ'⟩
  rcases hp with ⟨hy', hτ'_pos, hτ'_arr⟩
  rcases hgood with ⟨-, hτ'_good⟩
  let a : ℕ → ℝ≥0 := fun k ↦ TauCeti.Probability.arrival Tseq k τ
  let b : ℕ → ℝ≥0 := fun k ↦ TauCeti.Probability.arrival Tseq k τ'
  have ha0 : a 0 = 0 := TauCeti.Probability.arrival_zero Tseq τ
  have hb0 : b 0 = 0 := TauCeti.Probability.arrival_zero Tseq τ'
  have ha_str : ∀ k < K, a k < a (k + 1) := fun k _ ↦ by
    dsimp only [a]; rw [TauCeti.Probability.arrival_succ]
    exact lt_add_of_pos_right _ (hτ.1 k)
  have hb_str : ∀ k < K, b k < b (k + 1) := fun k hk ↦ by
    dsimp only [b]; rw [TauCeti.Probability.arrival_succ]
    exact lt_add_of_pos_right _ (hτ'_pos k hk)
  have hTb : T < b K := by
    have hcloseK := hτ'_arr K le_rfl
    have h1 : (T : ℝ) + 1 < (a K : ℝ) := by exact_mod_cast harrK
    have h2 : |(b K : ℝ) - (a K : ℝ)| < 1 := hcloseK.trans_le (min_le_right ε 1)
    rw [← NNReal.coe_lt_coe]
    linarith [(abs_lt.mp h2).1]
  let γ := piecewiseTimeChange K b a hb0 ha0 hb_str ha_str
  refine ⟨γ, ?_⟩
  rw [SkorokhodSpace.skorokhodCostAt_lt_iff]
  refine ⟨(piecewiseTimeChange_timeDistortion_lt ha0 hb0 ha_str hb_str hδ hτ'_arr hTb).trans_le
    (min_le_left ε 1), ?_⟩
  have hdist0 : SkorokhodSpace.distSupAt (pureJumpPath y τ) (pureJumpPath y' τ') γ T ≤ 0 := by
    refine SkorokhodSpace.distSupAt_le fun t ht ↦ ?_
    obtain ⟨k, ⟨hkK, hbk, htb⟩, -⟩ := exists_unique_interval_lt hb0 hb_str (ht.trans_lt hTb)
    have hγ_mem : a k ≤ γ t ∧ γ t < a (k + 1) :=
      piecewiseMap_bounds hb0 hb_str ha_str hkK hbk htb
    have hrc_τ : TauCeti.Probability.renewalCountNat Tseq (γ t) τ = k :=
      (TauCeti.Probability.renewalCountNat_eq_iff hτ.2).mpr hγ_mem
    have hrc_τ' : TauCeti.Probability.renewalCountNat Tseq t τ' = k :=
      (TauCeti.Probability.renewalCountNat_eq_iff hτ'_good.2).mpr ⟨hbk, htb⟩
    have hyk : y' k = y k := hy' k hkK.le
    rw [pureJumpPath_apply_of_good y hτ, pureJumpPath_apply_of_good y' hτ'_good,
      hrc_τ, hrc_τ', hyk, dist_self]
  exact hdist0.trans_lt hε

/-- Continuity of `Function.uncurry pureJumpPath` on `Set.univ ×ˢ GoodJumpTimes`. -/
theorem continuousOn_pureJumpPath {S : Type*} [PseudoMetricSpace S] [DiscreteTopology S] :
    ContinuousOn (Function.uncurry (pureJumpPath (S := S))) (Set.univ ×ˢ GoodJumpTimes) :=
  fun ⟨y, _⟩ ⟨_, hτ⟩ ↦ continuousWithinAt_pureJumpPath y hτ

/-- Sequential convergence form of `continuousWithinAt_pureJumpPath`: if `y_n → y` in `ℕ → S`,
`τ_n → τ` in `ℕ → ℝ≥0` with `τ ∈ GoodJumpTimes`, and `τ_n ∈ GoodJumpTimes` eventually,
then `pureJumpPath (y_n) (τ_n) → pureJumpPath y τ` in `SkorokhodSpace S`. -/
theorem tendsto_pureJumpPath_of_eventually_good {S : Type*} [PseudoMetricSpace S]
    [DiscreteTopology S] {y : ℕ → S} {τ : ℕ → ℝ≥0} (hτ : τ ∈ GoodJumpTimes)
    {yn : ℕ → ℕ → S} {τn : ℕ → ℕ → ℝ≥0}
    (hy : Tendsto yn atTop (𝓝 y)) (hτn : Tendsto τn atTop (𝓝 τ))
    (hgood : ∀ᶠ n in atTop, τn n ∈ GoodJumpTimes) :
    Tendsto (fun n ↦ pureJumpPath (yn n) (τn n)) atTop (𝓝 (pureJumpPath y τ)) := by
  have hwithin : Tendsto (fun n ↦ (yn n, τn n)) atTop
      (𝓝[Set.univ ×ˢ GoodJumpTimes] (y, τ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy.prodMk_nhds hτn)
      (hgood.mono fun _ hn ↦ ⟨trivial, hn⟩)
  exact (continuousWithinAt_pureJumpPath y hτ).tendsto.comp hwithin

private lemma measurable_of_continuousOn_piecewise {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set X} (hA : MeasurableSet A) {f g : X → Y}
    (hf : ContinuousOn f A) (hg : Continuous g) [DecidablePred (· ∈ A)] :
    Measurable (fun x ↦ if x ∈ A then f x else g x) := by
  borelize Y
  refine Measurable.of_le_map <| MeasurableSpace.generateFrom_le fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
    (hU.preimage (continuousOn_iff_continuous_domRestrict.mp hf))
  let h : X → Y := fun x ↦ if x ∈ A then f x else g x
  have hpre : h ⁻¹' U = (V ∩ A) ∪ (g ⁻¹' U ∩ Aᶜ) := by
    ext x
    by_cases hx : x ∈ A
    · have hxV : x ∈ V ↔ f x ∈ U := by
        have := Set.ext_iff.mp hV_eq ⟨x, hx⟩
        simpa using this
      simp [h, hx, hxV]
    · simp [h, hx]
  change MeasurableSet (h ⁻¹' U)
  rw [hpre]
  exact (hV_open.measurableSet.inter hA).union ((hU.preimage hg).measurableSet.inter hA.compl)

/-- **Borel measurability of `Function.uncurry pureJumpPath`** into `SkorokhodSpace S` on any
second-countable discrete pseudometric space `S`. -/
@[fun_prop]
theorem measurable_pureJumpPath {S : Type*} [PseudoMetricSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S] :
    Measurable (Function.uncurry (pureJumpPath (S := S))) := by
  classical
  have hconst_s : Continuous (SkorokhodSpace.const : S → SkorokhodSpace S) :=
    continuous_of_discreteTopology
  have hconst_cont : Continuous (fun p : (ℕ → S) × (ℕ → ℝ≥0) ↦ SkorokhodSpace.const (p.1 0)) :=
    hconst_s.comp ((continuous_apply 0).comp continuous_fst)
  have heq : Function.uncurry (pureJumpPath (S := S)) = fun p ↦
      if p ∈ Set.univ ×ˢ GoodJumpTimes then Function.uncurry (pureJumpPath (S := S)) p
      else SkorokhodSpace.const (p.1 0) := by
    ext ⟨y, τ⟩ t
    by_cases hτ : τ ∈ GoodJumpTimes
    · simp [hτ]
    · simp [hτ, pureJumpPath_apply_of_not_good y hτ]
  rw [heq]
  exact measurable_of_continuousOn_piecewise (MeasurableSet.univ.prod measurableSet_goodJumpTimes)
    continuousOn_pureJumpPath hconst_cont

/-- Pointwise evaluation `x ↦ x t` on `SkorokhodSpace S` is Borel measurable into any measurable
space on a finite metric space `S`. -/
@[fun_prop]
theorem measurable_eval_skorokhodSpace {S : Type*} [Finite S] [MetricSpace S]
    [MeasurableSpace S] (t : ℝ≥0) :
    Measurable (fun x : SkorokhodSpace S ↦ x t) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  refine measurable_to_countable' fun s₀ ↦ ?_
  by_cases hcard : ∀ s : S, s = s₀
  · have hpre : (fun x : SkorokhodSpace S ↦ x t) ⁻¹' {s₀} = Set.univ := by
      ext x; simp [hcard (x t)]
    rw [hpre]; exact MeasurableSet.univ
  · push Not at hcard
    obtain ⟨s₁, hs₁⟩ := hcard
    have hne : (Finset.univ.erase s₀).Nonempty :=
      ⟨s₁, Finset.mem_erase.mpr ⟨hs₁, Finset.mem_univ _⟩⟩
    let d₀ : ℝ := (Finset.univ.erase s₀).inf' hne (fun s ↦ dist s s₀)
    have hd₀ : 0 < d₀ := (Finset.lt_inf'_iff hne).mpr fun s hs ↦
      dist_pos.mpr (Finset.ne_of_mem_erase hs)
    let g : S → ℝ := fun s ↦ if s = s₀ then 1 else 0
    have hg_lip : LipschitzWith (Real.toNNReal (1 / d₀)) g := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      by_cases hab : a = b
      · subst hab; simp
      · by_cases ha : a = s₀
        · have hb : b ≠ s₀ := fun hb0 ↦ hab (ha.trans hb0.symm)
          have hbd : d₀ ≤ dist b a := by
            rw [ha]
            exact Finset.inf'_le (fun s ↦ dist s s₀)
              (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩)
          have hga : g a = 1 := by simp [g, ha]
          have hgb : g b = 0 := by simp [g, hb]
          rw [hga, hgb, Real.dist_eq, sub_zero, abs_one, dist_comm, one_div,
            inv_mul_eq_div, one_le_div hd₀]
          exact hbd
        · by_cases hb : b = s₀
          · have had : d₀ ≤ dist a b := by
              rw [hb]
              exact Finset.inf'_le (fun s ↦ dist s s₀)
                (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
            have hga : g a = 0 := by simp [g, ha]
            have hgb : g b = 1 := by simp [g, hb]
            rw [hga, hgb, Real.dist_eq, zero_sub, abs_neg, abs_one, one_div,
              inv_mul_eq_div, one_le_div hd₀]
            exact had
          · have hga : g a = 0 := by simp [g, ha]
            have hgb : g b = 0 := by simp [g, hb]
            rw [hga, hgb, dist_self]; positivity
    have hcont : Continuous (SkorokhodSpace.map g hg_lip.continuous) :=
      SkorokhodSpace.continuous_map_of_lipschitzWith hg_lip
    have hmeas : Measurable (fun x : SkorokhodSpace S ↦ g (x t)) :=
      (SkorokhodSpace.measurable_eval t).comp hcont.measurable
    have hpre : (fun x : SkorokhodSpace S ↦ x t) ⁻¹' {s₀} =
        (fun x : SkorokhodSpace S ↦ g (x t)) ⁻¹' {1} := by
      ext x; by_cases hx : x t = s₀ <;> simp [g, hx]
    rw [hpre]
    exact hmeas (measurableSet_singleton 1)

end PureJumpPath

/-! ### 2. Canonical CTMC path law on `SkorokhodSpace S` via Poisson uniformization -/

section CTMCPathLaw

/-- Uniformization clock rate `maxDepartureRate Q + 1` for a finite-state Markov generator `Q`,
guaranteed to be strictly positive and to dominate all state departure rates. -/
noncomputable def ctmcClockRate {S : Type*} [Fintype S] [Nonempty S] (Q : Matrix S S ℝ) : ℝ := by
  classical
  exact Matrix.maxDepartureRate Q + 1

/-- Explicit formula `ctmcClockRate Q = Matrix.maxDepartureRate Q + 1` independent of the
`DecidableEq S` instance. -/
theorem ctmcClockRate_eq {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (Q : Matrix S S ℝ) :
    ctmcClockRate Q = Matrix.maxDepartureRate Q + 1 :=
  congrArg (fun d : DecidableEq S ↦ @Matrix.maxDepartureRate S _ d _ Q + 1) (Subsingleton.elim _ _)

/-- Strict positivity `0 < ctmcClockRate Q` for any Markov generator `Q`. -/
lemma ctmcClockRate_pos {S : Type*} [Fintype S] [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) : 0 < ctmcClockRate Q := by
  classical
  have h0 : 0 ≤ Matrix.maxDepartureRate Q := Matrix.maxDepartureRate_nonneg hQ.isMetzler
  rw [ctmcClockRate_eq Q]
  linarith

/-- `ctmcClockRate Q` dominates every state's departure rate (independent of the `DecidableEq`
instance on `S`). -/
lemma departureRate_le_ctmcClockRate {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (Q : Matrix S S ℝ) (i : S) :
    Matrix.departureRate Q i ≤ ctmcClockRate Q := by
  rw [ctmcClockRate_eq Q]
  linarith [Matrix.departureRate_le_maxDepartureRate Q i]

private lemma withExpClock {Λ : ℝ} (hΛ : 0 < Λ) {P : Prop}
    (h : [IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure Λ)] → P) : P :=
  @h (TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hΛ)

private lemma toMarkovKernel_pow_real_singleton {S : Type*} [Fintype S] [MetricSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [DecidableEq S]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (k : ℕ) (x y : S) :
    (((PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel hP) ^ k : Kernel S S) ∘ₘ
      Measure.dirac x).real {y} = (P ^ k) x y := by
  rw [PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel_pow hP,
    Measure.dirac_bind (Kernel.measurable _), measureReal_def,
    PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel_apply_singleton
      (PaperLib.ProbabilityTheory.IsStochasticMatrix.matrixPow hP k),
    ENNReal.toReal_ofReal
      ((PaperLib.ProbabilityTheory.IsStochasticMatrix.matrixPow hP k).nonneg x y)]

variable {S : Type*} [Fintype S] [Nonempty S] [MetricSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Canonical path law on `SkorokhodSpace S` of the continuous-time Markov chain with generator `Q`
and initial state `x₀`, constructed via Poisson uniformization at clock rate
`Λ = ctmcClockRate Q`. -/
noncomputable def ctmcPathLaw (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator) (x₀ : S) :
    Measure (SkorokhodSpace S) := by
  classical
  let Λ : ℝ := ctmcClockRate Q
  have hΛ : 0 < Λ := ctmcClockRate_pos hQ
  let P_Λ : Matrix S S ℝ := Matrix.uniformizedChain Q Λ
  have hP_Λ : IsStochasticMatrix P_Λ :=
    Matrix.isStochasticMatrix_uniformizedChain hQ hΛ (departureRate_le_ctmcClockRate Q)
  let μY : Measure (ℕ → S) :=
    TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
      (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel hP_Λ)
  let μτ : Measure (ℕ → ℝ≥0) :=
    Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure Λ
  exact (μY.prod μτ).map (Function.uncurry pureJumpPath)

/-- Explicit Poisson-uniformization pushforward representation of `ctmcPathLaw` under any
`DecidableEq S` instance and stochastic-matrix witness `hP`. -/
theorem ctmcPathLaw_eq_map_prod [DecidableEq S] (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (x₀ : S) (hP : IsStochasticMatrix (Matrix.uniformizedChain Q (ctmcClockRate Q))) :
    ctmcPathLaw Q hQ x₀ =
      ((TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel hP)).prod
        (Measure.infinitePi fun _ : ℕ ↦
          TauCeti.Probability.nnrealExpMeasure (ctmcClockRate Q))).map
        (Function.uncurry pureJumpPath) := by
  dsimp only [ctmcPathLaw]
  congr 3
  refine Kernel.ext fun a ↦ Measure.ext_iff_singleton.mpr fun b ↦ ?_
  simp only [PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel_apply_singleton]
  exact congrArg (fun d : DecidableEq S ↦
    ENNReal.ofReal (@Matrix.uniformizedChain S d Q (ctmcClockRate Q) a b))
    (Subsingleton.elim _ _)

/-- `ctmcPathLaw Q hQ x₀` is a probability measure on `SkorokhodSpace S`. -/
instance instIsProbabilityMeasureCtmcPathLaw (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (x₀ : S) : IsProbabilityMeasure (ctmcPathLaw Q hQ x₀) := by
  classical
  have hΛ : 0 < ctmcClockRate Q := ctmcClockRate_pos hQ
  have hP_Λ : IsStochasticMatrix (Matrix.uniformizedChain Q (ctmcClockRate Q)) :=
    Matrix.isStochasticMatrix_uniformizedChain hQ hΛ (departureRate_le_ctmcClockRate Q)
  refine withExpClock hΛ fun {_} ↦ ?_
  rw [ctmcPathLaw_eq_map_prod Q hQ x₀ hP_Λ]
  exact ⟨by rw [Measure.map_apply measurable_pureJumpPath MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

/-- Under `infinitePi (fun _ ↦ nnrealExpMeasure Λ)` (`Λ > 0`), almost every inter-arrival sequence
belongs to `GoodJumpTimes`. -/
theorem ae_goodJumpTimes_infinitePi_nnrealExpMeasure {Λ : ℝ} (hΛ : 0 < Λ) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure Λ),
      τ ∈ GoodJumpTimes := by
  refine withExpClock hΛ fun {_} ↦ ?_
  let r : ℝ≥0 := ⟨Λ, hΛ.le⟩
  have hr_coe : (r : ℝ) = Λ := rfl
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure Λ
  have hindep : iIndepFun (fun k (τ : ℕ → ℝ≥0) ↦ τ k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure Λ)
  have hlaw_1 : HasLaw (fun x : ℝ≥0 ↦ (x : ℝ)) (expMeasure r)
      (TauCeti.Probability.nnrealExpMeasure Λ) := by
    refine ⟨NNReal.continuous_coe.measurable.aemeasurable, ?_⟩
    rw [TauCeti.Probability.nnrealExpMeasure_def,
      Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable,
      hr_coe]
    have hae : ((fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Real.toNNReal) =ᵐ[expMeasure Λ] id := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure Λ] with x hx
      exact Real.coe_toNNReal x hx.le
    rw [Measure.map_congr hae, Measure.map_id]
  have hlaw : ∀ n : ℕ, HasLaw (fun τ : ℕ → ℝ≥0 ↦ (τ n : ℝ)) (expMeasure r) P := fun n ↦ by
    refine ⟨(NNReal.continuous_coe.measurable.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
    have hmap : P.map (fun τ : ℕ → ℝ≥0 ↦ τ n) = TauCeti.Probability.nnrealExpMeasure Λ :=
      Measure.infinitePi_map_eval _ n
    change (P.map (NNReal.toReal ∘ fun τ : ℕ → ℝ≥0 ↦ τ n)) = expMeasure r
    rw [← Measure.map_map NNReal.continuous_coe.measurable (measurable_pi_apply n), hmap,
      hlaw_1.map_eq]
  have hpos_all : ∀ᵐ τ ∂P, ∀ k : ℕ, 0 < τ k := by
    rw [ae_all_iff]
    intro k
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw k)] with τ hτ
    exact_mod_cast hτ
  have hnonexp : ∀ᵐ τ ∂P, τ ∈ NonexplosiveJumpTimes :=
    TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw
  filter_upwards [hpos_all, hnonexp] with τ h1 h2
  exact ⟨h1, h2⟩

/-- At `t = 0`, `ctmcPathLaw Q hQ x₀` starts at `Measure.dirac x₀`. -/
@[simp]
theorem ctmcPathLaw_map_eval_zero (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator) (x₀ : S) :
    (ctmcPathLaw Q hQ x₀).map (fun x ↦ x 0) = Measure.dirac x₀ := by
  classical
  have hΛ : 0 < ctmcClockRate Q := ctmcClockRate_pos hQ
  have hP_Λ : IsStochasticMatrix (Matrix.uniformizedChain Q (ctmcClockRate Q)) :=
    Matrix.isStochasticMatrix_uniformizedChain hQ hΛ (departureRate_le_ctmcClockRate Q)
  refine withExpClock hΛ fun {_} ↦ ?_
  have hcomp : ((fun x : SkorokhodSpace S ↦ x 0) ∘ Function.uncurry pureJumpPath) =
      (fun y : ℕ → S ↦ y 0) ∘ Prod.fst := by
    ext ⟨y, τ⟩; simp
  rw [ctmcPathLaw_eq_map_prod Q hQ x₀ hP_Λ,
    Measure.map_map (measurable_eval_skorokhodSpace 0) measurable_pureJumpPath, hcomp,
    ← Measure.map_map (measurable_pi_apply 0) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- **Marginal transition probability of `ctmcPathLaw`**: at every time `t : ℝ≥0`, the probability
that the CTMC started at `x₀` is at state `x` equals `NormedSpace.exp ((t : ℝ) • Q) x₀ x`. -/
theorem ctmcPathLaw_real_eval [DecidableEq S] (Q : Matrix S S ℝ) (hQ : Q.IsMarkovGenerator)
    (x₀ x : S) (t : ℝ≥0) :
    (ctmcPathLaw Q hQ x₀).real {w | w t = x} = NormedSpace.exp ((t : ℝ) • Q) x₀ x := by
  have hΛ : 0 < ctmcClockRate Q := ctmcClockRate_pos hQ
  refine withExpClock hΛ fun {_} ↦ ?_
  let Λ : ℝ := ctmcClockRate Q
  let r : ℝ≥0 := ⟨Λ, hΛ.le⟩
  have hP_Λ : IsStochasticMatrix (Matrix.uniformizedChain Q Λ) :=
    Matrix.isStochasticMatrix_uniformizedChain hQ hΛ (departureRate_le_ctmcClockRate Q)
  let μY : Measure (ℕ → S) :=
    TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
      (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel hP_Λ)
  let μτ : Measure (ℕ → ℝ≥0) :=
    Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (ctmcClockRate Q)
  let Tseq : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun k τ ↦ τ k
  have hindep : iIndepFun Tseq μτ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (ctmcClockRate Q))
  have hlaw_1 : HasLaw (fun u : ℝ≥0 ↦ (u : ℝ)) (expMeasure r)
      (TauCeti.Probability.nnrealExpMeasure (ctmcClockRate Q)) := by
    refine ⟨NNReal.continuous_coe.measurable.aemeasurable, ?_⟩
    rw [TauCeti.Probability.nnrealExpMeasure_def,
      Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    have hae : ((fun u : ℝ≥0 ↦ (u : ℝ)) ∘ Real.toNNReal) =ᵐ[expMeasure (ctmcClockRate Q)] id := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure (ctmcClockRate Q)] with u hu
      exact Real.coe_toNNReal u hu.le
    rw [Measure.map_congr hae, Measure.map_id]; rfl
  have hlaw : ∀ n : ℕ, HasLaw (fun τ : ℕ → ℝ≥0 ↦ (Tseq n τ : ℝ)) (expMeasure r) μτ := fun n ↦ by
    refine ⟨(NNReal.continuous_coe.measurable.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
    have hmap : μτ.map (Tseq n) = TauCeti.Probability.nnrealExpMeasure (ctmcClockRate Q) :=
      Measure.infinitePi_map_eval _ n
    change (μτ.map (NNReal.toReal ∘ Tseq n)) = expMeasure r
    rw [← Measure.map_map NNReal.continuous_coe.measurable (measurable_pi_apply n), hmap,
      hlaw_1.map_eq]
  have hmeas_ev : MeasurableSet {w : SkorokhodSpace S | w t = x} :=
    measurable_eval_skorokhodSpace t (measurableSet_singleton x)
  have hmap_apply : (ctmcPathLaw Q hQ x₀) {w | w t = x} =
      (μY.prod μτ) {p | pureJumpPath p.1 p.2 t = x} := by
    rw [ctmcPathLaw_eq_map_prod Q hQ x₀ hP_Λ,
      Measure.map_apply measurable_pureJumpPath hmeas_ev]
    rfl
  have hae_good : ∀ᵐ p : (ℕ → S) × (ℕ → ℝ≥0) ∂(μY.prod μτ), p.2 ∈ GoodJumpTimes :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_goodJumpTimes_infinitePi_nnrealExpMeasure hΛ)
  have hae_set : ({p : (ℕ → S) × (ℕ → ℝ≥0) | pureJumpPath p.1 p.2 t = x} : Set _) =ᵐ[μY.prod μτ]
      {p | p.1 (TauCeti.Probability.renewalCountNat Tseq t p.2) = x} := by
    filter_upwards [hae_good] with p hp
    exact ⟨fun h ↦ by rwa [pureJumpPath_apply_of_good p.1 hp t] at h,
      fun h ↦ by rwa [pureJumpPath_apply_of_good p.1 hp t]⟩
  have hmeas_rc : Measurable (TauCeti.Probability.renewalCountNat Tseq t) :=
    TauCeti.Probability.measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) t
  have hdecomp : ({p : (ℕ → S) × (ℕ → ℝ≥0) |
        p.1 (TauCeti.Probability.renewalCountNat Tseq t p.2) = x} : Set _) =
      ⋃ n : ℕ, ({y : ℕ → S | y n = x} ×ˢ {τ : ℕ → ℝ≥0 |
        TauCeti.Probability.renewalCountNat Tseq t τ = n}) := by
    ext ⟨y, τ⟩; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      ({y : ℕ → S | y n = x} ×ˢ {τ : ℕ → ℝ≥0 |
        TauCeti.Probability.renewalCountNat Tseq t τ = n})) := fun m n hmn ↦
    Set.disjoint_prod.mpr <| Or.inr <| Disjoint.preimage _ (disjoint_singleton.mpr hmn)
  have hmeas_rect : ∀ n : ℕ, MeasurableSet
      ({y : ℕ → S | y n = x} ×ˢ {τ : ℕ → ℝ≥0 |
        TauCeti.Probability.renewalCountNat Tseq t τ = n}) := fun n ↦ by
    have h1 : MeasurableSet ((fun y : ℕ → S ↦ y n) ⁻¹' {x}) :=
      (measurable_pi_apply n) (measurableSet_singleton x)
    have h2 : MeasurableSet (TauCeti.Probability.renewalCountNat Tseq t ⁻¹' {n}) :=
      hmeas_rc (measurableSet_singleton n)
    exact h1.prod h2
  have hsum_enn : (ctmcPathLaw Q hQ x₀) {w | w t = x} =
      ∑' n : ℕ, μY {y | y n = x} * μτ {τ | TauCeti.Probability.renewalCountNat Tseq t τ = n} := by
    rw [hmap_apply, measure_congr hae_set, hdecomp, measure_iUnion hdisj hmeas_rect]
    congr 1; ext n; exact Measure.prod_prod _ _
  have hY_real : ∀ n : ℕ, μY.real {y | y n = x} = (Matrix.uniformizedChain Q Λ ^ n) x₀ x :=
    fun n ↦ by
      have hm : μY ((fun y : ℕ → S ↦ y n) ⁻¹' {x}) = (μY.map (fun y ↦ y n)) {x} :=
        (Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton x)).symm
      rw [measureReal_def, show ({y : ℕ → S | y n = x} : Set (ℕ → S)) =
        (fun y : ℕ → S ↦ y n) ⁻¹' {x} from rfl, hm, ← measureReal_def,
        Measure.markovChainLaw_map_eval]
      exact toMarkovKernel_pow_real_singleton _ hP_Λ n x₀ x
  have hτ_real : ∀ n : ℕ,
      μτ.real {τ | TauCeti.Probability.renewalCountNat Tseq t τ = n} =
        Real.exp (-(Λ * (t : ℝ))) * (Λ * (t : ℝ)) ^ n / (n.factorial : ℝ) := fun n ↦ by
    have h := TauCeti.Probability.measureReal_renewalCountNat_eq_of_expMeasure
      hindep hlaw t n
    exact h
  have hhasSum := Matrix.hasSum_exp_smul_uniformizedChain_apply Q hΛ.ne' (t : ℝ) x₀ x
  rw [measureReal_def, hsum_enn, ENNReal.tsum_toReal_eq (fun n ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  have hterm : (fun n : ℕ ↦
      (μY {y | y n = x} * μτ {τ | TauCeti.Probability.renewalCountNat Tseq t τ = n}).toReal) =
      fun n : ℕ ↦ Real.exp (-(Λ * (t : ℝ))) * ((Λ * (t : ℝ)) ^ n / (n.factorial : ℝ)) *
        (Matrix.uniformizedChain Q Λ ^ n) x₀ x := by
    ext n
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hY_real n, hτ_real n]
    ring
  rw [hterm]
  exact hhasSum.tsum_eq

end CTMCPathLaw

end ProbabilityTheory
