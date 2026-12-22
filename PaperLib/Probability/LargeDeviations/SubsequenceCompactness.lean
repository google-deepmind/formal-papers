/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.LargeDeviations.Dirac

/-!
# Large Deviation Subsequence Compactness, Rate Upgrade, and Closed-Support Contraction

This module establishes subsequence compactness, Cantor diagonal extraction, subsequence-uniqueness
rate upgrades, and injective / closed-support contraction tools extending `TauCeti.Probability`
(`PaperLib.Probability.LargeDeviations.Basic`,
`PaperLib.Probability.LargeDeviations.SequentialSpeed`, and
`TauCeti.Probability.LargeDeviations.Contraction`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Subsequence preservation**: `TauCeti.Probability.HasWeakLDP.comp_tendsto`,
  `TauCeti.Probability.HasWeakLDP.comp_strictMono`, `TauCeti.Probability.HasLDP.comp_tendsto`,
  `TauCeti.Probability.HasLDP.comp_strictMono`,
  `TauCeti.Probability.IsExponentiallyTight.comp_tendsto`, and
  `TauCeti.Probability.IsExponentiallyTight.comp_strictMono` preserve weak/full LDPs and
  exponential tightness under filter pushforwards and strictly monotone subsequences.
- **Diagonal extraction and second-countable weak-LDP compactness**:
  `EReal.exists_strictMono_tendsto` extracts a coordinatewise convergent subsequence from any double
  sequence in `EReal`, and `ProbabilityTheory.exists_subseq_hasWeakLDP` extracts a weak-LDP
  subsequence from any sub-probability sequence on a second-countable space at speed `ε → 0`.
- **Exponential-tightness extraction and uniqueness upgrade**:
  `ProbabilityTheory.exists_subseq_hasLDP_of_isExponentiallyTight` extracts a full good-rate LDP
  subsequence under exponential tightness on a second-countable Hausdorff space, and
  `ProbabilityTheory.isGoodRateFunction_of_forall_subseq_hasLDP`,
  `ProbabilityTheory.hasLDP_of_forall_subseq_hasGoodLDP`,
  `ProbabilityTheory.hasLDP_of_forall_subseq_hasLDP`, and
  `ProbabilityTheory.hasLDP_of_forall_comp_hasLDP` upgrade unique subsequential rate limits to a
  full good-rate LDP for the whole sequence.
- **Injective contraction, closed-support restriction, and weak closedness**:
  `ProbabilityTheory.contractedRate_apply_of_injective`,
  `ProbabilityTheory.contractedRate_eq_top_of_notMem_range`,
  `ProbabilityTheory.contractedRate_eq_extend_of_injective`,
  `ProbabilityTheory.isGoodRateFunction_extend_of_injective`,
  `TauCeti.Probability.HasLDP.map_injective`, `TauCeti.Probability.HasLDP.map_of_injective_eq`,
  `TauCeti.Probability.HasLDP.map_of_isClosedEmbedding`,
  `ProbabilityTheory.eq_top_of_notMem_of_hasLDP`,
  `TauCeti.Probability.HasLDP.comap_subtype_of_isClosed`,
  `MeasureTheory.isClosed_setOf_probabilityMeasure_le_apply`, and
  `MeasureTheory.isClosed_setOf_probabilityMeasure_apply_eq_one`.
- **Non-vacuity and sharpness examples on `ℝ`**:
  `ProbabilityTheory.not_exists_hasLDP_oscillatingDiracMeasure`,
  `ProbabilityTheory.isExponentiallyTight_evenOddDirac_real`,
  `ProbabilityTheory.hasLDP_evenOddDirac_real_even`,
  `ProbabilityTheory.hasLDP_evenOddDirac_real_odd`,
  `ProbabilityTheory.not_exists_hasLDP_evenOddDirac_real`,
  `ProbabilityTheory.hasLDP_dirac_real_of_forall_subseq`,
  `ProbabilityTheory.hasLDP_map_subtypeVal_Ici_zero`, and
  `MeasureTheory.isClosed_setOf_probabilityMeasure_Ici_zero_eq_one`.

## References

- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  New York, 1998, Lemma 4.1.5, Theorem 4.1.11, and Lemma 4.1.23,
  doi:10.1007/978-1-4612-5320-4.
- P. Dupuis and R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  Wiley, New York, 1997, doi:10.1002/9781118165904.
- F. Rassoul-Agha and T. Seppäläinen, *A Course on Large Deviations with an Introduction to Gibbs
  Measures*, Graduate Studies in Mathematics 162, American Mathematical Society, Providence, 2015,
  doi:10.1090/gsm/162.
* Rangel Baldasso, Roberto I. Oliveira, Alan Pereira, Guilherme Reis, *A proof of Sanov's
  Theorem via discretizations*, arXiv:2112.04280 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Subsequence Preservation -/

section SubsequencePreservation

variable {ι ι' X : Type*} [TopologicalSpace X] [MeasurableSpace X]

namespace TauCeti.Probability.HasWeakLDP

/-- Pullback of a weak large deviation principle along any map `φ : ι' → ι` pushing `l'` into
`l`. -/
theorem comp_tendsto {l' : Filter ι'} {l : Filter ι} {φ : ι' → ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasWeakLDP l ε μ I) (hφ : Tendsto φ l' l) :
    HasWeakLDP l' (ε ∘ φ) (μ ∘ φ) I where
  lowerSemicontinuous := h.lowerSemicontinuous
  lower_bound G hG := (h.lower_bound G hG).trans hφ.liminf_le_liminf_comp
  upper_bound K hK := hφ.limsup_comp_le_limsup.trans (h.upper_bound K hK)

/-- Restriction of a sequential weak large deviation principle along a strictly monotone
subsequence `φ : ℕ → ℕ`. -/
theorem comp_strictMono {φ : ℕ → ℕ} {ε : ℕ → ℝ≥0} {μ : ℕ → Measure X}
    {I : X → ℝ≥0∞} (h : HasWeakLDP atTop ε μ I) (hφ : StrictMono φ) :
    HasWeakLDP atTop (ε ∘ φ) (μ ∘ φ) I :=
  h.comp_tendsto hφ.tendsto_atTop

end TauCeti.Probability.HasWeakLDP

namespace TauCeti.Probability.HasLDP

/-- Pullback of a full large deviation principle along any map `φ : ι' → ι` pushing `l'` into
`l`. -/
theorem comp_tendsto {l' : Filter ι'} {l : Filter ι} {φ : ι' → ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) (hφ : Tendsto φ l' l) :
    HasLDP l' (ε ∘ φ) (μ ∘ φ) I where
  lowerSemicontinuous := h.lowerSemicontinuous
  lower_bound G hG := (h.lower_bound G hG).trans hφ.liminf_le_liminf_comp
  upper_bound F hF := hφ.limsup_comp_le_limsup.trans (h.upper_bound F hF)

/-- Restriction of a sequential full large deviation principle along a strictly monotone
subsequence `φ : ℕ → ℕ`. -/
theorem comp_strictMono {φ : ℕ → ℕ} {ε : ℕ → ℝ≥0} {μ : ℕ → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP atTop ε μ I) (hφ : StrictMono φ) :
    HasLDP atTop (ε ∘ φ) (μ ∘ φ) I :=
  h.comp_tendsto hφ.tendsto_atTop

end TauCeti.Probability.HasLDP

namespace TauCeti.Probability.IsExponentiallyTight

/-- Pullback of exponential tightness along any map `φ : ι' → ι` pushing `l'` into `l`. -/
theorem comp_tendsto {l' : Filter ι'} {l : Filter ι} {φ : ι' → ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} (h : IsExponentiallyTight l ε μ) (hφ : Tendsto φ l' l) :
    IsExponentiallyTight l' (ε ∘ φ) (μ ∘ φ) := by
  rw [isExponentiallyTight_def] at h ⊢
  intro M
  obtain ⟨K, hK, hKc⟩ := h M
  exact ⟨K, hK, hφ.limsup_comp_le_limsup.trans_lt hKc⟩

/-- Restriction of sequential exponential tightness along a strictly monotone subsequence
`φ : ℕ → ℕ`. -/
theorem comp_strictMono {φ : ℕ → ℕ} {ε : ℕ → ℝ≥0} {μ : ℕ → Measure X}
    (h : IsExponentiallyTight atTop ε μ) (hφ : StrictMono φ) :
    IsExponentiallyTight atTop (ε ∘ φ) (μ ∘ φ) :=
  h.comp_tendsto hφ.tendsto_atTop

end TauCeti.Probability.IsExponentiallyTight

end SubsequencePreservation

/-! ### Cantor Diagonal Extraction and Second-Countable Weak-LDP Compactness -/

namespace EReal

open Filter Topology

/-- **Cantor diagonal subsequence extraction in `EReal`.** Every double sequence `u : ℕ → ℕ → EReal`
admits a strictly monotone subsequence `φ : ℕ → ℕ` such that `n ↦ u k (φ n)` converges in `EReal`
for every `k : ℕ`. -/
theorem exists_strictMono_tendsto (u : ℕ → ℕ → EReal) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k : ℕ, ∃ L : EReal, Tendsto (fun n ↦ u k (φ n)) atTop (𝓝 L) := by
  let x : ℕ → (ℕ → EReal) := fun n k ↦ u k n
  obtain ⟨L, φ, hφ, htend⟩ := CompactSpace.tendsto_subseq x
  exact ⟨φ, hφ, fun k ↦ ⟨L k, (tendsto_pi_nhds.1 htend) k⟩⟩

end EReal

namespace ProbabilityTheory

section WeakLDPCompactness

private lemma mul_log_measure_nonpos {X : Type*} [MeasurableSpace X]
    (c : ℝ≥0) {μ : Measure X} (hμ : μ Set.univ ≤ 1) (s : Set X) :
    ((c : ℝ) : EReal) * ENNReal.log (μ s) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 c.coe_nonneg)
    (ENNReal.log_le_zero_iff.2 ((measure_mono (Set.subset_univ s)).trans hμ))

private lemma eventually_mul_log_eq_bot {ι X : Type*} [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} {s : Set X} (hs : ∀ i, μ i s = 0) :
    (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i s)) =ᶠ[l] fun _ ↦ (⊥ : EReal) :=
  hε_pos.mono fun i hi ↦ by
    simp only [hs i, ENNReal.log_zero]
    exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hi))

/-- **Weak-LDP compactness on second-countable spaces.** Any sequence of sub-probability measures
`μ n` (`μ n univ ≤ 1`) on a second-countable topological measurable space `X` at speed `ε n → 0`
with `∀ᶠ n, 0 < ε n` admits a strictly monotone subsequence `φ` and a lower semicontinuous rate
function `I : X → ℝ≥0∞` satisfying `HasWeakLDP atTop (ε ∘ φ) (μ ∘ φ) I`. -/
theorem exists_subseq_hasWeakLDP {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {μ : ℕ → Measure X} (hμ : ∀ n, μ n Set.univ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ I : X → ℝ≥0∞, HasWeakLDP atTop (ε ∘ φ) (μ ∘ φ) I := by
  classical
  -- Step 1: Extract a subsequence converging on every element of a countable basis `B`.
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis X
  let u : ℕ → ℕ → EReal := fun k n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n (B k))
  obtain ⟨φ, hφ, hconv⟩ := EReal.exists_strictMono_tendsto u
  choose L hL using hconv
  -- Step 2: Define the candidate rate `I` and verify lower semicontinuity.
  let I : X → ℝ≥0∞ := fun x ↦ ⨆ k : ℕ, (B k).indicator (fun _ ↦ (-L k).toENNReal) x
  have hL_nonpos : ∀ k : ℕ, L k ≤ 0 := fun k ↦
    le_of_tendsto (hL k) (Eventually.of_forall fun n ↦
      mul_log_measure_nonpos (ε (φ n)) (hμ (φ n)) (B k))
  have hI_lsc : LowerSemicontinuous I :=
    lowerSemicontinuous_iSup fun k ↦
      (hB.isOpen (Set.mem_range_self k)).lowerSemicontinuous_indicator bot_le
  -- Step 3: Verify the open-set lower bound via basic open neighborhoods.
  have hlow : ∀ G : Set X, IsOpen G →
      -(↑(sInf (I '' G)) : EReal) ≤
        liminf (fun n ↦ (((ε ∘ φ) n : ℝ) : EReal) * ENNReal.log ((μ ∘ φ) n G)) atTop := by
    intro G hG
    have hle0 :
        liminf (fun n ↦ (((ε ∘ φ) n : ℝ) : EReal) * ENNReal.log ((μ ∘ φ) n G)) atTop ≤ 0 :=
      (liminf_le_liminf (Eventually.of_forall fun n ↦
        mul_log_measure_nonpos (ε (φ n)) (hμ (φ n)) G)).trans_eq (liminf_const 0)
    rw [EReal.neg_le, ← EReal.coe_toENNReal (EReal.neg_nonneg.2 hle0),
      EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_sInf ?_
    rintro _ ⟨x, hxG, rfl⟩
    obtain ⟨_, ⟨k, rfl⟩, hxBk, hkG⟩ := hB.isOpen_iff.1 hG x hxG
    have hLk_le : L k ≤
        liminf (fun n ↦ (((ε ∘ φ) n : ℝ) : EReal) * ENNReal.log ((μ ∘ φ) n G)) atTop :=
      (hL k).liminf_eq.symm.trans_le (liminf_le_liminf (Eventually.of_forall fun n ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hkG))
          (EReal.coe_nonneg.2 (ε (φ n)).coe_nonneg)))
    refine (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hLk_le)).trans ?_
    refine (Set.indicator_of_mem hxBk (fun _ ↦ (-L k).toENNReal)).symm.le.trans ?_
    exact le_iSup (fun m ↦ (B m).indicator (fun _ ↦ (-L m).toENNReal) x) k
  -- Step 4: Verify the compact-set upper bound via finite subcovers and largest-term principle.
  have hup : ∀ K : Set X, IsCompact K →
      limsup (fun n ↦ (((ε ∘ φ) n : ℝ) : EReal) * ENNReal.log ((μ ∘ φ) n K)) atTop ≤
        -(↑(sInf (I '' K)) : EReal) := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · have hEq := eventually_mul_log_eq_bot (ε := ε ∘ φ) (hφ.tendsto_atTop.eventually hε_pos)
        (μ := μ ∘ φ) (s := ∅) fun _ ↦ measure_empty
      rw [limsup_congr hEq, limsup_const_bot]
      exact bot_le
    · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
      rcases lt_or_ge (-z) 0 with hzn | hz0
      · have hle0 :
            limsup (fun n ↦
              (((ε ∘ φ) n : ℝ) : EReal) * ENNReal.log ((μ ∘ φ) n K)) atTop ≤ 0 :=
          (limsup_le_limsup (Eventually.of_forall fun n ↦
            mul_log_measure_nonpos (ε (φ n)) (hμ (φ n)) K)).trans_eq (limsup_const 0)
        exact hle0.trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le
      · have hrz : ENNReal.ofReal (-z) < sInf (I '' K) := by
          rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hz0,
            EReal.coe_neg]
          simpa using EReal.neg_lt_neg_iff.2 hz
        have hcover : ∀ x : K, ∃ k : ℕ, (x : X) ∈ B k ∧ L k ≤ (z : EReal) := fun x ↦ by
          have hlt_x : ENNReal.ofReal (-z) < I x :=
            hrz.trans_le (sInf_le (Set.mem_image_of_mem _ x.property))
          obtain ⟨k, hk⟩ := lt_iSup_iff.1 hlt_x
          have hxBk : (x : X) ∈ B k := by
            by_contra hnot
            rw [Set.indicator_of_notMem hnot] at hk
            exact not_lt_bot hk
          have hLlt : ENNReal.ofReal (-z) < (-L k).toENNReal := by
            simpa [Set.indicator_of_mem hxBk] using hk
          have hcoe := EReal.coe_ennreal_lt_coe_ennreal_iff.2 hLlt
          rw [EReal.coe_toENNReal (EReal.neg_nonneg.2 (hL_nonpos k)), EReal.coe_ennreal_ofReal,
            max_eq_left hz0, EReal.coe_neg] at hcoe
          exact ⟨k, hxBk, (EReal.neg_lt_neg_iff.1 (by simpa using hcoe)).le⟩
        choose k hk_mem hk_le using hcover
        obtain ⟨s, hscover⟩ := hK.elim_finite_subcover (fun x : K ↦ B (k x))
          (fun x ↦ hB.isOpen (Set.mem_range_self (k x)))
          (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hk_mem ⟨x, hx⟩⟩)
        have hsne : s.Nonempty := by
          obtain ⟨x, hx⟩ := hKne
          obtain ⟨y, hy⟩ := Set.mem_iUnion₂.1 (hscover hx)
          exact ⟨y, hy.1⟩
        have hεφ : Tendsto (ε ∘ φ) atTop (𝓝 0) := hε.comp hφ.tendsto_atTop
        refine ((limsup_le_limsup (Eventually.of_forall fun n ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hscover))
            (EReal.coe_nonneg.2 (ε (φ n)).coe_nonneg))).trans_eq
          (limsup_mul_log_measure_biUnion_finset_of_nonempty hεφ (μ ∘ φ) hsne
            (fun x : K ↦ B (k x)))).trans ?_
        exact Finset.sup_le fun x _ ↦ (hL (k x)).limsup_eq.le.trans (hk_le x)
  exact ⟨φ, hφ, I, hI_lsc, hlow, hup⟩

end WeakLDPCompactness

/-! ### Exponential-Tightness Full-LDP Subsequence Extraction and Uniqueness Upgrade -/

section SubsequenceUpgrade

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [T2Space X]
  [MeasurableSpace X]

/-- **Full-LDP subsequence extraction under exponential tightness.** On a second-countable
Hausdorff measurable space, if `μ` (`μ n univ ≤ 1`) is exponentially tight at speed `ε → 0` with
`∀ᶠ n, 0 < ε n`, then every strictly monotone subsequence `φ₀ : ℕ → ℕ` admits a further strictly
monotone subsequence `ψ : ℕ → ℕ` and a good rate function `I` satisfying
`HasLDP atTop (ε ∘ φ₀ ∘ ψ) (μ ∘ φ₀ ∘ ψ) I`. -/
theorem exists_subseq_hasLDP_of_isExponentiallyTight {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {μ : ℕ → Measure X}
    (hμ : ∀ n, μ n Set.univ ≤ 1) (ht : IsExponentiallyTight atTop ε μ) {φ₀ : ℕ → ℕ}
    (hφ₀ : StrictMono φ₀) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ I : X → ℝ≥0∞,
      IsGoodRateFunction I ∧ HasLDP atTop (ε ∘ φ₀ ∘ ψ) (μ ∘ φ₀ ∘ ψ) I := by
  have hε₀ : Tendsto (ε ∘ φ₀) atTop (𝓝 0) := hε.comp hφ₀.tendsto_atTop
  have hε₀_pos : ∀ᶠ n in atTop, 0 < (ε ∘ φ₀) n := hφ₀.tendsto_atTop.eventually hε_pos
  obtain ⟨ψ, hψ, I, hw⟩ := exists_subseq_hasWeakLDP hε₀ hε₀_pos (fun n ↦ hμ (φ₀ n))
  have hcomp : StrictMono (φ₀ ∘ ψ) := hφ₀.comp hψ
  have ht_sub : IsExponentiallyTight atTop (ε ∘ φ₀ ∘ ψ) (μ ∘ φ₀ ∘ ψ) :=
    ht.comp_strictMono hcomp
  have hε_sub : Tendsto (ε ∘ φ₀ ∘ ψ) atTop (𝓝 0) := hε.comp hcomp.tendsto_atTop
  exact ⟨ψ, hψ, I, hw.isGoodRateFunction_of_isExponentiallyTight ht_sub,
    hw.hasLDP_of_isExponentiallyTight hε_sub ht_sub⟩

/-- **Goodness of a unique subsequential rate limit.** Under the hypotheses of
`exists_subseq_hasLDP_of_isExponentiallyTight`, if every strictly monotone subsequence satisfying
a good-rate `HasLDP` has rate `I₀`, then `I₀` is a good rate function. -/
theorem isGoodRateFunction_of_forall_subseq_hasLDP {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {μ : ℕ → Measure X}
    (hμ : ∀ n, μ n Set.univ ≤ 1) (ht : IsExponentiallyTight atTop ε μ) {I₀ : X → ℝ≥0∞}
    (huniq : ∀ (φ : ℕ → ℕ) (I : X → ℝ≥0∞),
      StrictMono φ → IsGoodRateFunction I → HasLDP atTop (ε ∘ φ) (μ ∘ φ) I → I = I₀) :
    IsGoodRateFunction I₀ := by
  obtain ⟨ψ, hψ, I, hI_good, hI_ldp⟩ :=
    exists_subseq_hasLDP_of_isExponentiallyTight hε hε_pos hμ ht strictMono_id
  exact (huniq ψ I hψ hI_good hI_ldp) ▸ hI_good

/-- **Full-LDP upgrade from unique good-rate subsequential limits.** If `μ` is exponentially tight
(`μ n univ ≤ 1`, `ε → 0`, `∀ᶠ n, 0 < ε n`) on a second-countable Hausdorff measurable space and
every strictly monotone subsequence satisfying `HasLDP` with a good rate function has rate `I₀`,
then `HasLDP atTop ε μ I₀`. -/
theorem hasLDP_of_forall_subseq_hasGoodLDP {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {μ : ℕ → Measure X}
    (hμ : ∀ n, μ n Set.univ ≤ 1) (ht : IsExponentiallyTight atTop ε μ) {I₀ : X → ℝ≥0∞}
    (huniq : ∀ (φ : ℕ → ℕ) (I : X → ℝ≥0∞),
      StrictMono φ → IsGoodRateFunction I → HasLDP atTop (ε ∘ φ) (μ ∘ φ) I → I = I₀) :
    HasLDP atTop ε μ I₀ where
  lowerSemicontinuous :=
    (isGoodRateFunction_of_forall_subseq_hasLDP hε hε_pos hμ ht huniq).lowerSemicontinuous
  lower_bound G hG := by
    by_contra hnot
    obtain ⟨r, hr_inf, hr_rate⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
    have hfreq : ∃ᶠ n in atTop, ((ε n : ℝ) : EReal) * ENNReal.log (μ n G) < (r : EReal) :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hr_inf
    obtain ⟨φ, hφ, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨ψ, hψ, I, hI_good, hI_ldp⟩ :=
      exists_subseq_hasLDP_of_isExponentiallyTight hε hε_pos hμ ht hφ
    have hI_eq : I = I₀ := huniq (φ ∘ ψ) I (hφ.comp hψ) hI_good hI_ldp
    have hlow_sub := hI_eq ▸ hI_ldp.lower_bound G hG
    have hlim_le : liminf (fun n ↦
        (((ε ∘ φ ∘ ψ) n : ℝ) : EReal) * ENNReal.log ((μ ∘ φ ∘ ψ) n G)) atTop ≤ (r : EReal) :=
      (liminf_le_liminf (Eventually.of_forall fun n ↦ (hφ_lt (ψ n)).le)).trans_eq
        (liminf_const (r : EReal))
    exact (hr_rate.trans_le (hlow_sub.trans hlim_le)).false
  upper_bound F hF := by
    by_contra hnot
    obtain ⟨r, hr_rate, hr_sup⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
    have hfreq : ∃ᶠ n in atTop, (r : EReal) < ((ε n : ℝ) : EReal) * ENNReal.log (μ n F) :=
      frequently_lt_of_lt_limsup (by isBoundedDefault) hr_sup
    obtain ⟨φ, hφ, hφ_gt⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨ψ, hψ, I, hI_good, hI_ldp⟩ :=
      exists_subseq_hasLDP_of_isExponentiallyTight hε hε_pos hμ ht hφ
    have hI_eq : I = I₀ := huniq (φ ∘ ψ) I (hφ.comp hψ) hI_good hI_ldp
    have hup_sub := hI_eq ▸ hI_ldp.upper_bound F hF
    have hle_lim : (r : EReal) ≤ limsup (fun n ↦
        (((ε ∘ φ ∘ ψ) n : ℝ) : EReal) * ENNReal.log ((μ ∘ φ ∘ ψ) n F)) atTop :=
      (limsup_const (r : EReal)).symm.trans_le
        (limsup_le_limsup (Eventually.of_forall fun n ↦ (hφ_gt (ψ n)).le))
    exact (hr_rate.trans_le (hle_lim.trans hup_sub)).false

/-- **Full-LDP upgrade from unique subsequential rate functions.** If every strictly monotone
subsequence satisfying `HasLDP atTop (ε ∘ φ) (μ ∘ φ) I` must satisfy `I = I₀`, then
`HasLDP atTop ε μ I₀` (and `I₀` is automatically a good rate function). -/
theorem hasLDP_of_forall_subseq_hasLDP {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {μ : ℕ → Measure X}
    (hμ : ∀ n, μ n Set.univ ≤ 1) (ht : IsExponentiallyTight atTop ε μ) {I₀ : X → ℝ≥0∞}
    (huniq : ∀ (φ : ℕ → ℕ) (I : X → ℝ≥0∞),
      StrictMono φ → HasLDP atTop (ε ∘ φ) (μ ∘ φ) I → I = I₀) :
    HasLDP atTop ε μ I₀ :=
  hasLDP_of_forall_subseq_hasGoodLDP hε hε_pos hμ ht fun φ I hφ _ h ↦ huniq φ I hφ h

/-- **Full-LDP upgrade from uniqueness across arbitrary reindexings.** Variant of
`hasLDP_of_forall_subseq_hasLDP` accepting `∀ φ I, HasLDP atTop (ε ∘ φ) (μ ∘ φ) I → I = I₀`. -/
theorem hasLDP_of_forall_comp_hasLDP {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n) {μ : ℕ → Measure X}
    (hμ : ∀ n, μ n Set.univ ≤ 1) (ht : IsExponentiallyTight atTop ε μ) {I₀ : X → ℝ≥0∞}
    (huniq : ∀ (φ : ℕ → ℕ) (I : X → ℝ≥0∞), HasLDP atTop (ε ∘ φ) (μ ∘ φ) I → I = I₀) :
    HasLDP atTop ε μ I₀ :=
  hasLDP_of_forall_subseq_hasLDP hε hε_pos hμ ht fun φ I _ h ↦ huniq φ I h

end SubsequenceUpgrade

/-! ### Injective Continuous Contraction and Closed-Support Extension -/

section InjectiveContraction

/-- For an injective map `f : Y → X`, `contractedRate f J` recovers `J y` at `f y`. -/
theorem contractedRate_apply_of_injective {Y X : Type*} {f : Y → X}
    (hinj : Function.Injective f) (J : Y → ℝ≥0∞) (y : Y) :
    contractedRate f J (f y) = J y := by
  refine le_antisymm contractedRate_le (le_contractedRate_iff.2 fun y' hy' ↦ ?_)
  exact (congrArg J (hinj hy')).symm.le

/-- Outside the range of `f : Y → X`, `contractedRate f J` equals `⊤`. -/
theorem contractedRate_eq_top_of_notMem_range {Y X : Type*} {f : Y → X} (J : Y → ℝ≥0∞)
    {x : X} (hx : x ∉ Set.range f) :
    contractedRate f J x = ⊤ :=
  eq_top_iff.2 (le_contractedRate_iff.2 fun y hy ↦ absurd ⟨y, hy⟩ hx)

/-- When `f : Y → X` is injective, `contractedRate f J` coincides with the extension of `J` by
`⊤` outside `Set.range f`. -/
theorem contractedRate_eq_extend_of_injective {Y X : Type*} {f : Y → X}
    (hinj : Function.Injective f) (J : Y → ℝ≥0∞) :
    contractedRate f J = Function.extend f J (fun _ ↦ ⊤) := by
  ext x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    rw [contractedRate_apply_of_injective hinj J y, hinj.extend_apply]
  · rw [contractedRate_eq_top_of_notMem_range J hx,
      Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx ⟨y, hy⟩]

/-- Extending a good rate function `J : Y → ℝ≥0∞` by `⊤` outside the range of a continuous
injection `f : Y → X` into a Hausdorff space `X` yields a good rate function on `X`. -/
theorem isGoodRateFunction_extend_of_injective {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] [T2Space X] {f : Y → X} {J : Y → ℝ≥0∞} (hJ : IsGoodRateFunction J)
    (hf : Continuous f) (hinj : Function.Injective f) :
    IsGoodRateFunction (Function.extend f J (fun _ ↦ ⊤)) := by
  rw [← contractedRate_eq_extend_of_injective hinj]
  exact hJ.contractedRate hf

/-- **Closed-support vanishing of the rate function.** If `μ` satisfies `HasLDP l ε μ I` along a
nontrivial filter `l` with `∀ᶠ i in l, 0 < ε i` and `μ i Fᶜ = 0` for a closed set `F`, then
`I x = ⊤` for every `x ∉ F`. -/
theorem eq_top_of_notMem_of_hasLDP {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) {F : Set X} (hF : IsClosed F)
    (hsupp : ∀ i, μ i Fᶜ = 0) {x : X} (hx : x ∉ F) :
    I x = ⊤ := by
  have hlow := h.lower_bound Fᶜ hF.isOpen_compl
  have hEq := eventually_mul_log_eq_bot hε_pos hsupp
  rw [liminf_congr hEq, liminf_const, le_bot_iff] at hlow
  have hinf : (⨅ y ∈ Fᶜ, I y) = ⊤ :=
    EReal.coe_ennreal_eq_top_iff.1 (EReal.neg_eq_bot_iff.1 hlow)
  exact eq_top_iff.2 (hinf ▸ biInf_le I hx)

end InjectiveContraction

end ProbabilityTheory

namespace TauCeti.Probability.HasLDP

/-- **Injective continuous contraction.** If `f : Y → X` is continuous and injective into a
Hausdorff Borel space `X`, and `ν` satisfies `HasLDP l ε ν J` with a good rate function `J`, then
`(ν i).map f` satisfies `HasLDP` with the extended rate `Function.extend f J (fun _ ↦ ⊤)` (equal
to `contractedRate f J`). -/
theorem map_injective {ι Y X : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {ν : ι → Measure Y} {J : Y → ℝ≥0∞} {f : Y → X}
    (h : HasLDP l ε ν J) (hJ : IsGoodRateFunction J) (hf : Continuous f)
    (hinj : Function.Injective f) :
    HasLDP l ε (fun i ↦ (ν i).map f) (Function.extend f J (fun _ ↦ ⊤)) := by
  rw [← contractedRate_eq_extend_of_injective hinj]
  exact h.map hJ hf

/-- **Injective continuous contraction for an arbitrary matching extension `I : X → ℝ≥0∞`.** -/
theorem map_of_injective_eq {ι Y X : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {ν : ι → Measure Y} {J : Y → ℝ≥0∞} {f : Y → X}
    (h : HasLDP l ε ν J) (hJ : IsGoodRateFunction J) (hf : Continuous f)
    (hinj : Function.Injective f) {I : X → ℝ≥0∞} (hIf : ∀ y, I (f y) = J y)
    (hI_compl : ∀ x, x ∉ Set.range f → I x = ⊤) :
    HasLDP l ε (fun i ↦ (ν i).map f) I := by
  have hEq : I = Function.extend f J (fun _ ↦ ⊤) := by
    ext x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hx
      rw [hIf y, hinj.extend_apply]
    · rw [hI_compl x hx, Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx ⟨y, hy⟩]
  rw [hEq]
  exact h.map_injective hJ hf hinj

/-- **Closed-embedding contraction without goodness.** If `f : Y → X` is a closed topological
embedding into a Borel space `X` and `ν` satisfies `HasLDP l ε ν J` (without assuming `J` is good
or `X` is Hausdorff), then `(ν i).map f` satisfies
`HasLDP l ε (fun i ↦ (ν i).map f) (contractedRate f J)`. -/
theorem map_of_isClosedEmbedding {ι Y X : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {ν : ι → Measure Y} {J : Y → ℝ≥0∞} {f : Y → X}
    (h : HasLDP l ε ν J) (hf : Topology.IsClosedEmbedding f) :
    HasLDP l ε (fun i ↦ (ν i).map f) (contractedRate f J) where
  lowerSemicontinuous := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro α
    rcases eq_or_ne α ⊤ with rfl | hα
    · simp [Set.preimage]
    · have hEq : contractedRate f J ⁻¹' Set.Iic α = f '' (J ⁻¹' Set.Iic α) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_image]
        constructor
        · intro hx
          by_cases hxran : x ∈ Set.range f
          · obtain ⟨y, rfl⟩ := hxran
            rw [contractedRate_apply_of_injective hf.injective] at hx
            exact ⟨y, hx, rfl⟩
          · rw [contractedRate_eq_top_of_notMem_range J hxran] at hx
            exact absurd (le_antisymm le_top hx) hα
        · rintro ⟨y, hy, rfl⟩
          exact contractedRate_le.trans hy
      rw [hEq]
      exact hf.isClosedMap _ (h.lowerSemicontinuous.isClosed_preimage α)
  lower_bound G hG := by
    simp only [Measure.map_apply hf.continuous.measurable hG.measurableSet, iInf_contractedRate]
    exact h.lower_bound _ (hG.preimage hf.continuous)
  upper_bound F hF := by
    simp only [Measure.map_apply hf.continuous.measurable hF.measurableSet, iInf_contractedRate]
    exact h.upper_bound _ (hF.preimage hf.continuous)

/-- **Closed-support restriction.** If `F : Set X` is closed, `ν i` are measures on `↥F`, and their
pushforwards `(ν i).map Subtype.val` satisfy `HasLDP l ε _ I` along a nontrivial filter `l` with
`∀ᶠ i in l, 0 < ε i`, then `ν` satisfies `HasLDP l ε ν` with the restricted rate function
`I ∘ Subtype.val`. -/
theorem comap_subtype_of_isClosed {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {F : Set X} (hF : IsClosed F) {ν : ι → Measure F}
    {I : X → ℝ≥0∞} (h : HasLDP l ε (fun i ↦ (ν i).map Subtype.val) I) :
    HasLDP l ε ν (I ∘ Subtype.val) := by
  have hsupp : ∀ i, ((ν i).map Subtype.val) Fᶜ = 0 := fun i ↦ by
    rw [Measure.map_apply measurable_subtypeVal hF.isOpen_compl.measurableSet]
    simp
  have htop : ∀ x, x ∉ F → I x = ⊤ := fun x hx ↦
    eq_top_of_notMem_of_hasLDP hε_pos h hF hsupp hx
  refine ⟨h.lowerSemicontinuous.comp continuous_subtypeVal, fun G_F hGF ↦ ?_, fun K_F hKF ↦ ?_⟩
  · obtain ⟨G, hG, rfl⟩ := isOpen_induced_iff.1 hGF
    have hmeas : ∀ i, ((ν i).map Subtype.val) G = ν i ((Subtype.val : F → X) ⁻¹' G) := fun i ↦
      Measure.map_apply measurable_subtypeVal hG.measurableSet
    have hinf : (⨅ x ∈ G, I x) = ⨅ y ∈ (Subtype.val : F → X) ⁻¹' G, (I ∘ Subtype.val) y := by
      refine le_antisymm (le_iInf₂ fun y hy ↦ biInf_le I hy) (le_iInf₂ fun x hx ↦ ?_)
      by_cases hxF : x ∈ F
      · exact biInf_le (I ∘ Subtype.val)
          (show (⟨x, hxF⟩ : F) ∈ (Subtype.val : F → X) ⁻¹' G from hx)
      · simp [htop x hxF]
    simpa only [hmeas, ← hinf] using h.lower_bound G hG
  · have himg_closed : IsClosed (Subtype.val '' K_F) :=
      hF.isClosedEmbedding_subtypeVal.isClosedMap K_F hKF
    have hpre : Subtype.val ⁻¹' (Subtype.val '' K_F) = K_F :=
      Subtype.coe_injective.preimage_image K_F
    have hmeas : ∀ i, ((ν i).map Subtype.val) (Subtype.val '' K_F) = ν i K_F := fun i ↦ by
      rw [Measure.map_apply measurable_subtypeVal himg_closed.measurableSet, hpre]
    have hinf : (⨅ x ∈ Subtype.val '' K_F, I x) = ⨅ y ∈ K_F, (I ∘ Subtype.val) y := by
      refine le_antisymm (le_iInf₂ fun y hy ↦ biInf_le I (Set.mem_image_of_mem _ hy)) ?_
      refine le_iInf₂ fun x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := hx
      exact biInf_le (I ∘ Subtype.val) hy
    simpa only [hmeas, ← hinf] using h.upper_bound _ himg_closed

end TauCeti.Probability.HasLDP

namespace MeasureTheory

/-- For a closed set `F : Set X` and any threshold `c : ℝ≥0∞`, the superlevel set
`{ν : ProbabilityMeasure X | c ≤ (ν : Measure X) F}` is closed in the topology of weak
convergence. -/
theorem isClosed_setOf_probabilityMeasure_le_apply {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] {F : Set X}
    (hF : IsClosed F) (c : ℝ≥0∞) :
    IsClosed {ν : ProbabilityMeasure X | c ≤ (ν : Measure X) F} := by
  have husc : UpperSemicontinuous (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) F) :=
    upperSemicontinuous_iff_limsup_le.2 fun ν ↦
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hF
  exact husc.isClosed_preimage c

/-- For a closed set `F : Set X`, the closed-support locus
`{ν : ProbabilityMeasure X | (ν : Measure X) F = 1}` is closed in the topology of weak
convergence on `ProbabilityMeasure X`. -/
theorem isClosed_setOf_probabilityMeasure_apply_eq_one {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] {F : Set X}
    (hF : IsClosed F) :
    IsClosed {ν : ProbabilityMeasure X | (ν : Measure X) F = 1} := by
  have hEq : {ν : ProbabilityMeasure X | (ν : Measure X) F = 1} =
      {ν : ProbabilityMeasure X | 1 ≤ (ν : Measure X) F} := by
    ext ν
    exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm prob_le_one h⟩
  rw [hEq]
  exact isClosed_setOf_probabilityMeasure_le_apply hF 1

end MeasureTheory

namespace ProbabilityTheory

/-! ### Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

private lemma tendsto_invSpeed_nat_add_one :
    Tendsto (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_invSpeed_zero (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma eventually_invSpeed_nat_add_one_pos :
    ∀ᶠ n : ℕ in atTop, 0 < invSpeed (fun k : ℕ ↦ (k : ℝ) + 1) n :=
  Eventually.of_forall fun _ ↦ invSpeed_pos (by positivity)

private lemma invSpeed_nat_add_one_eq :
    invSpeed (fun n : ℕ ↦ (n : ℝ) + 1) = fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹ := by
  ext n
  rw [coe_invSpeed_of_nonneg (by positivity), NNReal.coe_inv]
  push_cast
  rfl

private lemma indicator_compl_singleton_top_eq_ite {α : Type*} [DecidableEq α] (a : α) :
    Set.indicator ({a}ᶜ : Set α) (fun _ ↦ (∞ : ℝ≥0∞)) = fun x ↦ if x = a then 0 else ∞ := by
  ext x
  simp [Set.indicator_apply]

/-- `oscillatingDiracMeasure` does not satisfy `HasLDP` for any rate function on `ℝ`. -/
theorem not_exists_hasLDP_oscillatingDiracMeasure :
    ¬ ∃ I : ℝ → ℝ≥0∞,
        HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1)) oscillatingDiracMeasure I := by
  rintro ⟨I, hI⟩
  exact not_exists_hasWeakLDP_oscillatingDiracMeasure ⟨I, hI.hasWeakLDP⟩

/-- The alternating Dirac sequence `n ↦ if Even n then Measure.dirac 0 else Measure.dirac 1` on
`ℝ` is exponentially tight at speed `invSpeed (fun n ↦ n + 1)`. -/
theorem isExponentiallyTight_evenOddDirac_real :
    IsExponentiallyTight atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
      (fun n : ℕ ↦ if Even n then Measure.dirac (0 : ℝ) else Measure.dirac (1 : ℝ)) := by
  rw [isExponentiallyTight_def]
  intro M
  refine ⟨{(0 : ℝ), (1 : ℝ)}, isCompact_singleton.union isCompact_singleton, ?_⟩
  have hEq : (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ) + 1) n : ℝ) : EReal) *
        ENNReal.log ((if Even n then Measure.dirac (0 : ℝ) else Measure.dirac (1 : ℝ))
          ({(0 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ)) = fun _ ↦ (⊥ : EReal) := by
    ext n
    have hmeas : (if Even n then Measure.dirac (0 : ℝ) else Measure.dirac (1 : ℝ))
        ({(0 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ = 0 := by
      split_ifs <;> simp
    rw [hmeas, ENNReal.log_zero,
      EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 (invSpeed_pos (by positivity))))]
  rw [hEq, limsup_const_bot, ← EReal.coe_neg]
  exact EReal.bot_lt_coe _

/-- Along the even subsequence `k ↦ 2 * k`, the alternating Dirac sequence on `ℝ` satisfies
`HasLDP` with the Dirac rate function concentrated at `0`. -/
theorem hasLDP_evenOddDirac_real_even :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1) ∘ (2 * ·))
      ((fun n : ℕ ↦ if Even n then Measure.dirac (0 : ℝ) else Measure.dirac (1 : ℝ)) ∘ (2 * ·))
      (Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ ∞)) := by
  classical
  have hmeas :
      (fun n : ℕ ↦ if Even n then Measure.dirac (0 : ℝ) else Measure.dirac (1 : ℝ)) ∘ (2 * ·) =
        fun _ : ℕ ↦ Measure.dirac (0 : ℝ) := by
    ext k s
    simp [show Even (2 * k) from ⟨k, by ring⟩]
  rw [hmeas, indicator_compl_singleton_top_eq_ite]
  exact hasLDP_dirac atTop (Eventually.of_forall fun _ ↦ invSpeed_pos (by positivity)) 0

/-- Along the odd subsequence `k ↦ 2 * k + 1`, the alternating Dirac sequence on `ℝ` satisfies
`HasLDP` with the Dirac rate function concentrated at `1`. -/
theorem hasLDP_evenOddDirac_real_odd :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1) ∘ (fun k ↦ 2 * k + 1))
      ((fun n : ℕ ↦ if Even n then Measure.dirac (0 : ℝ) else Measure.dirac (1 : ℝ)) ∘
        (fun k ↦ 2 * k + 1))
      (Set.indicator ({(1 : ℝ)}ᶜ) (fun _ ↦ ∞)) := by
  classical
  have hmeas :
      (fun n : ℕ ↦ if Even n then Measure.dirac (0 : ℝ) else Measure.dirac (1 : ℝ)) ∘
          (fun k ↦ 2 * k + 1) =
        fun _ : ℕ ↦ Measure.dirac (1 : ℝ) := by
    ext k s
    simp [Nat.not_even_iff_odd.2 ⟨k, rfl⟩]
  rw [hmeas, indicator_compl_singleton_top_eq_ite]
  exact hasLDP_dirac atTop (Eventually.of_forall fun _ ↦ invSpeed_pos (by positivity)) 1

/-- Sharpness witness for `hasLDP_of_forall_subseq_hasLDP`: although the alternating Dirac sequence
is exponentially tight on `ℝ`, its even and odd subsequences satisfy `HasLDP` with distinct rate
functions (`0` vs `∞` at `0`), so the full sequence satisfies no `HasLDP`. -/
theorem not_exists_hasLDP_evenOddDirac_real :
    ¬ ∃ I : ℝ → ℝ≥0∞, HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
        (fun n : ℕ ↦ if Even n then Measure.dirac (0 : ℝ) else Measure.dirac (1 : ℝ)) I := by
  rintro ⟨I, hI⟩
  have heven : StrictMono (2 * · : ℕ → ℕ) := fun a b hab ↦ by dsimp only; omega
  have hodd : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by dsimp only; omega
  have h0 : I = Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ ∞) :=
    (hI.comp_strictMono heven).rate_unique hasLDP_evenOddDirac_real_even
  have h1 : I = Set.indicator ({(1 : ℝ)}ᶜ) (fun _ ↦ ∞) :=
    (hI.comp_strictMono hodd).rate_unique hasLDP_evenOddDirac_real_odd
  have hzero : Set.indicator ({(0 : ℝ)}ᶜ : Set ℝ) (fun _ ↦ (∞ : ℝ≥0∞)) 0 =
      Set.indicator ({(1 : ℝ)}ᶜ : Set ℝ) (fun _ ↦ (∞ : ℝ≥0∞)) 0 :=
    congrFun (h0.symm.trans h1) 0
  simp at hzero

/-- Non-vacuity witness for `hasLDP_of_forall_subseq_hasLDP`: the constant Dirac sequence
`fun _ ↦ Measure.dirac x₀` on `ℝ` satisfies the unique-subsequential-rate upgrade criterion. -/
theorem hasLDP_dirac_real_of_forall_subseq (x₀ : ℝ) :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1)) (fun _ ↦ Measure.dirac x₀)
      (Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞)) := by
  refine hasLDP_of_forall_subseq_hasLDP tendsto_invSpeed_nat_add_one
    eventually_invSpeed_nat_add_one_pos (fun _ ↦ prob_le_one)
    (invSpeed_nat_add_one_eq ▸ isExponentiallyTight_dirac_real x₀) fun φ I hφ hsub ↦ ?_
  have hdirac := (invSpeed_nat_add_one_eq ▸ hasLDP_dirac_real x₀).comp_strictMono hφ
  exact hsub.rate_unique hdirac

/-- Non-vacuity witness for `HasLDP.map_injective`: pushing forward the constant Dirac mass at
`⟨0, le_rfl⟩` along the continuous injection `Subtype.val : Set.Ici (0 : ℝ) → ℝ` yields the full
LDP for `Measure.dirac 0` on `ℝ`. -/
theorem hasLDP_map_subtypeVal_Ici_zero :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
      (fun _ : ℕ ↦ (Measure.dirac (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))).map Subtype.val)
      (Function.extend (Subtype.val : Set.Ici (0 : ℝ) → ℝ)
        (fun y ↦ if y = ⟨0, le_rfl⟩ then 0 else ∞) (fun _ ↦ ∞)) := by
  let y₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  let J : Set.Ici (0 : ℝ) → ℝ≥0∞ := fun y ↦ if y = y₀ then 0 else ∞
  have hJ_ldp : HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
      (fun _ : ℕ ↦ Measure.dirac y₀) J :=
    hasLDP_dirac atTop eventually_invSpeed_nat_add_one_pos y₀
  have hJ_good : IsGoodRateFunction J := by
    have hlsc : LowerSemicontinuous J := by
      rw [show J = Set.indicator ({y₀}ᶜ : Set (Set.Ici (0 : ℝ))) (fun _ ↦ ∞) from
        (indicator_compl_singleton_top_eq_ite y₀).symm]
      exact isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le
    refine ⟨hlsc, fun α hα ↦ ?_⟩
    have hsub : {y : Set.Ici (0 : ℝ) | J y ≤ α} = {y₀} := by
      ext y
      by_cases hy : y = y₀
      · simp [J, hy]
      · simp [J, hy, hα]
    rw [hsub]
    exact isCompact_singleton
  exact hJ_ldp.map_injective hJ_good continuous_subtypeVal Subtype.coe_injective

end Witnesses

end ProbabilityTheory

namespace MeasureTheory

/-- Non-vacuity witness for `MeasureTheory.isClosed_setOf_probabilityMeasure_apply_eq_one` on
`ℝ`: the set of Borel probability measures supported on `[0, ∞)` is closed in
`ProbabilityMeasure ℝ`. -/
theorem isClosed_setOf_probabilityMeasure_Ici_zero_eq_one :
    IsClosed {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) (Set.Ici 0) = 1} :=
  isClosed_setOf_probabilityMeasure_apply_eq_one isClosed_Ici

end MeasureTheory
