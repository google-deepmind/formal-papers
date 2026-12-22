module

public import PaperLib.InformationTheory.ChannelCapacity.Converse
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-$b$ Channel Capacity, Conditional-Entropy Bridges, and Symmetric Channels

Extensions of `PaperLib.InformationTheory.ChannelCapacity` and
`PaperLib.InformationTheory.RateDistortion` providing:

- Support and measure-marginal lemmas for `channelJointPMF`;
- Arbitrary-base channel mutual information `channelMutualInfoBase` and channel capacity
  `infoCapacityBase` (built directly on `channelMutualInfoNat`, `channelMutualInfo`, and
  `infoCapacity`);
- Forward and backward `condEntropyReal` bridges for `channelJointPMF`;
- Bijection invariance (`equiv`), deterministic pre-encoding capacity monotonicity, and
  fiberwise coarse-graining upper bounds;
- Gallager's weak symmetry condition `IsWeaklySymmetricChannel`, uniform capacity attainment
  (`optimalInputSet` and `infoCapacityBase`), column-partition and group-action criteria,
  symmetric-channel witnesses on `binarySymmetricChannel`, and asymmetric/regularity sharpness
  counterexamples.

## Main declarations

- `InformationTheory.support_channelJointPMF`, `InformationTheory.fst_toMeasure_channelJointPMF`,
  `InformationTheory.snd_toMeasure_channelJointPMF`.
- `InformationTheory.channelMutualInfoBase`, `InformationTheory.infoCapacityBase`,
  `InformationTheory.channelMutualInfoBase_two`, `InformationTheory.infoCapacityBase_two`,
  `InformationTheory.infoCapacity_le_iff`, `InformationTheory.infoCapacityBase_le_iff`,
  `InformationTheory.infoCapacityBase_eq_sSup`.
- `InformationTheory.condEntropyReal_channelJointPMF`,
  `InformationTheory.condEntropyReal_swap_channelJointPMF`,
  `InformationTheory.channelMutualInfoNat_eq_sub_condEntropyReal`,
  `InformationTheory.channelMutualInfoNat_eq_input_sub_condEntropyReal`,
  `InformationTheory.channelMutualInfoBase_eq_input_sub_condEntropyReal_div`,
  `InformationTheory.channelMutualInfoBase_natCast_eq_pmfEntropyBase_sub`.
- `InformationTheory.channelMutualInfo_map_equiv`, `InformationTheory.infoCapacity_equiv`,
  `InformationTheory.infoCapacityBase_equiv`, `InformationTheory.infoCapacity_comp_le`,
  `InformationTheory.infoCapacityBase_comp_le`,
  `InformationTheory.channelMutualInfoNat_le_map_add_sum_fiberCond`,
  `InformationTheory.channelMutualInfo_le_map_add_sum_fiberCond`.
- `InformationTheory.IsWeaklySymmetricChannel`,
  `InformationTheory.IsWeaklySymmetricChannel.channelMutualInfo_le_uniform`,
  `InformationTheory.IsWeaklySymmetricChannel.infoCapacity_eq_uniform`,
  `InformationTheory.IsWeaklySymmetricChannel.uniformFintype_mem_optimalInputSet`,
  `InformationTheory.IsWeaklySymmetricChannel.infoCapacity_eq_sub_row`,
  `InformationTheory.IsWeaklySymmetricChannel.infoCapacityBase_eq_uniform`,
  `InformationTheory.IsWeaklySymmetricChannel.infoCapacityBase_eq_sub_row`,
  `InformationTheory.isWeaklySymmetricChannel_of_partition`,
  `InformationTheory.isWeaklySymmetricChannel_of_row_entropy_and_col_sum`,
  `InformationTheory.isWeaklySymmetricChannel_of_mulAction`,
  `InformationTheory.isWeaklySymmetricChannel_of_mulAction_map`,
  `InformationTheory.infoCapacity_eq_uniform_of_mulAction`,
  `InformationTheory.infoCapacityBase_eq_uniform_of_mulAction`,
  `InformationTheory.isWeaklySymmetricChannel_binarySymmetricChannel`,
  `InformationTheory.boolZChannel`, `InformationTheory.not_isWeaklySymmetricChannel_boolZChannel`,
  `InformationTheory.exists_row_entropy_eq_not_isWeaklySymmetricChannel`.

## References

* Simon R. Blackburn, Jessica Claridge, *The Capacity of a Finite Field Matrix Channel*,
  arXiv:2210.14100 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma log_two_pos_cc : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma pmf_map_equiv_apply {α β : Type*} (e : α ≃ β) (q : PMF α) (b : β) :
    q.map e b = q (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    exact ite_eq_right (fun h ↦ ha (e.injective (by simpa using h.symm)))

/-! ### Support and measure marginals of `channelJointPMF` -/

section ChannelJointMeasure

variable {X Y : Type*}

/-- Support of `channelJointPMF p W` as the dependent product of input and transition
supports. -/
@[simp] theorem support_channelJointPMF (p : PMF X) (W : DiscreteChannel X Y) :
    (channelJointPMF p W).support =
      {z : X × Y | z.1 ∈ p.support ∧ z.2 ∈ (W z.1).support} := by
  ext ⟨x, y⟩; simp [PMF.mem_support_iff, not_or]

/-- First measure marginal of `(channelJointPMF p W).toMeasure` equals `p.toMeasure`. -/
@[simp] theorem fst_toMeasure_channelJointPMF [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    (channelJointPMF p W).toMeasure.fst = p.toMeasure := by
  rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]

/-- Second measure marginal of `(channelJointPMF p W).toMeasure` equals
`(channelOutputPMF p W).toMeasure`. -/
@[simp] theorem snd_toMeasure_channelJointPMF [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    (channelJointPMF p W).toMeasure.snd = (channelOutputPMF p W).toMeasure := by
  rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]

end ChannelJointMeasure

/-! ### Base-$b$ channel mutual information, base-$b$ capacity, and supremum API -/

section BaseMutualInfoAndCapacity

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Base-$b$ channel mutual information $I_b(p, W) = I_{\mathrm{nat}}(p, W) / \log b$. -/
def channelMutualInfoBase (b : ℝ) (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  channelMutualInfoNat p W / Real.log b

/-- Definitional unfolding of `channelMutualInfoBase`. -/
lemma channelMutualInfoBase_def (b : ℝ) (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoBase b p W = channelMutualInfoNat p W / Real.log b := by rfl

/-- Base-$b$ channel mutual information expressed via base-$2$ `channelMutualInfo`. -/
theorem channelMutualInfoBase_eq_channelMutualInfo_mul (b : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoBase b p W = channelMutualInfo p W * (Real.log 2 / Real.log b) := by
  rw [channelMutualInfoBase_def, channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
  ring

/-- Base-$2$ specialization of `channelMutualInfoBase` recovers `channelMutualInfo`. -/
@[simp] theorem channelMutualInfoBase_two (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoBase 2 p W = channelMutualInfo p W := by
  rw [channelMutualInfoBase_def, channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
    mul_div_cancel_left₀ _ log_two_pos_cc.ne']

/-- Base-$b$ channel mutual information at a point-mass input `PMF.pure a` vanishes. -/
@[simp, grind =] theorem channelMutualInfoBase_pure (b : ℝ) (a : X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoBase b (PMF.pure a) W = 0 := by
  rw [channelMutualInfoBase_def, channelMutualInfoNat_pure, zero_div]

/-- Channel mutual information of an input-independent constant channel `fun _ ↦ q` vanishes. -/
@[simp] theorem channelMutualInfo_const_right (p : PMF X) (q : PMF Y) :
    channelMutualInfo p (fun _ ↦ q) = 0 := by
  have hout : channelOutputPMF p (fun _ ↦ q) = q := by
    ext y; rw [channelOutputPMF_def, PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  rw [channelMutualInfo_def, hout, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, sub_self,
    zero_div]

/-- Natural-base channel mutual information of an input-independent constant channel vanishes. -/
@[simp] theorem channelMutualInfoNat_const_right (p : PMF X) (q : PMF Y) :
    channelMutualInfoNat p (fun _ ↦ q) = 0 := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, channelMutualInfo_const_right,
    mul_zero]

/-- Base-$b$ channel mutual information of an input-independent constant channel vanishes. -/
@[simp] theorem channelMutualInfoBase_const_right (b : ℝ) (p : PMF X) (q : PMF Y) :
    channelMutualInfoBase b p (fun _ ↦ q) = 0 := by
  rw [channelMutualInfoBase_def, channelMutualInfoNat_const_right, zero_div]

/-- Output-entropy upper bound $I_{\mathrm{nat}}(p, W) \le H_{\mathbb{R}}(p W)$. -/
theorem channelMutualInfoNat_le_output (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W ≤ pmfShannonEntropyReal (channelOutputPMF p W) := by
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
  exact sub_le_self _
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _))

/-- For $b > 1$, base-$b$ channel mutual information is nonnegative: $0 \le I_b(p, W)$. -/
theorem channelMutualInfoBase_nonneg {b : ℝ} (hb : 1 < b) (p : PMF X)
    (W : DiscreteChannel X Y) :
    0 ≤ channelMutualInfoBase b p W :=
  div_nonneg (channelMutualInfoNat_nonneg p W) (Real.log_pos hb).le

/-- Base-$b$ input-alphabet logarithmic bound $I_b(p, W) \le \log_b |X|$ for $b > 1$. -/
theorem channelMutualInfoBase_le_logb_card_left {b : ℝ} (hb : 1 < b) (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoBase b p W ≤ Real.logb b (Fintype.card X) := by
  rw [channelMutualInfoBase_def, Real.logb]
  exact div_le_div_of_nonneg_right (channelMutualInfoNat_le_log_card_left p W) (Real.log_pos hb).le

/-- Base-$b$ output-alphabet logarithmic bound $I_b(p, W) \le \log_b |Y|$ for $b > 1$. -/
theorem channelMutualInfoBase_le_logb_card_right {b : ℝ} (hb : 1 < b) (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoBase b p W ≤ Real.logb b (Fintype.card Y) := by
  rw [channelMutualInfoBase_def, Real.logb]
  exact div_le_div_of_nonneg_right (channelMutualInfoNat_le_log_card_right p W)
    (Real.log_pos hb).le

/-- Bridge between `pmfShannonEntropyReal p / Real.log D` and `pmfEntropyBase D p`. -/
theorem pmfShannonEntropyReal_div_log_eq_pmfEntropyBase (D : ℕ) (p : PMF X) :
    pmfShannonEntropyReal p / Real.log D = pmfEntropyBase D p := by
  rw [pmfEntropyBase_def, pmfShannonEntropyReal_def]

/-- Base-$b$ Shannon channel capacity $C_b(W) = (\log 2 \cdot C(W)) / \log b$. -/
def infoCapacityBase (b : ℝ) (W : DiscreteChannel X Y) : ℝ :=
  (Real.log 2 * infoCapacity W) / Real.log b

/-- Definitional unfolding of `infoCapacityBase`. -/
lemma infoCapacityBase_def (b : ℝ) (W : DiscreteChannel X Y) :
    infoCapacityBase b W = (Real.log 2 * infoCapacity W) / Real.log b := by rfl

/-- Base-$2$ specialization of `infoCapacityBase` recovers `infoCapacity`. -/
@[simp] theorem infoCapacityBase_two (W : DiscreteChannel X Y) :
    infoCapacityBase 2 W = infoCapacity W := by
  rw [infoCapacityBase_def, mul_div_cancel_left₀ _ log_two_pos_cc.ne']

/-- For $b > 1$, every input distribution `p : PMF X` achieves at most `infoCapacityBase b W`. -/
theorem channelMutualInfoBase_le_infoCapacityBase {b : ℝ} (hb : 1 < b) (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoBase b p W ≤ infoCapacityBase b W := by
  rw [channelMutualInfoBase_eq_channelMutualInfo_mul, infoCapacityBase_def,
    mul_comm (Real.log 2) (infoCapacity W), mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (channelMutualInfo_le_infoCapacity p W)
    (div_nonneg log_two_pos_cc.le (Real.log_pos hb).le)

end BaseMutualInfoAndCapacity

section NonemptyBaseCapacityAPI

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- On a nonempty input alphabet, `infoCapacity W ≤ c` iff `channelMutualInfo p W ≤ c` for all
`p : PMF X`. -/
theorem infoCapacity_le_iff {W : DiscreteChannel X Y} {c : ℝ} :
    infoCapacity W ≤ c ↔ ∀ p : PMF X, channelMutualInfo p W ≤ c := by
  let ⟨x₀⟩ := ‹Nonempty X›
  rw [infoCapacity_def, csSup_le_iff (bddAbove_range_channelMutualInfo W)
    ⟨channelMutualInfo (PMF.pure x₀) W, PMF.pure x₀, rfl⟩, Set.forall_mem_range]

/-- On a nonempty input alphabet with $b > 1$, `infoCapacityBase b W ≤ c` iff
`channelMutualInfoBase b p W ≤ c` for all `p : PMF X`. -/
theorem infoCapacityBase_le_iff {b : ℝ} (hb : 1 < b) {W : DiscreteChannel X Y} {c : ℝ} :
    infoCapacityBase b W ≤ c ↔ ∀ p : PMF X, channelMutualInfoBase b p W ≤ c := by
  have hfac : 0 < Real.log 2 / Real.log b := div_pos log_two_pos_cc (Real.log_pos hb)
  rw [infoCapacityBase_def, mul_comm (Real.log 2) (infoCapacity W), mul_div_assoc,
    mul_comm (infoCapacity W), ← le_div_iff₀' hfac, infoCapacity_le_iff]
  refine forall_congr' fun p ↦ ?_
  rw [channelMutualInfoBase_eq_channelMutualInfo_mul, mul_comm (channelMutualInfo p W),
    ← le_div_iff₀' hfac]

/-- For $b > 1$ on a nonempty input alphabet, `infoCapacityBase b W` equals the supremum of
`channelMutualInfoBase b p W` over `p : PMF X`. -/
theorem infoCapacityBase_eq_sSup {b : ℝ} (hb : 1 < b) (W : DiscreteChannel X Y) :
    infoCapacityBase b W = sSup (Set.range fun p : PMF X ↦ channelMutualInfoBase b p W) := by
  let ⟨x₀⟩ := ‹Nonempty X›
  have hbdd : BddAbove (Set.range fun p : PMF X ↦ channelMutualInfoBase b p W) :=
    ⟨Real.logb b (Fintype.card X), by
      rintro _ ⟨p, rfl⟩; exact channelMutualInfoBase_le_logb_card_left hb p W⟩
  refine le_antisymm ((infoCapacityBase_le_iff hb).2 fun p ↦ le_csSup hbdd ⟨p, rfl⟩) ?_
  exact csSup_le ⟨channelMutualInfoBase b (PMF.pure x₀) W, PMF.pure x₀, rfl⟩
    (by rintro _ ⟨p, rfl⟩; exact channelMutualInfoBase_le_infoCapacityBase hb p W)

/-- Base-$2$ channel capacity of an input-independent constant channel `fun _ ↦ q` vanishes. -/
@[simp] theorem infoCapacity_const_right (q : PMF Y) :
    infoCapacity (fun _ : X ↦ q) = 0 := by
  let ⟨x₀⟩ := ‹Nonempty X›
  refine le_antisymm (infoCapacity_le_iff.2 fun p ↦ by simp) ?_
  simpa using channelMutualInfo_le_infoCapacity (PMF.pure x₀) (fun _ : X ↦ q)

/-- Base-$b$ channel capacity of an input-independent constant channel `fun _ ↦ q` vanishes. -/
@[simp] theorem infoCapacityBase_const_right (b : ℝ) (q : PMF Y) :
    infoCapacityBase b (fun _ : X ↦ q) = 0 := by
  rw [infoCapacityBase_def, infoCapacity_const_right, mul_zero, zero_div]

/-- Base-$b$ channel capacity on a nonempty input alphabet is nonnegative for $b > 1$. -/
theorem infoCapacityBase_nonneg {b : ℝ} (hb : 1 < b) (W : DiscreteChannel X Y) :
    0 ≤ infoCapacityBase b W :=
  div_nonneg (mul_nonneg log_two_pos_cc.le (infoCapacity_nonneg W)) (Real.log_pos hb).le

/-- Base-$b$ input-alphabet bound on channel capacity: $C_b(W) \le \log_b |X|$ for $b > 1$. -/
theorem infoCapacityBase_le_logb_card_left {b : ℝ} (hb : 1 < b) (W : DiscreteChannel X Y) :
    infoCapacityBase b W ≤ Real.logb b (Fintype.card X) :=
  (infoCapacityBase_le_iff hb).2 fun p ↦ channelMutualInfoBase_le_logb_card_left hb p W

/-- Base-$b$ output-alphabet bound on channel capacity: $C_b(W) \le \log_b |Y|$ for $b > 1$. -/
theorem infoCapacityBase_le_logb_card_right {b : ℝ} (hb : 1 < b) (W : DiscreteChannel X Y) :
    infoCapacityBase b W ≤ Real.logb b (Fintype.card Y) :=
  (infoCapacityBase_le_iff hb).2 fun p ↦ channelMutualInfoBase_le_logb_card_right hb p W

end NonemptyBaseCapacityAPI

/-! ### Conditional-entropy bridges for `channelJointPMF` -/

section MeasureBridges

variable {X Y : Type*} [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Explicit double-sum expansion of backward conditional entropy
`condEntropyReal (channelJointPMF p W).toMeasure` ($H(X \mid Y)$). -/
theorem condEntropyReal_channelJointPMF (p : PMF X) (W : DiscreteChannel X Y) :
    condEntropyReal (channelJointPMF p W).toMeasure =
      ∑ y : Y, ∑ x : X, ((p x).toReal * (W x y).toReal) *
        Real.log ((channelOutputPMF p W y).toReal / ((p x).toReal * (W x y).toReal)) := by
  rw [condEntropyReal_def, snd_toMeasure_channelJointPMF]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, Measure.real,
    (channelJointPMF p W).toMeasure_apply_singleton (x, y) (measurableSet_singleton _),
    (channelOutputPMF p W).toMeasure_apply_singleton y (measurableSet_singleton _),
    channelJointPMF_apply, ENNReal.toReal_mul]

/-- Forward conditional entropy `condEntropyReal ((channelJointPMF p W).map Prod.swap).toMeasure`
($H(Y \mid X)$) equals the input-weighted row entropy sum. -/
theorem condEntropyReal_swap_channelJointPMF (p : PMF X) (W : DiscreteChannel X Y) :
    condEntropyReal ((channelJointPMF p W).map Prod.swap).toMeasure =
      ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) := by
  have hswap : ((channelJointPMF p W).map Prod.swap).toMeasure =
      (channelJointPMF p W).toMeasure.map Prod.swap :=
    (PMF.toMeasure_map _ _ measurable_swap).symm
  have hchain := shannonEntropyReal_eq_fst_add_condEntropyReal_swap (channelJointPMF p W).toMeasure
  rw [shannonEntropyReal_toMeasure, fst_toMeasure_channelJointPMF, shannonEntropyReal_toMeasure,
    ← hswap, pmfShannonEntropyReal_channelJointPMF] at hchain
  linarith

/-- **Forward conditional-entropy identity** ($I_{\mathrm{nat}}(X; Y) = H(Y) - H(Y \mid X)$). -/
theorem channelMutualInfoNat_eq_sub_condEntropyReal (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      pmfShannonEntropyReal (channelOutputPMF p W) -
        condEntropyReal ((channelJointPMF p W).map Prod.swap).toMeasure := by
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, condEntropyReal_swap_channelJointPMF]

/-- **Backward conditional-entropy identity** ($I_{\mathrm{nat}}(X; Y) = H(X) - H(X \mid Y)$). -/
theorem channelMutualInfoNat_eq_input_sub_condEntropyReal (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      pmfShannonEntropyReal p - condEntropyReal (channelJointPMF p W).toMeasure := by
  have hchain := shannonEntropyReal_eq_snd_add_condEntropyReal (channelJointPMF p W).toMeasure
  rw [shannonEntropyReal_toMeasure, snd_toMeasure_channelJointPMF,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_channelJointPMF] at hchain
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
  linarith

/-- Base-$b$ backward conditional-entropy identity
$I_b(p, W) = (H_{\mathbb{R}}(p) - H(X \mid Y)) / \log b$. -/
theorem channelMutualInfoBase_eq_input_sub_condEntropyReal_div (b : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoBase b p W =
      (pmfShannonEntropyReal p - condEntropyReal (channelJointPMF p W).toMeasure) /
        Real.log b := by
  rw [channelMutualInfoBase_def, channelMutualInfoNat_eq_input_sub_condEntropyReal]

/-- Integer-base backward conditional-entropy identity in terms of `pmfEntropyBase`. -/
theorem channelMutualInfoBase_natCast_eq_pmfEntropyBase_sub (D : ℕ) (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoBase (D : ℝ) p W =
      pmfEntropyBase D p - condEntropyReal (channelJointPMF p W).toMeasure / Real.log D := by
  rw [channelMutualInfoBase_eq_input_sub_condEntropyReal_div, sub_div,
    pmfShannonEntropyReal_div_log_eq_pmfEntropyBase]

end MeasureBridges

/-! ### Bijection invariance, pre-encoding monotonicity, and coarse-graining -/

section InvarianceAndCoarseGraining

/-- **Bijection invariance of base-$2$ channel mutual information** under input/output
equivalences `eX : X' ≃ X` and `eY : Y ≃ Y'`. -/
theorem channelMutualInfo_map_equiv {X X' Y Y' : Type*} [Fintype X] [Fintype X']
    [Fintype Y] [Fintype Y'] (eX : X' ≃ X) (eY : Y ≃ Y') (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfo (p.map eX.symm) (fun x' ↦ (W (eX x')).map eY) =
      channelMutualInfo p W := by
  have hout : channelOutputPMF (p.map eX.symm) (fun x' ↦ (W (eX x')).map eY) =
      (channelOutputPMF p W).map eY := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.bind_map, PMF.map_bind]
    exact congrArg p.bind (funext fun x ↦ by simp)
  rw [channelMutualInfo_def, channelMutualInfo_def, hout,
    pmfShannonEntropyReal_map_of_injective _ eY.injective]
  congr 2
  simp_rw [pmf_map_equiv_apply eX.symm p, Equiv.symm_symm,
    pmfShannonEntropyReal_map_of_injective _ eY.injective]
  exact eX.sum_comp fun x ↦ (p x).toReal * pmfShannonEntropyReal (W x)

/-- **Bijection invariance of channel capacity** under input/output equivalences. -/
theorem infoCapacity_equiv {X X' Y Y' : Type*} [Fintype X] [Fintype X']
    [Fintype Y] [Fintype Y'] (eX : X' ≃ X) (eY : Y ≃ Y') (W : DiscreteChannel X Y) :
    infoCapacity (fun x' ↦ (W (eX x')).map eY) = infoCapacity W := by
  rw [infoCapacity_def, infoCapacity_def]
  congr 1; ext r; constructor
  · rintro ⟨p', rfl⟩
    refine ⟨p'.map eX, ?_⟩
    have hp : (p'.map eX).map eX.symm = p' := by simp [PMF.map_comp, PMF.map_id]
    simpa [hp] using (channelMutualInfo_map_equiv eX eY (p'.map eX) W).symm
  · rintro ⟨p, rfl⟩
    exact ⟨p.map eX.symm, channelMutualInfo_map_equiv eX eY p W⟩

/-- **Bijection invariance of base-$b$ channel capacity** under input/output equivalences. -/
theorem infoCapacityBase_equiv {X X' Y Y' : Type*} [Fintype X] [Fintype X']
    [Fintype Y] [Fintype Y'] (b : ℝ) (eX : X' ≃ X) (eY : Y ≃ Y')
    (W : DiscreteChannel X Y) :
    infoCapacityBase b (fun x' ↦ (W (eX x')).map eY) = infoCapacityBase b W := by
  rw [infoCapacityBase_def, infoCapacityBase_def, infoCapacity_equiv]

/-- Pre-composing a discrete channel along any map `f : X₀ → X` cannot increase capacity. -/
theorem infoCapacity_comp_le {X₀ X Y : Type*} [Fintype X₀] [Nonempty X₀] [Fintype X] [Fintype Y]
    (f : X₀ → X) (W : DiscreteChannel X Y) :
    infoCapacity (W ∘ f) ≤ infoCapacity W :=
  infoCapacity_le_iff.2 fun p₀ ↦
    (channelMutualInfo_comp_left p₀ W f).trans_le (channelMutualInfo_le_infoCapacity (p₀.map f) W)

/-- Pre-composing a discrete channel along `f : X₀ → X` cannot increase base-$b$ capacity for
$b > 1$. -/
theorem infoCapacityBase_comp_le {X₀ X Y : Type*} [Fintype X₀] [Nonempty X₀] [Fintype X]
    [Fintype Y] {b : ℝ} (hb : 1 < b) (f : X₀ → X) (W : DiscreteChannel X Y) :
    infoCapacityBase b (W ∘ f) ≤ infoCapacityBase b W := by
  rw [infoCapacityBase_def, infoCapacityBase_def]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (infoCapacity_comp_le f W) log_two_pos_cc.le)
    (Real.log_pos hb).le

/-- **Input coarse-graining upper bound** (in nats): for any map `f : X → K` into a finite type
`K`, $I_{\mathrm{nat}}(p, W) \le H_{\mathbb{R}}(f_\# p) + \sum_{k : (f_\# p)(k) \ne 0}
(f_\# p)(k)\, I_{\mathrm{nat}}(p_{X \mid f = k}, W)$. -/
theorem channelMutualInfoNat_le_map_add_sum_fiberCond {X Y K : Type*} [Fintype X] [Fintype Y]
    [Fintype K] (p : PMF X) (W : DiscreteChannel X Y) (f : X → K) :
    channelMutualInfoNat p W ≤
      pmfShannonEntropyReal (p.map f) +
        ∑ k : K, if hk : p.map f k ≠ 0 then
          (p.map f k).toReal * channelMutualInfoNat (p.fiberCond f k hk) W
        else 0 := by
  classical
  obtain ⟨x₀, _⟩ := p.support_nonempty
  let WK : DiscreteChannel K Y := fun k ↦
    if hk : p.map f k ≠ 0 then channelOutputPMF (p.fiberCond f k hk) W else W x₀
  have hfiber_sum : ∀ k : K, ∑ x with f x = k, p x = p.map f k := fun k ↦ by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hfx : f x = k <;> [simp [hfx]; simp [hfx, Ne.symm hfx]]
  have hfiber_mul : ∀ (k : K) (hk : p.map f k ≠ 0) (x : X),
      p.map f k * p.fiberCond f k hk x = if f x = k then p x else 0 := fun k hk x ↦ by
    rw [PMF.fiberCond_apply]
    by_cases hfx : f x = k
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, hfx, Set.indicator_of_mem, ite_true]
      rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel hk ((p.map f).apply_ne_top k), mul_one]
    · simp [Set.mem_preimage, Set.mem_singleton_iff, hfx]
  have hout : channelOutputPMF (p.map f) WK = channelOutputPMF p W := by
    ext y
    rw [channelOutputPMF_apply_fintype, channelOutputPMF_apply_fintype,
      ← Finset.sum_fiberwise_of_maps_to (g := f) (fun x _ ↦ Finset.mem_univ (f x))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : p.map f k = 0
    · have h0 : ∀ x : X, f x = k → p x = 0 := fun x hfx ↦
        le_antisymm ((Finset.single_le_sum (fun _ _ ↦ zero_le)
          (Finset.mem_filter.2 ⟨Finset.mem_univ x, hfx⟩)).trans_eq ((hfiber_sum k).trans hk))
          zero_le
      rw [hk, zero_mul]
      exact (Finset.sum_eq_zero fun x hx ↦ by simp [h0 x (Finset.mem_filter.1 hx).2]).symm
    · simp only [WK, dite_eq_left hk, channelOutputPMF_apply_fintype, Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, hfiber_mul k hk x]; split_ifs <;> simp
  have hrow : ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) =
      ∑ k : K, if hk : p.map f k ≠ 0 then
        (p.map f k).toReal *
          ∑ x : X, (p.fiberCond f k hk x).toReal * pmfShannonEntropyReal (W x)
      else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun x _ ↦ Finset.mem_univ (f x))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : p.map f k = 0
    · have h0 : ∀ x : X, f x = k → p x = 0 := fun x hfx ↦
        le_antisymm ((Finset.single_le_sum (fun _ _ ↦ zero_le)
          (Finset.mem_filter.2 ⟨Finset.mem_univ x, hfx⟩)).trans_eq ((hfiber_sum k).trans hk))
          zero_le
      rw [dite_eq_right (not_not.2 hk)]
      exact Finset.sum_eq_zero fun x hx ↦ by simp [h0 x (Finset.mem_filter.1 hx).2]
    · rw [dite_eq_left hk, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hm := congrArg ENNReal.toReal (hfiber_mul k hk x)
      rw [ENNReal.toReal_mul] at hm
      split_ifs at hm ⊢ with hfx
      · rw [← mul_assoc, hm]
      · simp only [ENNReal.toReal_zero] at hm; rw [← mul_assoc, hm, zero_mul]
  have hle := channelMutualInfoNat_le_pmfShannonEntropyReal (p.map f) WK
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout] at hle
  have hwk : ∑ k : K, (p.map f k).toReal * pmfShannonEntropyReal (WK k) =
      ∑ k : K, if hk : p.map f k ≠ 0 then
        (p.map f k).toReal * pmfShannonEntropyReal (channelOutputPMF (p.fiberCond f k hk) W)
      else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : p.map f k = 0
      · rw [dite_eq_right (not_not.2 hk), hk, ENNReal.toReal_zero, zero_mul]
      · rw [dite_eq_left hk]; dsimp only [WK]; rw [dite_eq_left hk]
  have hsplit : (∑ k : K, if hk : p.map f k ≠ 0 then
        (p.map f k).toReal * channelMutualInfoNat (p.fiberCond f k hk) W else 0) =
      (∑ k : K, if hk : p.map f k ≠ 0 then
        (p.map f k).toReal * pmfShannonEntropyReal (channelOutputPMF (p.fiberCond f k hk) W)
      else 0) -
      (∑ k : K, if hk : p.map f k ≠ 0 then
        (p.map f k).toReal *
          ∑ x : X, (p.fiberCond f k hk x).toReal * pmfShannonEntropyReal (W x) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, mul_sub]
    · simp
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hrow, hsplit]
  linarith

/-- **Input coarse-graining upper bound** (in bits): for any map `f : X → K` into a finite type
`K`, $I(p, W) \le H_2(f_\# p) + \sum_{k : (f_\# p)(k) \ne 0} (f_\# p)(k)\,
I(p_{X \mid f = k}, W)$. -/
theorem channelMutualInfo_le_map_add_sum_fiberCond {X Y K : Type*} [Fintype X] [Fintype Y]
    [Fintype K] (p : PMF X) (W : DiscreteChannel X Y) (f : X → K) :
    channelMutualInfo p W ≤
      pmfEntropyBase 2 (p.map f) +
        ∑ k : K, if hk : p.map f k ≠ 0 then
          (p.map f k).toReal * channelMutualInfo (p.fiberCond f k hk) W
        else 0 := by
  have h := div_le_div_of_nonneg_right (channelMutualInfoNat_le_map_add_sum_fiberCond p W f)
    log_two_pos_cc.le
  have hlhs : Real.log 2 * channelMutualInfo p W / Real.log 2 = channelMutualInfo p W :=
    mul_div_cancel_left₀ _ log_two_pos_cc.ne'
  have hdiv2 : pmfShannonEntropyReal (p.map f) / Real.log 2 = pmfEntropyBase 2 (p.map f) := by
    simpa using pmfShannonEntropyReal_div_log_eq_pmfEntropyBase 2 (p.map f)
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, hlhs, add_div, hdiv2,
    Finset.sum_div] at h
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
      ← mul_assoc, mul_comm ((p.map f k).toReal), mul_assoc,
      mul_div_cancel_left₀ _ log_two_pos_cc.ne']
  · simp

end InvarianceAndCoarseGraining

/-! ### Gallager's weakly symmetric, partitioned, and group-equivariant channels -/

section SymmetricChannels

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- **Gallager's weak symmetry condition** on a discrete memoryless channel
`W : DiscreteChannel X Y`: all transition rows `W x` have equal Shannon entropy, and the expected
uniform-output log-probabilities $\sum_{y \in Y} W(x)(y) \log ((u_X W)(y))$ agree across all
inputs `x : X`. -/
def IsWeaklySymmetricChannel (W : DiscreteChannel X Y) : Prop :=
  (∀ x₁ x₂ : X, pmfShannonEntropyReal (W x₁) = pmfShannonEntropyReal (W x₂)) ∧
    (∀ x₁ x₂ : X,
      ∑ y : Y, (W x₁ y).toReal * Real.log (channelOutputPMF (PMF.uniformFintype X) W y).toReal =
        ∑ y : Y,
          (W x₂ y).toReal * Real.log (channelOutputPMF (PMF.uniformFintype X) W y).toReal)

/-- Definitional unfolding of `IsWeaklySymmetricChannel`. -/
lemma isWeaklySymmetricChannel_def (W : DiscreteChannel X Y) :
    IsWeaklySymmetricChannel W =
      ((∀ x₁ x₂ : X, pmfShannonEntropyReal (W x₁) = pmfShannonEntropyReal (W x₂)) ∧
        (∀ x₁ x₂ : X,
          ∑ y : Y, (W x₁ y).toReal *
              Real.log (channelOutputPMF (PMF.uniformFintype X) W y).toReal =
            ∑ y : Y, (W x₂ y).toReal *
              Real.log (channelOutputPMF (PMF.uniformFintype X) W y).toReal)) := by rfl

/-- Equivalence characterization of `IsWeaklySymmetricChannel`. -/
@[simp, grind =] lemma isWeaklySymmetricChannel_iff {W : DiscreteChannel X Y} :
    IsWeaklySymmetricChannel W ↔
      (∀ x₁ x₂ : X, pmfShannonEntropyReal (W x₁) = pmfShannonEntropyReal (W x₂)) ∧
        (∀ x₁ x₂ : X,
          ∑ y : Y, (W x₁ y).toReal *
              Real.log (channelOutputPMF (PMF.uniformFintype X) W y).toReal =
            ∑ y : Y, (W x₂ y).toReal *
              Real.log (channelOutputPMF (PMF.uniformFintype X) W y).toReal) := Iff.rfl

/-- **Gallager's weakly symmetric channel inequality** (in nats): if `IsWeaklySymmetricChannel W`,
then `PMF.uniformFintype X` maximizes `channelMutualInfoNat p W` over all `p : PMF X`. -/
theorem IsWeaklySymmetricChannel.channelMutualInfoNat_le_uniform {W : DiscreteChannel X Y}
    (hW : IsWeaklySymmetricChannel W) (p : PMF X) :
    channelMutualInfoNat p W ≤ channelMutualInfoNat (PMF.uniformFintype X) W := by
  let ⟨x₀⟩ := ‹Nonempty X›
  set uX : PMF X := PMF.uniformFintype X
  set uY : PMF Y := channelOutputPMF uX W
  have hsub : (channelOutputPMF p W).support ⊆ uY.support := by
    intro y hy
    obtain ⟨x, _, hxy⟩ := (PMF.mem_support_bind_iff p W y).1 hy
    exact (PMF.mem_support_bind_iff uX W y).2 ⟨x, by simp [uX], hxy⟩
  have hcross_nn : 0 ≤ ∑ y : Y, -(channelOutputPMF p W y).toReal * Real.log (uY y).toReal :=
    Finset.sum_nonneg fun y _ ↦ by
      have hlog : Real.log (uY y).toReal ≤ 0 :=
        Real.log_nonpos ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.one_ne_top (uY.coe_le_one y))
      nlinarith [ENNReal.toReal_nonneg (a := channelOutputPMF p W y)]
  have hgibbs : pmfShannonEntropyReal (channelOutputPMF p W) ≤
      ∑ y : Y, -(channelOutputPMF p W y).toReal * Real.log (uY y).toReal := by
    refine (ENNReal.ofReal_le_ofReal_iff hcross_nn).1 ?_
    rw [← pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, ← pmfCrossEntropy_fintype hsub]
    exact pmfShannonEntropy_le_pmfCrossEntropy (channelOutputPMF p W) uY
  have hsum_const : ∀ q : PMF X,
      ∑ y : Y, -(channelOutputPMF q W y).toReal * Real.log (uY y).toReal =
        -(∑ y : Y, (W x₀ y).toReal * Real.log (uY y).toReal) := fun q ↦ by
    have hexp : ∑ y : Y, -(channelOutputPMF q W y).toReal * Real.log (uY y).toReal =
        ∑ x : X, (q x).toReal *
          (-(∑ y : Y, (W x y).toReal * Real.log (uY y).toReal)) := by
      simp_rw [toReal_channelOutputPMF_apply q W, neg_mul, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hexp]
    have hconst : ∀ x : X, -(∑ y : Y, (W x y).toReal * Real.log (uY y).toReal) =
        -(∑ y : Y, (W x₀ y).toReal * Real.log (uY y).toReal) := fun x ↦ by rw [hW.2 x x₀]
    simp_rw [hconst, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
  have huY_ent : pmfShannonEntropyReal uY =
      ∑ y : Y, -(channelOutputPMF uX W y).toReal * Real.log (uY y).toReal := by
    rw [pmfShannonEntropyReal_def]; rfl
  have hout_le : pmfShannonEntropyReal (channelOutputPMF p W) ≤ pmfShannonEntropyReal uY := by
    linarith [hsum_const p, hsum_const uX]
  have hrow_const : ∀ q : PMF X,
      ∑ x : X, (q x).toReal * pmfShannonEntropyReal (W x) = pmfShannonEntropyReal (W x₀) :=
    fun q ↦ by simp_rw [fun x ↦ hW.1 x x₀, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hrow_const p, hrow_const uX]
  linarith

/-- **Gallager's weakly symmetric channel inequality** (in bits): if `IsWeaklySymmetricChannel W`,
then `PMF.uniformFintype X` maximizes `channelMutualInfo p W` over all `p : PMF X`. -/
theorem IsWeaklySymmetricChannel.channelMutualInfo_le_uniform {W : DiscreteChannel X Y}
    (hW : IsWeaklySymmetricChannel W) (p : PMF X) :
    channelMutualInfo p W ≤ channelMutualInfo (PMF.uniformFintype X) W := by
  have h := hW.channelMutualInfoNat_le_uniform p
  simp_rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo] at h
  exact (mul_le_mul_iff_right₀ log_two_pos_cc).1 h

/-- Base-$b$ form of `IsWeaklySymmetricChannel.channelMutualInfo_le_uniform` for $b > 1$. -/
theorem IsWeaklySymmetricChannel.channelMutualInfoBase_le_uniform {b : ℝ} (hb : 1 < b)
    {W : DiscreteChannel X Y} (hW : IsWeaklySymmetricChannel W) (p : PMF X) :
    channelMutualInfoBase b p W ≤ channelMutualInfoBase b (PMF.uniformFintype X) W :=
  div_le_div_of_nonneg_right (hW.channelMutualInfoNat_le_uniform p) (Real.log_pos hb).le

/-- **Gallager's symmetric channel capacity theorem** (in bits): for a weakly symmetric channel
`W`, uniform input achieves `infoCapacity W`. -/
theorem IsWeaklySymmetricChannel.infoCapacity_eq_uniform {W : DiscreteChannel X Y}
    (hW : IsWeaklySymmetricChannel W) :
    infoCapacity W = channelMutualInfo (PMF.uniformFintype X) W :=
  le_antisymm (infoCapacity_le_iff.2 hW.channelMutualInfo_le_uniform)
    (channelMutualInfo_le_infoCapacity (PMF.uniformFintype X) W)

/-- For a weakly symmetric channel `W`, `PMF.uniformFintype X` belongs to `optimalInputSet W`. -/
theorem IsWeaklySymmetricChannel.uniformFintype_mem_optimalInputSet {W : DiscreteChannel X Y}
    (hW : IsWeaklySymmetricChannel W) :
    PMF.uniformFintype X ∈ optimalInputSet W :=
  mem_optimalInputSet_iff.2 hW.infoCapacity_eq_uniform.symm

/-- Closed-form capacity formula in bits
$C(W) = (H_{\mathbb{R}}(u_X W) - H_{\mathbb{R}}(W(x_0))) / \log 2$ for a weakly symmetric
channel and any reference input `x₀ : X`. -/
theorem IsWeaklySymmetricChannel.infoCapacity_eq_sub_row {W : DiscreteChannel X Y}
    (hW : IsWeaklySymmetricChannel W) (x₀ : X) :
    infoCapacity W =
      (pmfShannonEntropyReal (channelOutputPMF (PMF.uniformFintype X) W) -
        pmfShannonEntropyReal (W x₀)) / Real.log 2 := by
  rw [hW.infoCapacity_eq_uniform, channelMutualInfo_def]; congr 2
  simp_rw [fun x ↦ hW.1 x x₀, ← Finset.sum_mul,
    (PMF.uniformFintype X).sum_toReal_eq_one, one_mul]

/-- Base-$b$ symmetric channel capacity theorem: uniform input achieves `infoCapacityBase b W`. -/
theorem IsWeaklySymmetricChannel.infoCapacityBase_eq_uniform {W : DiscreteChannel X Y}
    (hW : IsWeaklySymmetricChannel W) (b : ℝ) :
    infoCapacityBase b W = channelMutualInfoBase b (PMF.uniformFintype X) W := by
  rw [infoCapacityBase_def, hW.infoCapacity_eq_uniform,
    channelMutualInfoBase_eq_channelMutualInfo_mul]
  ring

/-- Closed-form base-$b$ capacity formula
$C_b(W) = (H_{\mathbb{R}}(u_X W) - H_{\mathbb{R}}(W(x_0))) / \log b$ for a weakly symmetric
channel and any reference input `x₀ : X`. -/
theorem IsWeaklySymmetricChannel.infoCapacityBase_eq_sub_row {W : DiscreteChannel X Y}
    (hW : IsWeaklySymmetricChannel W) (b : ℝ) (x₀ : X) :
    infoCapacityBase b W =
      (pmfShannonEntropyReal (channelOutputPMF (PMF.uniformFintype X) W) -
        pmfShannonEntropyReal (W x₀)) / Real.log b := by
  rw [infoCapacityBase_def, hW.infoCapacity_eq_sub_row x₀,
    mul_div_cancel₀ _ log_two_pos_cc.ne']

/-- **Gallager's column-partition symmetry criterion**: if `π : Y → ι` partitions the output
alphabet so that (1) all rows `W x` have equal Shannon entropy, (2) columns in the same block have
equal column sums, and (3) each block has input-independent row sums, then `W` is weakly
symmetric. -/
theorem isWeaklySymmetricChannel_of_partition {ι : Type*} [DecidableEq ι]
    {W : DiscreteChannel X Y} (π : Y → ι)
    (hrow : ∀ x₁ x₂ : X, pmfShannonEntropyReal (W x₁) = pmfShannonEntropyReal (W x₂))
    (hcol : ∀ y₁ y₂ : Y, π y₁ = π y₂ → ∑ x : X, W x y₁ = ∑ x : X, W x y₂)
    (hblk : ∀ (i : ι) (x₁ x₂ : X),
      ∑ y ∈ Finset.univ.filter (fun y ↦ π y = i), W x₁ y =
        ∑ y ∈ Finset.univ.filter (fun y ↦ π y = i), W x₂ y) :
    IsWeaklySymmetricChannel W := by
  refine ⟨hrow, fun x₁ x₂ ↦ ?_⟩
  set uY : PMF Y := channelOutputPMF (PMF.uniformFintype X) W
  have huY_col : ∀ y₁ y₂ : Y, π y₁ = π y₂ → uY y₁ = uY y₂ := fun y₁ y₂ hπ ↦ by
    simp only [uY, channelOutputPMF_apply_fintype, PMF.uniformFintype_apply, ← Finset.mul_sum]
    rw [hcol y₁ y₂ hπ]
  have hpart : ∀ x : X,
      ∑ y : Y, (W x y).toReal * Real.log (uY y).toReal =
        ∑ i ∈ Finset.univ.image π,
          ∑ y ∈ Finset.univ.filter (fun y ↦ π y = i),
            (W x y).toReal * Real.log (uY y).toReal := fun x ↦
    (Finset.sum_fiberwise_of_maps_to (g := π)
      (fun y _ ↦ Finset.mem_image_of_mem π (Finset.mem_univ y)) _).symm
  rw [hpart x₁, hpart x₂]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨y₀, _, rfl⟩ := Finset.mem_image.1 hi
  have hconst : ∀ (x : X) (y : Y), y ∈ Finset.univ.filter (fun y ↦ π y = π y₀) →
      (W x y).toReal * Real.log (uY y).toReal =
        (W x y).toReal * Real.log (uY y₀).toReal := fun x y hy ↦ by
    rw [huY_col y y₀ (Finset.mem_filter.1 hy).2]
  rw [Finset.sum_congr rfl (hconst x₁), Finset.sum_congr rfl (hconst x₂), ← Finset.sum_mul,
    ← Finset.sum_mul, ← ENNReal.toReal_sum fun y _ ↦ (W x₁).apply_ne_top y,
    ← ENNReal.toReal_sum fun y _ ↦ (W x₂).apply_ne_top y, hblk (π y₀) x₁ x₂]

/-- Strongly column-regular special case of Gallager's criterion: equal row entropies and constant
column sums across all `y : Y` imply `IsWeaklySymmetricChannel W`. -/
theorem isWeaklySymmetricChannel_of_row_entropy_and_col_sum {W : DiscreteChannel X Y}
    (hrow : ∀ x₁ x₂ : X, pmfShannonEntropyReal (W x₁) = pmfShannonEntropyReal (W x₂))
    (hcol : ∀ y₁ y₂ : Y, ∑ x : X, W x y₁ = ∑ x : X, W x y₂) :
    IsWeaklySymmetricChannel W :=
  isWeaklySymmetricChannel_of_partition (fun _ : Y ↦ ()) hrow (fun y₁ y₂ _ ↦ hcol y₁ y₂)
    fun ⟨⟩ x₁ x₂ ↦ by
      simp only [Finset.filter_true]
      exact ((tsum_fintype fun y ↦ W x₁ y).symm.trans (W x₁).tsum_coe).trans
        ((W x₂).tsum_coe.symm.trans (tsum_fintype fun y ↦ W x₂ y))

/-- **Group-equivariant transitive-input symmetry criterion**: if a group `G` acts on `X` and `Y`
with `G` acting pretransitively on `X` and `W (g • x) (g • y) = W x y` for all `g, x, y`, then
`IsWeaklySymmetricChannel W` holds. -/
theorem isWeaklySymmetricChannel_of_mulAction {G : Type*} [Group G] [MulAction G X]
    [MulAction G Y] [MulAction.IsPretransitive G X] {W : DiscreteChannel X Y}
    (hW : ∀ (g : G) (x : X) (y : Y), W (g • x) (g • y) = W x y) :
    IsWeaklySymmetricChannel W := by
  set uY : PMF Y := channelOutputPMF (PMF.uniformFintype X) W
  have huY : ∀ (g : G) (y : Y), uY (g • y) = uY y := fun g y ↦ by
    simp only [uY, channelOutputPMF_apply_fintype, PMF.uniformFintype_apply, ← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    exact Finset.sum_congr rfl fun x _ ↦ hW g x y
  refine ⟨fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₂ x₁
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      ← Equiv.sum_comp (MulAction.toPerm g)]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [MulAction.toPerm_apply, hW g x₂ y]
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₂ x₁
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [MulAction.toPerm_apply, hW g x₂ y, huY g y]

/-- Pushforward-equivariant formulation of `isWeaklySymmetricChannel_of_mulAction`: if
`W (g • x) = (W x).map (g • ·)` for a group `G` acting pretransitively on `X`, then
`IsWeaklySymmetricChannel W` holds. -/
theorem isWeaklySymmetricChannel_of_mulAction_map {G : Type*} [Group G] [MulAction G X]
    [MulAction G Y] [MulAction.IsPretransitive G X] {W : DiscreteChannel X Y}
    (hW : ∀ (g : G) (x : X), W (g • x) = (W x).map (g • ·)) :
    IsWeaklySymmetricChannel W :=
  isWeaklySymmetricChannel_of_mulAction (G := G) fun g x y ↦ by
    rw [hW g x, show (g • · : Y → Y) = ⇑(MulAction.toPerm g) from rfl,
      pmf_map_equiv_apply (MulAction.toPerm g)]
    simp

/-- For any group-equivariant channel whose input action is transitive, uniform input achieves
`infoCapacity W`. -/
theorem infoCapacity_eq_uniform_of_mulAction {G : Type*} [Group G] [MulAction G X]
    [MulAction G Y] [MulAction.IsPretransitive G X] {W : DiscreteChannel X Y}
    (hW : ∀ (g : G) (x : X) (y : Y), W (g • x) (g • y) = W x y) :
    infoCapacity W = channelMutualInfo (PMF.uniformFintype X) W :=
  (isWeaklySymmetricChannel_of_mulAction hW).infoCapacity_eq_uniform

/-- For any group-equivariant channel whose input action is transitive, uniform input achieves
`infoCapacityBase b W`. -/
theorem infoCapacityBase_eq_uniform_of_mulAction {G : Type*} [Group G] [MulAction G X]
    [MulAction G Y] [MulAction.IsPretransitive G X] (b : ℝ) {W : DiscreteChannel X Y}
    (hW : ∀ (g : G) (x : X) (y : Y), W (g • x) (g • y) = W x y) :
    infoCapacityBase b W = channelMutualInfoBase b (PMF.uniformFintype X) W :=
  (isWeaklySymmetricChannel_of_mulAction hW).infoCapacityBase_eq_uniform b

end SymmetricChannels

/-! ### Concrete positive and negative channel witnesses -/

section ChannelWitnesses

/-- Positive witness: every binary symmetric channel `binarySymmetricChannel ε hε0 hε1` is
weakly symmetric. -/
theorem isWeaklySymmetricChannel_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsWeaklySymmetricChannel (binarySymmetricChannel ε hε0 hε1) := by
  have htrans : MulAction.IsPretransitive (Equiv.Perm Bool) Bool :=
    ⟨fun x y ↦ ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩
  exact isWeaklySymmetricChannel_of_mulAction (G := Equiv.Perm Bool) fun σ x y ↦ by
    simp only [binarySymmetricChannel_apply, Equiv.Perm.smul_def, σ.injective.eq_iff]

/-- Base-$b$ Shannon capacity of the binary symmetric channel:
$C_b(\mathrm{BSC}(\varepsilon)) = (\log 2 \cdot (1 - H_2(\varepsilon))) / \log b$. -/
theorem infoCapacityBase_binarySymmetricChannel (b ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    infoCapacityBase b (binarySymmetricChannel ε hε0 hε1) =
      (Real.log 2 * (1 - Real.qaryEntropyBase 2 ε)) / Real.log b := by
  rw [infoCapacityBase_def, infoCapacity_binarySymmetricChannel]

/-- **Asymmetric binary Z-channel** on `Bool`, transmitting `false` noiselessly (`PMF.pure false`)
and mapping `true` to `PMF.uniformFintype Bool`. -/
def boolZChannel : DiscreteChannel Bool Bool
  | false => PMF.pure false
  | true => PMF.uniformFintype Bool

/-- Definitional unfolding of `boolZChannel`. -/
lemma boolZChannel_def (x : Bool) :
    boolZChannel x = match x with | false => PMF.pure false | true => PMF.uniformFintype Bool := by
  rfl

/-- At `false`, `boolZChannel` equals `PMF.pure false`. -/
@[simp, grind =] lemma boolZChannel_false : boolZChannel false = PMF.pure false := by rfl

/-- At `true`, `boolZChannel` equals `PMF.uniformFintype Bool`. -/
@[simp, grind =] lemma boolZChannel_true : boolZChannel true = PMF.uniformFintype Bool := by rfl

/-- Negative witness: the asymmetric binary Z-channel is not weakly symmetric. -/
theorem not_isWeaklySymmetricChannel_boolZChannel :
    ¬ IsWeaklySymmetricChannel boolZChannel := by
  intro h; have hrow := h.1 false true
  rw [boolZChannel_false, boolZChannel_true, pmfShannonEntropyReal_pure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl,
    Fintype.card_bool, Nat.cast_ofNat] at hrow
  linarith [log_two_pos_cc]

/-- Sharpness witness on `Fin 3`: there exists a channel whose rows all have equal Shannon entropy
(each row is a permutation of `(1/2, 1/2, 0)`) that still fails `IsWeaklySymmetricChannel`. -/
theorem exists_row_entropy_eq_not_isWeaklySymmetricChannel :
    ∃ W : DiscreteChannel (Fin 3) (Fin 3),
      (∀ x₁ x₂ : Fin 3, pmfShannonEntropyReal (W x₁) = pmfShannonEntropyReal (W x₂)) ∧
        ¬ IsWeaklySymmetricChannel W := by
  let r₀ : PMF (Fin 3) := PMF.ofFintype (fun y ↦ if y = 2 then 0 else 2⁻¹) (by
    rw [Fin.sum_univ_three]; simp [ENNReal.inv_two_add_inv_two])
  let W : DiscreteChannel (Fin 3) (Fin 3) :=
    fun x ↦ if x = 2 then r₀.map (Equiv.swap 0 2) else r₀
  have hrow_eq : ∀ x : Fin 3, pmfShannonEntropyReal (W x) = pmfShannonEntropyReal r₀ :=
    fun x ↦ by
      dsimp only [W]; split_ifs with hx
      · exact pmfShannonEntropyReal_map_of_injective r₀ (Equiv.swap 0 2).injective
      · rfl
  refine ⟨W, fun x₁ x₂ ↦ (hrow_eq x₁).trans (hrow_eq x₂).symm, fun hsym ↦ ?_⟩
  set uY : PMF (Fin 3) := channelOutputPMF (PMF.uniformFintype (Fin 3)) W
  have hr₀ : r₀ 0 = 2⁻¹ ∧ r₀ 1 = 2⁻¹ ∧ r₀ 2 = 0 := ⟨by simp [r₀], by simp [r₀], by simp [r₀]⟩
  have hw2_0 : W 2 0 = 0 := by
    change r₀.map (Equiv.swap 0 2) 0 = 0
    rw [pmf_map_equiv_apply (Equiv.swap 0 2), Equiv.symm_swap, Equiv.swap_apply_left, hr₀.2.2]
  have hw2_1 : W 2 1 = 2⁻¹ := by
    change r₀.map (Equiv.swap 0 2) 1 = 2⁻¹
    rw [pmf_map_equiv_apply (Equiv.swap 0 2), Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hr₀.2.1]
  have hw2_2 : W 2 2 = 2⁻¹ := by
    change r₀.map (Equiv.swap 0 2) 2 = 2⁻¹
    rw [pmf_map_equiv_apply (Equiv.swap 0 2), Equiv.symm_swap, Equiv.swap_apply_right, hr₀.1]
  have huY_val : ∀ y : Fin 3, (uY y).toReal =
      ((W 0 y).toReal + (W 1 y).toReal + (W 2 y).toReal) / 3 := fun y ↦ by
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_three]
    simp only [PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]; ring
  have hu0 : (uY 0).toReal = 1 / 3 := by
    rw [huY_val 0]; change ((r₀ 0).toReal + (r₀ 0).toReal + (W 2 0).toReal) / 3 = 1 / 3
    rw [hr₀.1, hw2_0]; norm_num
  have hu2 : (uY 2).toReal = 1 / 6 := by
    rw [huY_val 2]; change ((r₀ 2).toReal + (r₀ 2).toReal + (W 2 2).toReal) / 3 = 1 / 6
    rw [hr₀.2.2, hw2_2]; norm_num
  have hsum := hsym.2 0 2
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  change (r₀ 0).toReal * Real.log (uY 0).toReal + (r₀ 1).toReal * Real.log (uY 1).toReal +
      (r₀ 2).toReal * Real.log (uY 2).toReal =
    (W 2 0).toReal * Real.log (uY 0).toReal + (W 2 1).toReal * Real.log (uY 1).toReal +
      (W 2 2).toReal * Real.log (uY 2).toReal at hsum
  rw [hr₀.1, hr₀.2.1, hr₀.2.2, hw2_0, hw2_1, hw2_2, hu0, hu2] at hsum
  simp only [ENNReal.toReal_zero, zero_mul, add_zero, zero_add, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at hsum
  have hexp := congrArg Real.exp (show Real.log (1 / 3 : ℝ) = Real.log (1 / 6 : ℝ) by linarith)
  rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
  norm_num at hexp

end ChannelWitnesses
end InformationTheory
end
