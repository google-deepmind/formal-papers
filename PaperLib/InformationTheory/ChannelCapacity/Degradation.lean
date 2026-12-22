module

public import PaperLib.InformationTheory.ChannelCapacity.BinaryErasure
public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Mathlib.Data.ZMod.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stochastic Channel Degradation, Binary Memoryless Symmetric Channels, and Erasure Equivalence

This module develops stochastic degradation and degradation equivalence for discrete memoryless
channels `InformationTheory.DiscreteChannel`, defines discrete binary memoryless symmetric
channels (`InformationTheory.IsBMSC`), binary symmetric capacity, binary bit-error probability, and
the binary erasure channel on `ZMod 2` transported from `InformationTheory.binaryErasureChannel`,
and proves data processing monotonicity of mutual information, symmetric capacity, the
Bhattacharyya parameter, and bit-error probability under stochastic degradation, together with the
equivalence of all four criteria on binary erasure channels, under standard Lean axioms.

## Main declarations

* `InformationTheory.ChannelDegraded`, `InformationTheory.channelDegraded_def`,
  `InformationTheory.channelDegraded_refl`, `InformationTheory.channelDegraded_trans`,
  `InformationTheory.channelDegraded_of_map`, `InformationTheory.ChannelEquiv`,
  `InformationTheory.channelEquiv_def`, `InformationTheory.channelEquiv_refl`,
  `InformationTheory.channelEquiv_symm`, `InformationTheory.channelEquiv_trans`:
  stochastic degradation preorder $\preceq$ and degradation equivalence on discrete channels.
* `InformationTheory.IsBMSC`, `InformationTheory.isBMSC_def`,
  `InformationTheory.binarySymmetricCapacity`, `InformationTheory.binarySymmetricCapacity_def`,
  `InformationTheory.binaryErrorProb`, `InformationTheory.binaryErrorProb_def`:
  discrete binary memoryless symmetric channels via output involutions, base-$2$ symmetric capacity,
  and uniform-prior maximum-likelihood bit-error probability.
* `InformationTheory.channelMutualInfo_le_of_channelDegraded`,
  `InformationTheory.binarySymmetricCapacity_le_of_channelDegraded`,
  `InformationTheory.bhattacharyyaCoeff_le_of_channelDegraded`,
  `InformationTheory.binaryErrorProb_le_of_channelDegraded`:
  monotonicity of mutual information, symmetric capacity, Bhattacharyya parameter, and bit-error
  probability under stochastic degradation.
* `InformationTheory.becChannel`, `InformationTheory.becChannel_apply_eq_map_binaryErasureChannel`,
  `InformationTheory.binaryErasureChannel_apply_eq_map_becChannel`,
  `InformationTheory.isBMSC_becChannel`, `InformationTheory.bhattacharyyaCoeff_becChannel`,
  `InformationTheory.binaryErrorProb_becChannel`,
  `InformationTheory.binarySymmetricCapacity_becChannel`,
  `InformationTheory.channelDegraded_becChannel_iff`,
  `InformationTheory.becChannel_tfae`:
  binary erasure channel $\mathrm{BEC}(\varepsilon)$ on `ZMod 2`, transport to/from
  `InformationTheory.binaryErasureChannel`, closed-form parameters, and equivalence of degradation,
  capacity, Bhattacharyya, and error-probability orderings on BECs.

## References

* Liuquan Yao, Zhichao Liu, Yuan Li, Huazi Zhang, Jun Wang, et al., *New Partial Orders of Polar
  Codes for BMSC*, arXiv:2404.06736 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace InformationTheory

/-! ### 1. Stochastic channel degradation and equivalence -/

section Degradation

/-- Stochastic channel degradation `W ⪯ Q`: there exists a post-processing discrete channel
`P : DiscreteChannel Y₂ Y₁` such that `W x = (Q x).bind P` for every input `x : X`. -/
def ChannelDegraded {X Y₁ Y₂ : Type*} (W : DiscreteChannel X Y₁)
    (Q : DiscreteChannel X Y₂) : Prop :=
  ∃ P : DiscreteChannel Y₂ Y₁, ∀ x : X, W x = (Q x).bind P

/-- Definitional expansion of `InformationTheory.ChannelDegraded`. -/
theorem channelDegraded_def {X Y₁ Y₂ : Type*} (W : DiscreteChannel X Y₁)
    (Q : DiscreteChannel X Y₂) :
    ChannelDegraded W Q = (∃ P : DiscreteChannel Y₂ Y₁, ∀ x : X, W x = (Q x).bind P) :=
  (rfl)

/-- Every discrete channel is stochastically degraded with respect to itself. -/
@[refl]
theorem channelDegraded_refl {X Y : Type*} (W : DiscreteChannel X Y) :
    ChannelDegraded W W :=
  ⟨PMF.pure, fun x ↦ (PMF.bind_pure (W x)).symm⟩

/-- Stochastic channel degradation is transitive. -/
theorem channelDegraded_trans {X Y₁ Y₂ Y₃ : Type*} {W₁ : DiscreteChannel X Y₁}
    {W₂ : DiscreteChannel X Y₂} {W₃ : DiscreteChannel X Y₃}
    (h₁₂ : ChannelDegraded W₁ W₂) (h₂₃ : ChannelDegraded W₂ W₃) :
    ChannelDegraded W₁ W₃ := by
  obtain ⟨P₁₂, hP₁₂⟩ := h₁₂
  obtain ⟨P₂₃, hP₂₃⟩ := h₂₃
  refine ⟨fun z ↦ (P₂₃ z).bind P₁₂, fun x ↦ ?_⟩
  rw [hP₁₂ x, hP₂₃ x, PMF.bind_bind]

/-- Deterministic post-processing `W x = (Q x).map f` is a special case of stochastic
degradation. -/
theorem channelDegraded_of_map {X Y₁ Y₂ : Type*} {W : DiscreteChannel X Y₁}
    {Q : DiscreteChannel X Y₂} (f : Y₂ → Y₁) (h : ∀ x : X, W x = (Q x).map f) :
    ChannelDegraded W Q :=
  ⟨fun z ↦ PMF.pure (f z), fun x ↦ (h x).trans (PMF.bind_pure_comp f (Q x)).symm⟩

/-- Mutual stochastic degradation equivalence `W ≡ Q` (`W ⪯ Q` and `Q ⪯ W`). -/
def ChannelEquiv {X Y₁ Y₂ : Type*} (W : DiscreteChannel X Y₁)
    (Q : DiscreteChannel X Y₂) : Prop :=
  ChannelDegraded W Q ∧ ChannelDegraded Q W

/-- Definitional expansion of `InformationTheory.ChannelEquiv`. -/
theorem channelEquiv_def {X Y₁ Y₂ : Type*} (W : DiscreteChannel X Y₁)
    (Q : DiscreteChannel X Y₂) :
    ChannelEquiv W Q = (ChannelDegraded W Q ∧ ChannelDegraded Q W) :=
  (rfl)

/-- Reflexivity of `InformationTheory.ChannelEquiv`. -/
@[refl]
theorem channelEquiv_refl {X Y : Type*} (W : DiscreteChannel X Y) :
    ChannelEquiv W W :=
  ⟨channelDegraded_refl W, channelDegraded_refl W⟩

/-- Symmetry of `InformationTheory.ChannelEquiv`. -/
theorem channelEquiv_symm {X Y₁ Y₂ : Type*} {W : DiscreteChannel X Y₁}
    {Q : DiscreteChannel X Y₂} (h : ChannelEquiv W Q) : ChannelEquiv Q W :=
  ⟨h.2, h.1⟩

/-- Transitivity of `InformationTheory.ChannelEquiv`. -/
theorem channelEquiv_trans {X Y₁ Y₂ Y₃ : Type*} {W₁ : DiscreteChannel X Y₁}
    {W₂ : DiscreteChannel X Y₂} {W₃ : DiscreteChannel X Y₃}
    (h₁₂ : ChannelEquiv W₁ W₂) (h₂₃ : ChannelEquiv W₂ W₃) :
    ChannelEquiv W₁ W₃ :=
  ⟨channelDegraded_trans h₁₂.1 h₂₃.1, channelDegraded_trans h₂₃.2 h₁₂.2⟩

end Degradation

/-! ### 2. Binary memoryless symmetric channels and channel parameters -/

section BMSC

/-- A discrete channel `W : DiscreteChannel (ZMod 2) Y` is a **binary memoryless symmetric
channel (BMSC)** if there exists an output involution `π : Y → Y` (`π ∘ π = id`) satisfying
`W 1 y = W 0 (π y)` for every output `y : Y`. -/
def IsBMSC {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) : Prop :=
  ∃ π : Y → Y, Function.Involutive π ∧ ∀ y : Y, W 1 y = W 0 (π y)

/-- Definitional expansion of `InformationTheory.IsBMSC`. -/
theorem isBMSC_def {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    IsBMSC W = (∃ π : Y → Y, Function.Involutive π ∧ ∀ y : Y, W 1 y = W 0 (π y)) :=
  (rfl)

/-- Equivalence characterization of `InformationTheory.IsBMSC`. -/
@[simp, grind =]
theorem isBMSC_iff {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    IsBMSC W ↔ ∃ π : Y → Y, Function.Involutive π ∧ ∀ y : Y, W 1 y = W 0 (π y) :=
  Iff.rfl

/-- An output bijection preserving channel transition laws transfers `IsBMSC`. -/
theorem isBMSC_of_map_equiv {Y₁ Y₂ : Type*} {W : DiscreteChannel (ZMod 2) Y₁}
    (hW : IsBMSC W) (e : Y₁ ≃ Y₂) :
    IsBMSC (fun x ↦ (W x).map e) := by
  classical
  obtain ⟨π, hπ, hsym⟩ := hW
  refine ⟨fun y ↦ e (π (e.symm y)), fun y ↦ ?_, fun y ↦ ?_⟩
  · simp [hπ (e.symm y)]
  · simp only [PMF.map_apply]
    rw [tsum_eq_single (e.symm y), tsum_eq_single (π (e.symm y))]
    · simp [hsym (e.symm y)]
    · intro a ha
      rw [ite_eq_right fun heq ↦ ha (e.injective heq).symm]
    · intro a ha
      rw [ite_eq_right fun heq ↦ ha (e.symm_apply_eq.mpr heq).symm]

/-- Base-$2$ symmetric capacity $I(W) = I(U_2, W)$ of a binary-input discrete channel, evaluated at
the uniform input distribution on `ZMod 2`. -/
def binarySymmetricCapacity {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) : ℝ :=
  channelMutualInfo (PMF.uniformFintype (ZMod 2)) W

/-- Definitional expansion of `InformationTheory.binarySymmetricCapacity`. -/
theorem binarySymmetricCapacity_def {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    binarySymmetricCapacity W = channelMutualInfo (PMF.uniformFintype (ZMod 2)) W :=
  (rfl)

/-- Symmetric capacity of a binary-input channel is nonnegative. -/
theorem binarySymmetricCapacity_nonneg {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) : 0 ≤ binarySymmetricCapacity W := by
  rw [binarySymmetricCapacity_def]
  exact channelMutualInfo_nonneg (PMF.uniformFintype (ZMod 2)) W

/-- Symmetric capacity of a binary-input channel is at most `1` bit. -/
theorem binarySymmetricCapacity_le_one {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) : binarySymmetricCapacity W ≤ 1 := by
  rw [binarySymmetricCapacity_def]
  have h := channelMutualInfo_le_logb_card_left (PMF.uniformFintype (ZMod 2)) W
  simpa [ZMod.card, Real.logb_self_eq_one one_lt_two] using h

/-- Uniform-prior maximum-likelihood bit-error probability
$P_e(W) = \frac{1}{2} \sum_{y \in Y} \min(W(y \mid 0), W(y \mid 1))$ of a binary-input discrete
channel. -/
def binaryErrorProb {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : Y, min (W 0 y).toReal (W 1 y).toReal

/-- Definitional expansion of `InformationTheory.binaryErrorProb`. -/
theorem binaryErrorProb_def {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) :
    binaryErrorProb W = (1 / 2 : ℝ) * ∑ y : Y, min (W 0 y).toReal (W 1 y).toReal :=
  (rfl)

/-- Bit-error probability `binaryErrorProb W` is nonnegative. -/
theorem binaryErrorProb_nonneg {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) : 0 ≤ binaryErrorProb W := by
  rw [binaryErrorProb_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ ↦
    le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Bit-error probability `binaryErrorProb W` is at most `1 / 2`. -/
theorem binaryErrorProb_le_half {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) : binaryErrorProb W ≤ 1 / 2 := by
  rw [binaryErrorProb_def]
  have hsum : (∑ y : Y, min (W 0 y).toReal (W 1 y).toReal) ≤ 1 := by
    calc
      ∑ y : Y, min (W 0 y).toReal (W 1 y).toReal
        ≤ ∑ y : Y, (W 0 y).toReal := Finset.sum_le_sum fun y _ ↦ min_le_left _ _
      _ = 1 := PMF.sum_toReal_eq_one (W 0)
  linarith

end BMSC

/-! ### 3. Monotonicity under stochastic channel degradation -/

section Monotonicity

private lemma measure_eq_of_discrete_bind {α β : Type*} [Finite α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] (q : PMF α) (f : α → PMF β) :
    (discreteChannelToKernel f) ∘ₘ q.toMeasure = (q.bind f).toMeasure := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton b) (Kernel.measurable _).aemeasurable,
    MeasureTheory.lintegral_fintype,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [discreteChannelToKernel_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm]

private lemma prod_toMeasure_eq {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace X]
    [DiscreteMeasurableSpace Y] (p : PMF X) (q : PMF Y) :
    (p.toMeasure.prod q.toMeasure) = (p.bind fun x ↦ q.map (Prod.mk x)).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    PMF.bind_apply, tsum_eq_single x]
  · classical
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      simp [hy'.symm]
  · intro x' hx'
    classical
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun y' ↦ by simp [hx'.symm]), mul_zero]

private lemma toReal_bind_apply {α β : Type*} [Fintype α] (q : PMF α) (P : α → PMF β) (y : β) :
    ((q.bind P) y).toReal = ∑ z : α, (q z).toReal * (P z y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun z _ ↦ ENNReal.mul_ne_top (q.apply_ne_top z) ((P z).apply_ne_top y)]
  exact Finset.sum_congr rfl fun z _ ↦ ENNReal.toReal_mul

/-- **Data processing inequality for channel degradation**: if `W ⪯ Q`, then
`channelMutualInfo p W ≤ channelMutualInfo p Q` for every input distribution `p`. -/
theorem channelMutualInfo_le_of_channelDegraded {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁]
    [Fintype Y₂] (p : PMF X) {W : DiscreteChannel X Y₁} {Q : DiscreteChannel X Y₂}
    (h : ChannelDegraded W Q) :
    channelMutualInfo p W ≤ channelMutualInfo p Q := by
  obtain ⟨P, hP⟩ := h
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y₁ := ⊤
  let _ : MeasurableSpace Y₂ := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y₁ := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y₂ := ⟨fun _ ↦ trivial⟩
  let κ : ProbabilityTheory.Kernel (X × Y₂) (X × Y₁) :=
    discreteChannelToKernel fun xz : X × Y₂ ↦ (P xz.2).map (Prod.mk xz.1)
  have hjoint : κ ∘ₘ (channelJointPMF p Q).toMeasure = (channelJointPMF p W).toMeasure := by
    rw [measure_eq_of_discrete_bind]
    congr 1
    ext ⟨x, y₁⟩
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, channelJointPMF_apply, hP x,
      PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      classical
      rw [channelJointPMF_apply, PMF.map_apply, tsum_eq_single y₁]
      · simp [mul_assoc]
      · intro y' hy'
        simp [hy'.symm]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      classical
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun y' ↦ by simp [hx'.symm]), mul_zero]
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  have hprod : κ ∘ₘ (p.toMeasure.prod (channelOutputPMF p Q).toMeasure) =
      p.toMeasure.prod (channelOutputPMF p W).toMeasure := by
    rw [prod_toMeasure_eq p (channelOutputPMF p Q), measure_eq_of_discrete_bind,
      prod_toMeasure_eq p (channelOutputPMF p W)]
    congr 1
    ext ⟨x, y₁⟩
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
    have hfst_term : ∀ x' : X, ∀ z : Y₂,
        (p.bind fun a ↦ (channelOutputPMF p Q).map (Prod.mk a)) (x', z) =
          p x' * channelOutputPMF p Q z := fun x' z ↦ by
      classical
      rw [PMF.bind_apply, tsum_eq_single x', PMF.map_apply, tsum_eq_single z]
      · simp
      · intro z' hz'
        simp [hz'.symm]
      · intro a ha
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun z' ↦ by simp [ha.symm]), mul_zero]
    simp_rw [hfst_term]
    rw [Finset.sum_eq_single x]
    · have hout : channelOutputPMF p W = (channelOutputPMF p Q).bind P := by
        rw [channelOutputPMF_def, channelOutputPMF_def, PMF.bind_bind]
        congr 1
        funext x'
        exact hP x'
      have hrhs : (p.bind fun a ↦ (channelOutputPMF p W).map (Prod.mk a)) (x, y₁) =
          p x * channelOutputPMF p W y₁ := by
        classical
        rw [PMF.bind_apply, tsum_eq_single x, PMF.map_apply, tsum_eq_single y₁]
        · simp
        · intro y' hy'
          simp [hy'.symm]
        · intro a ha
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun y' ↦ by simp [ha.symm]), mul_zero]
      rw [hrhs, hout, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      classical
      rw [PMF.map_apply, tsum_eq_single y₁]
      · simp [mul_assoc]
      · intro y' hy'
        simp [hy'.symm]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      classical
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun y' ↦ by simp [hx'.symm]), mul_zero]
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  have hfW : (channelJointPMF p W).toMeasure.fst = p.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
  have hsW : (channelJointPMF p W).toMeasure.snd = (channelOutputPMF p W).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]
  have hfQ : (channelJointPMF p Q).toMeasure.fst = p.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
  have hsQ : (channelJointPMF p Q).toMeasure.snd = (channelOutputPMF p Q).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]
  have hdpi : mutualInfo (channelJointPMF p W).toMeasure ≤
      mutualInfo (channelJointPMF p Q).toMeasure := by
    rw [mutualInfo_def, mutualInfo_def, hfW, hsW, hfQ, hsQ, ← renyiDiv_one, ← renyiDiv_one,
      ← hjoint, ← hprod]
    exact renyiDiv_comp_right_le 1 κ
  have htr := ENNReal.toReal_mono (mutualInfo_ne_top_of_fintype _) hdpi
  rw [← toReal_mutualInfo_channelJointPMF p W, ← toReal_mutualInfo_channelJointPMF p Q]
  exact div_le_div_of_nonneg_right htr (Real.log_pos (by norm_num)).le

/-- Symmetric capacity increases under stochastic degradation: `W ⪯ Q → I(W) ≤ I(Q)`. -/
theorem binarySymmetricCapacity_le_of_channelDegraded {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (ZMod 2) Y₁} {Q : DiscreteChannel (ZMod 2) Y₂}
    (h : ChannelDegraded W Q) :
    binarySymmetricCapacity W ≤ binarySymmetricCapacity Q := by
  rw [binarySymmetricCapacity_def, binarySymmetricCapacity_def]
  exact channelMutualInfo_le_of_channelDegraded (PMF.uniformFintype (ZMod 2)) h

/-- The Bhattacharyya coefficient decreases under stochastic degradation:
if `W ⪯ Q`, then `Z(Q, x₀, x₁) ≤ Z(W, x₀, x₁)`. -/
theorem bhattacharyyaCoeff_le_of_channelDegraded {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel X Y₁} {Q : DiscreteChannel X Y₂}
    (h : ChannelDegraded W Q) (x₀ x₁ : X) :
    bhattacharyyaCoeff Q x₀ x₁ ≤ bhattacharyyaCoeff W x₀ x₁ := by
  obtain ⟨P, hP⟩ := h
  have hpt : ∀ y : Y₁,
      ∑ z : Y₂, Real.sqrt ((Q x₀ z).toReal * (Q x₁ z).toReal) * (P z y).toReal ≤
        Real.sqrt ((W x₀ y).toReal * (W x₁ y).toReal) := by
    intro y
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y₂)
      (fun z ↦ Real.sqrt ((Q x₀ z).toReal * (P z y).toReal))
      (fun z ↦ Real.sqrt ((Q x₁ z).toReal * (P z y).toReal))
    have hlhs : (∑ z : Y₂, Real.sqrt ((Q x₀ z).toReal * (P z y).toReal) *
        Real.sqrt ((Q x₁ z).toReal * (P z y).toReal)) =
        ∑ z : Y₂, Real.sqrt ((Q x₀ z).toReal * (Q x₁ z).toReal) * (P z y).toReal := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        show (Q x₀ z).toReal * (P z y).toReal * ((Q x₁ z).toReal * (P z y).toReal) =
          (Q x₀ z).toReal * (Q x₁ z).toReal * ((P z y).toReal * (P z y).toReal) by ring,
        Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        Real.sqrt_mul_self ENNReal.toReal_nonneg]
    have hrhs0 : (∑ z : Y₂, Real.sqrt ((Q x₀ z).toReal * (P z y).toReal) ^ 2) =
        (W x₀ y).toReal := by
      rw [hP x₀, toReal_bind_apply]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hrhs1 : (∑ z : Y₂, Real.sqrt ((Q x₁ z).toReal * (P z y).toReal) ^ 2) =
        (W x₁ y).toReal := by
      rw [hP x₁, toReal_bind_apply]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rwa [hlhs, hrhs0, hrhs1] at hcs
  calc
    bhattacharyyaCoeff Q x₀ x₁
      = ∑ z : Y₂, Real.sqrt ((Q x₀ z).toReal * (Q x₁ z).toReal) * ∑ y : Y₁, (P z y).toReal := by
        rw [bhattacharyyaCoeff_def]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [PMF.sum_toReal_eq_one (P z), mul_one]
    _ = ∑ y : Y₁, ∑ z : Y₂, Real.sqrt ((Q x₀ z).toReal * (Q x₁ z).toReal) * (P z y).toReal := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ y : Y₁, Real.sqrt ((W x₀ y).toReal * (W x₁ y).toReal) :=
        Finset.sum_le_sum fun y _ ↦ hpt y
    _ = bhattacharyyaCoeff W x₀ x₁ := (bhattacharyyaCoeff_def W x₀ x₁).symm

/-- Binary bit-error probability decreases under stochastic degradation:
if `W ⪯ Q`, then `binaryErrorProb Q ≤ binaryErrorProb W`. -/
theorem binaryErrorProb_le_of_channelDegraded {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (ZMod 2) Y₁} {Q : DiscreteChannel (ZMod 2) Y₂}
    (h : ChannelDegraded W Q) :
    binaryErrorProb Q ≤ binaryErrorProb W := by
  obtain ⟨P, hP⟩ := h
  rw [binaryErrorProb_def, binaryErrorProb_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hpt : ∀ y : Y₁,
      ∑ z : Y₂, min (Q 0 z).toReal (Q 1 z).toReal * (P z y).toReal ≤
        min (W 0 y).toReal (W 1 y).toReal := by
    intro y
    refine le_min ?_ ?_
    · rw [hP 0, toReal_bind_apply]
      exact Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_right (min_le_left _ _) ENNReal.toReal_nonneg
    · rw [hP 1, toReal_bind_apply]
      exact Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_right (min_le_right _ _) ENNReal.toReal_nonneg
  calc
    ∑ z : Y₂, min (Q 0 z).toReal (Q 1 z).toReal
      = ∑ z : Y₂, min (Q 0 z).toReal (Q 1 z).toReal * ∑ y : Y₁, (P z y).toReal := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [PMF.sum_toReal_eq_one (P z), mul_one]
    _ = ∑ y : Y₁, ∑ z : Y₂, min (Q 0 z).toReal (Q 1 z).toReal * (P z y).toReal := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ y : Y₁, min (W 0 y).toReal (W 1 y).toReal := Finset.sum_le_sum fun y _ ↦ hpt y

end Monotonicity

/-! ### 4. Binary erasure channel and ordering equivalences -/

section BinaryErasureChannel

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private def zmod2BoolEquiv : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by rcases zmod2_cases x with rfl | rfl <;> decide
  right_inv b := by cases b <;> decide

private lemma map_option_map_binaryErasureChannel {α : Type*} (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (e : α ≃ Bool) (x : α) :
    (binaryErasureChannel ε hε0 hε1 (e x)).map (Option.map e.symm) =
      erasureChannel ε hε0 hε1 (PMF.pure : DiscreteChannel α α) x := by
  classical
  ext o
  cases o with
  | none =>
    rw [erasureChannel_apply_none, PMF.map_apply, tsum_eq_single (none : Option Bool)]
    · simp
    · intro y hy
      cases y with
      | none => exact False.elim (hy rfl)
      | some b => simp
  | some z =>
    rw [erasureChannel_apply_some, PMF.pure_apply, PMF.map_apply, tsum_eq_single (some (e z))]
    · simp only [Option.map_some, Equiv.symm_apply_apply, ↓reduceIte,
        binaryErasureChannel_apply_some]
      by_cases hzx : z = x
      · subst hzx; simp
      · have he : e z ≠ e x := fun h ↦ hzx (e.injective h)
        simp [hzx, he]
    · intro y hy
      cases y with
      | none => simp
      | some b =>
        rw [ite_eq_right]
        intro heq
        apply hy
        have hb : z = e.symm b := Option.some.inj heq
        rw [hb, Equiv.apply_symm_apply]

/-- The binary erasure channel $\mathrm{BEC}(\varepsilon)$ with binary input `ZMod 2` and erasure
probability $\varepsilon \in [0, 1]$, obtained by transporting
`InformationTheory.binaryErasureChannel` from `Bool` to `ZMod 2`. -/
def becChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DiscreteChannel (ZMod 2) (Option (ZMod 2)) :=
  fun x ↦ (binaryErasureChannel ε hε0 hε1 (zmod2BoolEquiv x)).map
    (Option.map zmod2BoolEquiv.symm)

/-- Definitional expansion of `InformationTheory.becChannel`. -/
theorem becChannel_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    becChannel ε hε0 hε1 = erasureChannel ε hε0 hε1 PMF.pure :=
  funext fun x ↦ map_option_map_binaryErasureChannel ε hε0 hε1 zmod2BoolEquiv x

/-- Transporting `InformationTheory.binaryErasureChannel` along any equivalence
`e : ZMod 2 ≃ Bool` recovers `InformationTheory.becChannel`. -/
theorem becChannel_apply_eq_map_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (e : ZMod 2 ≃ Bool) (x : ZMod 2) :
    becChannel ε hε0 hε1 x =
      (binaryErasureChannel ε hε0 hε1 (e x)).map (Option.map e.symm) := by
  rw [becChannel_def]
  exact (map_option_map_binaryErasureChannel ε hε0 hε1 e x).symm

/-- Transporting `InformationTheory.becChannel` along any equivalence `e : ZMod 2 ≃ Bool` recovers
`InformationTheory.binaryErasureChannel`. -/
theorem binaryErasureChannel_apply_eq_map_becChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (e : ZMod 2 ≃ Bool) (b : Bool) :
    binaryErasureChannel ε hε0 hε1 b =
      (becChannel ε hε0 hε1 (e.symm b)).map (Option.map e) := by
  rw [becChannel_apply_eq_map_binaryErasureChannel ε hε0 hε1 e (e.symm b),
    Equiv.apply_symm_apply, PMF.map_comp]
  have hid : Option.map e ∘ Option.map e.symm = id := by
    ext o; cases o <;> simp
  rw [hid, PMF.map_id]

/-- Evaluation of `becChannel ε hε0 hε1 x` at a non-erased symbol `some y`. -/
@[simp, grind =]
theorem becChannel_apply_some (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : ZMod 2) :
    becChannel ε hε0 hε1 x (some y) = if y = x then ENNReal.ofReal (1 - ε) else 0 := by
  rw [becChannel_def, erasureChannel_apply_some, PMF.pure_apply]
  split_ifs <;> simp

/-- Evaluation of `becChannel ε hε0 hε1 x` at the erasure symbol `none`. -/
@[simp, grind =]
theorem becChannel_apply_none (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ZMod 2) :
    becChannel ε hε0 hε1 x none = ENNReal.ofReal ε := by
  rw [becChannel_def, erasureChannel_apply_none]

/-- Every binary erasure channel `becChannel ε hε0 hε1` is a BMSC. -/
theorem isBMSC_becChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsBMSC (becChannel ε hε0 hε1) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  refine ⟨Option.map (· + 1), fun o ↦ ?_, fun o ↦ ?_⟩
  · cases o with
    | none => rfl
    | some z =>
      change some (z + 1 + 1) = some z
      rcases zmod2_cases z with rfl | rfl <;> rfl
  · cases o with
    | none => simp
    | some z =>
      change becChannel ε hε0 hε1 1 (some z) = becChannel ε hε0 hε1 0 (some (z + 1))
      rcases zmod2_cases z with rfl | rfl
      · simp [show (0 : ZMod 2) + 1 = 1 by decide, h01, h10]
      · simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- The Bhattacharyya parameter of `becChannel ε hε0 hε1` equals `ε`. -/
@[simp, grind =]
theorem bhattacharyyaCoeff_becChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    bhattacharyyaCoeff (becChannel ε hε0 hε1) 0 1 = ε := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [bhattacharyyaCoeff_def, Fintype.sum_option]
  simp only [becChannel_apply_none, becChannel_apply_some, ENNReal.toReal_ofReal hε0,
    ← sq, Real.sqrt_sq hε0]
  have hsum : (∑ x : ZMod 2, Real.sqrt ((if x = 0 then ENNReal.ofReal (1 - ε) else 0).toReal *
      (if x = 1 then ENNReal.ofReal (1 - ε) else 0).toReal)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases zmod2_cases x with rfl | rfl <;> simp [h01, h10]
  rw [hsum, add_zero]

/-- The uniform-prior bit-error probability of `becChannel ε hε0 hε1` equals `ε / 2`. -/
@[simp, grind =]
theorem binaryErrorProb_becChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binaryErrorProb (becChannel ε hε0 hε1) = ε / 2 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [binaryErrorProb_def, Fintype.sum_option]
  simp only [becChannel_apply_none, becChannel_apply_some, ENNReal.toReal_ofReal hε0, min_self]
  have hsum : (∑ x : ZMod 2, min (if x = 0 then ENNReal.ofReal (1 - ε) else 0).toReal
      (if x = 1 then ENNReal.ofReal (1 - ε) else 0).toReal) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases zmod2_cases x with rfl | rfl <;> simp [h01, h10]
  rw [hsum, add_zero]
  ring

/-- The base-$2$ symmetric capacity of `becChannel ε hε0 hε1` equals `1 - ε`. -/
@[simp, grind =]
theorem binarySymmetricCapacity_becChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binarySymmetricCapacity (becChannel ε hε0 hε1) = 1 - ε := by
  rw [binarySymmetricCapacity_def, becChannel_def, channelMutualInfo_erasureChannel]
  have hpure : channelMutualInfo (PMF.uniformFintype (ZMod 2))
      (PMF.pure : DiscreteChannel (ZMod 2) (ZMod 2)) = 1 := by
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hout : channelOutputPMF (PMF.uniformFintype (ZMod 2))
        (PMF.pure : DiscreteChannel (ZMod 2) (ZMod 2)) =
        PMF.uniformFintype (ZMod 2) := by
      rw [channelOutputPMF_def, PMF.bind_pure]
    have hent_unif : pmfShannonEntropyReal (PMF.uniformFintype (ZMod 2)) = Real.log 2 := by
      simpa [ZMod.card] using
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (ZMod 2))).mpr rfl
    have hcond : (∑ x : ZMod 2, (PMF.uniformFintype (ZMod 2) x).toReal *
        pmfShannonEntropyReal (PMF.pure x)) = 0 := by
      simp [pmfShannonEntropyReal_pure]
    rw [channelMutualInfo_def, hout, hent_unif, hcond, sub_zero, div_self hlog2]
  rw [hpure, mul_one]

/-- One binary erasure channel is degraded with respect to another if and only if its erasure
probability is larger or equal: `BEC(ε₁) ⪯ BEC(ε₂) ↔ ε₂ ≤ ε₁`. -/
theorem channelDegraded_becChannel_iff {ε₁ ε₂ : ℝ} (h₁₀ : 0 ≤ ε₁) (h₁₁ : ε₁ ≤ 1)
    (h₂₀ : 0 ≤ ε₂) (h₂₁ : ε₂ ≤ 1) :
    ChannelDegraded (becChannel ε₁ h₁₀ h₁₁) (becChannel ε₂ h₂₀ h₂₁) ↔ ε₂ ≤ ε₁ := by
  constructor
  · intro hdeg
    have hz := bhattacharyyaCoeff_le_of_channelDegraded hdeg 0 1
    simpa [bhattacharyyaCoeff_becChannel] using hz
  · intro hle
    by_cases hε₂ : ε₂ = 1
    · subst hε₂
      have hε₁ : ε₁ = 1 := le_antisymm h₁₁ hle
      subst hε₁
      refine ⟨fun _ ↦ PMF.pure none, fun x ↦ ?_⟩
      ext o
      cases o with
      | none => simp [PMF.bind_const]
      | some z =>
        rw [PMF.bind_const]
        simp
    · have hlt : ε₂ < 1 := lt_of_le_of_ne h₂₁ hε₂
      have hden : 0 < 1 - ε₂ := sub_pos.mpr hlt
      let δ : ℝ := (ε₁ - ε₂) / (1 - ε₂)
      have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hle) hden.le
      have hδ1 : δ ≤ 1 := by
        rw [div_le_one hden]
        linarith
      let P : DiscreteChannel (Option (ZMod 2)) (Option (ZMod 2)) :=
        fun o ↦ match o with
          | none => PMF.pure none
          | some z => PMF.ofFintype
              (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - δ else δ))
              (by simp [← ENNReal.ofReal_add, hδ0, sub_nonneg.mpr hδ1]) |>.bind
                fun b ↦ if b then PMF.pure (some z) else PMF.pure none
      refine ⟨P, fun x ↦ ?_⟩
      have hprod1 : (1 - ε₂) * (1 - δ) = 1 - ε₁ := by
        dsimp [δ]
        field_simp [hden.ne']
        ring
      have hsum_none : ε₂ + (1 - ε₂) * δ = ε₁ := by
        dsimp [δ]
        field_simp [hden.ne']
        ring
      ext o
      cases o with
      | none =>
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_option, becChannel_apply_none,
          becChannel_apply_none]
        have hP_none : P none none = 1 := by simp [P]
        have hP_some : ∀ z : ZMod 2, P (some z) none = ENNReal.ofReal δ := fun z ↦ by
          change ((PMF.ofFintype
              (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - δ else δ)) _).bind
              fun b ↦ if b then PMF.pure (some z) else PMF.pure none) none = ENNReal.ofReal δ
          rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
          simp [PMF.ofFintype_apply]
        simp_rw [hP_none, hP_some, mul_one, becChannel_apply_some]
        have hsum_z : (∑ z : ZMod 2,
            (if z = x then ENNReal.ofReal (1 - ε₂) else 0) * ENNReal.ofReal δ) =
            ENNReal.ofReal (1 - ε₂) * ENNReal.ofReal δ := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro z _ hzx
            simp [hzx]
          · intro hx
            exact False.elim (hx (Finset.mem_univ x))
        rw [hsum_z, ← ENNReal.ofReal_mul (sub_nonneg.mpr h₂₁),
          ← ENNReal.ofReal_add h₂₀ (mul_nonneg (sub_nonneg.mpr h₂₁) hδ0), hsum_none]
      | some w =>
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_option, becChannel_apply_some]
        have hP_none : P none (some w) = 0 := by simp [P]
        have hP_some : ∀ z : ZMod 2,
            P (some z) (some w) = if w = z then ENNReal.ofReal (1 - δ) else 0 := fun z ↦ by
          change ((PMF.ofFintype
              (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - δ else δ)) _).bind
              fun b ↦ if b then PMF.pure (some z) else PMF.pure none) (some w) =
            if w = z then ENNReal.ofReal (1 - δ) else 0
          rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
          simp [PMF.ofFintype_apply]
        simp_rw [hP_none, mul_zero, zero_add, hP_some, becChannel_apply_some]
        by_cases hwx : w = x
        · subst hwx
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single w]
          · simp [← ENNReal.ofReal_mul (sub_nonneg.mpr h₂₁), hprod1]
          · intro z _ hzw
            simp [hzw, Ne.symm hzw]
          · intro hw
            exact False.elim (hw (Finset.mem_univ w))
        · simp only [hwx, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hzx : z = x
          · subst hzx
            simp [hwx]
          · simp [hzx]

/-- **Equivalence of orderings on binary erasure channels**: for two BECs
$W = \mathrm{BEC}(\varepsilon_1)$ and $Q = \mathrm{BEC}(\varepsilon_2)$, stochastic degradation
$W \preceq Q$, capacity ordering $I(W) \le I(Q)$, Bhattacharyya ordering $Z(Q) \le Z(W)$, and
error-probability ordering $P_e(Q) \le P_e(W)$ are all mutually equivalent. -/
theorem becChannel_tfae {ε₁ ε₂ : ℝ} (h₁₀ : 0 ≤ ε₁) (h₁₁ : ε₁ ≤ 1)
    (h₂₀ : 0 ≤ ε₂) (h₂₁ : ε₂ ≤ 1) :
    List.TFAE
      [ChannelDegraded (becChannel ε₁ h₁₀ h₁₁) (becChannel ε₂ h₂₀ h₂₁),
       binarySymmetricCapacity (becChannel ε₁ h₁₀ h₁₁) ≤
         binarySymmetricCapacity (becChannel ε₂ h₂₀ h₂₁),
       bhattacharyyaCoeff (becChannel ε₂ h₂₀ h₂₁) 0 1 ≤
         bhattacharyyaCoeff (becChannel ε₁ h₁₀ h₁₁) 0 1,
       binaryErrorProb (becChannel ε₂ h₂₀ h₂₁) ≤
         binaryErrorProb (becChannel ε₁ h₁₀ h₁₁)] := by
  have h0 : ChannelDegraded (becChannel ε₁ h₁₀ h₁₁) (becChannel ε₂ h₂₀ h₂₁) ↔ ε₂ ≤ ε₁ :=
    channelDegraded_becChannel_iff h₁₀ h₁₁ h₂₀ h₂₁
  have h1 : binarySymmetricCapacity (becChannel ε₁ h₁₀ h₁₁) ≤
      binarySymmetricCapacity (becChannel ε₂ h₂₀ h₂₁) ↔ ε₂ ≤ ε₁ := by
    simp only [binarySymmetricCapacity_becChannel]
    constructor <;> intro h <;> linarith
  have h2 : bhattacharyyaCoeff (becChannel ε₂ h₂₀ h₂₁) 0 1 ≤
      bhattacharyyaCoeff (becChannel ε₁ h₁₀ h₁₁) 0 1 ↔ ε₂ ≤ ε₁ := by
    simp [bhattacharyyaCoeff_becChannel]
  have h3 : binaryErrorProb (becChannel ε₂ h₂₀ h₂₁) ≤
      binaryErrorProb (becChannel ε₁ h₁₀ h₁₁) ↔ ε₂ ≤ ε₁ := by
    simp only [binaryErrorProb_becChannel]
    constructor <;> intro h <;> linarith
  tfae_have 1 ↔ 2 := h0.trans h1.symm
  tfae_have 2 ↔ 3 := h1.trans h2.symm
  tfae_have 3 ↔ 4 := h2.trans h3.symm
  tfae_finish

end BinaryErasureChannel

end InformationTheory

end
