module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Renyi.MutualInformation

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Channel Rényi Capacities: Foundations and Sibson Mutual Information

This module develops natural-logarithm Shannon capacity $C_{\mathrm{nat}}(W)$ built on
`InformationTheory.channelMutualInfoNat`, the kernel bridge connecting discrete channels with
measure-theoretic Rényi divergence and Sibson mutual information, the finite-alphabet channel
Sibson mutual information $I_\alpha(p, W)$ with closed-form properties, and the extended-order
Rényi channel capacity $R_\alpha(W) = \sup_{p \in \mathrm{PMF}(X)} I_\alpha(p, W)$ for
$\alpha \in [0, \infty]$.

## Main declarations

- `InformationTheory.natInfoCapacity`, `InformationTheory.natInfoCapacity_def`,
  `InformationTheory.bddAbove_range_channelMutualInfoNat`,
  `InformationTheory.channelMutualInfoNat_le_natInfoCapacity`,
  `InformationTheory.natInfoCapacity_eq_log_two_mul_infoCapacity`,
  `InformationTheory.natInfoCapacity_nonneg`,
  `InformationTheory.exists_isMaxOn_channelMutualInfoNat`: natural-logarithm Shannon capacity
  $C_{\mathrm{nat}}(W)$ over `InformationTheory.channelMutualInfoNat` and attainment on
  $\mathrm{PMF}(X)$.
- `InformationTheory.comp_discreteChannelToKernel`,
  `InformationTheory.compProd_discreteChannelToKernel`: composition and semidirect product bridges
  for `discreteChannelToKernel` on `DiscreteChannel`.
- `InformationTheory.channelSibsonMutualInfo`, `InformationTheory.channelSibsonMutualInfo_def`,
  `InformationTheory.ofReal_channelSibsonMutualInfo`,
  `InformationTheory.channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo`,
  `InformationTheory.sibsonPartitionSum`, `InformationTheory.sibsonPartitionSum_def`,
  `InformationTheory.sibsonPartitionSum_pos`,
  `InformationTheory.channelSibsonMutualInfo_ofReal_eq`,
  `InformationTheory.channelSibsonMutualInfo_nonneg`,
  `InformationTheory.channelSibsonMutualInfo_le_log_card_right`,
  `InformationTheory.channelSibsonMutualInfo_le_log_card_left`,
  `InformationTheory.channelSibsonMutualInfo_pure`,
  `InformationTheory.channelSibsonMutualInfo_mono`: finite-alphabet channel Sibson mutual
  information $I_\alpha(p, W)$ and its analytic properties.
- `InformationTheory.renyiCapacity`, `InformationTheory.renyiCapacity_def`,
  `InformationTheory.bddAbove_range_channelSibsonMutualInfo`,
  `InformationTheory.channelSibsonMutualInfo_le_renyiCapacity`,
  `InformationTheory.renyiCapacity_nonneg`, `InformationTheory.renyiCapacity_le_log_card`,
  `InformationTheory.renyiCapacity_le_log_card_left`,
  `InformationTheory.renyiCapacity_eq_zero_of_isEmpty`,
  `InformationTheory.renyiCapacity_mono`,
  `InformationTheory.exists_isMaxOn_channelSibsonMutualInfo_of_pos`: extended-order Rényi channel
  capacity $R_\alpha(W)$ across $\alpha \in [0, \infty]$.

## References

* Tina Shariat, Matt Hoogsteder-Riera, Marco Tomamichel, *Monotonicity of the Rényi channel
  capacity under non-signaling assisted channel simulation*, arXiv:2609.34213 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Natural-logarithm Shannon capacity -/

section NatChannelCapacity

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Natural-logarithm Shannon channel capacity
$C_{\mathrm{nat}}(W) = \sup_{p \in \mathrm{PMF}(X)} I_{\mathrm{nat}}(p, W)$. -/
def natInfoCapacity (W : DiscreteChannel X Y) : ℝ :=
  sSup (Set.range fun p : PMF X ↦ channelMutualInfoNat p W)

/-- Definitional unfolding of `natInfoCapacity`. -/
lemma natInfoCapacity_def (W : DiscreteChannel X Y) :
    natInfoCapacity W = sSup (Set.range fun p : PMF X ↦ channelMutualInfoNat p W) := rfl

/-- `Set.range (channelMutualInfoNat · W)` is bounded above by `Real.log (Fintype.card X)`. -/
theorem bddAbove_range_channelMutualInfoNat (W : DiscreteChannel X Y) :
    BddAbove (Set.range fun p : PMF X ↦ channelMutualInfoNat p W) :=
  ⟨Real.log (Fintype.card X), by
    rintro _ ⟨p, rfl⟩; exact channelMutualInfoNat_le_log_card_left p W⟩

/-- Every input distribution `p` satisfies `channelMutualInfoNat p W ≤ natInfoCapacity W`. -/
theorem channelMutualInfoNat_le_natInfoCapacity (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W ≤ natInfoCapacity W :=
  le_csSup (bddAbove_range_channelMutualInfoNat W) ⟨p, rfl⟩

/-- Exact conversion between natural-logarithm and base-$2$ Shannon capacity:
$C_{\mathrm{nat}}(W) = (\log 2)\, C(W)$. -/
theorem natInfoCapacity_eq_log_two_mul_infoCapacity (W : DiscreteChannel X Y) :
    natInfoCapacity W = Real.log 2 * infoCapacity W := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hempty : IsEmpty (PMF X) := ⟨fun p ↦ by
      obtain ⟨x, _⟩ := p.support_nonempty
      exact IsEmpty.false x⟩
    rw [natInfoCapacity_def, infoCapacity_def, Set.range_eq_empty, Set.range_eq_empty,
      Real.sSup_empty, mul_zero]
  · refine le_antisymm ?_ ?_
    · rw [natInfoCapacity_def]
      refine csSup_le ⟨channelMutualInfoNat (PMF.uniformFintype X) W,
        ⟨PMF.uniformFintype X, rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
      exact mul_le_mul_of_nonneg_left (channelMutualInfo_le_infoCapacity p W) log_two_pos'.le
    · rw [infoCapacity_def, ← le_div_iff₀' log_two_pos']
      refine csSup_le ⟨channelMutualInfo (PMF.uniformFintype X) W,
        ⟨PMF.uniformFintype X, rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [le_div_iff₀' log_two_pos', ← channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
      exact channelMutualInfoNat_le_natInfoCapacity p W

/-- Natural-logarithm Shannon capacity on a nonempty finite input alphabet is nonnegative. -/
theorem natInfoCapacity_nonneg [Nonempty X] (W : DiscreteChannel X Y) :
    0 ≤ natInfoCapacity W :=
  (channelMutualInfoNat_nonneg (PMF.uniformFintype X) W).trans
    (channelMutualInfoNat_le_natInfoCapacity (PMF.uniformFintype X) W)

/-- Extreme-value attainment of natural-logarithm Shannon capacity on `PMF X` when `Nonempty X`. -/
theorem exists_isMaxOn_channelMutualInfoNat [Nonempty X] (W : DiscreteChannel X Y) :
    ∃ p₀ : PMF X, IsMaxOn (fun p : PMF X ↦ channelMutualInfoNat p W) Set.univ p₀ ∧
      channelMutualInfoNat p₀ W = natInfoCapacity W := by
  obtain ⟨p₀, hp₀⟩ := optimalInputSet_nonempty W
  rw [mem_optimalInputSet_iff] at hp₀
  have hmax : IsMaxOn (fun p : PMF X ↦ channelMutualInfoNat p W) Set.univ p₀ := by
    intro p _
    change channelMutualInfoNat p W ≤ channelMutualInfoNat p₀ W
    rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
      channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
    exact mul_le_mul_of_nonneg_left
      ((channelMutualInfo_le_infoCapacity p W).trans_eq hp₀.symm) log_two_pos'.le
  exact ⟨p₀, hmax, by
    rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, hp₀,
      natInfoCapacity_eq_log_two_mul_infoCapacity]⟩

end NatChannelCapacity

/-! ### Markov kernel bridge and finite-alphabet channel Sibson mutual information -/

section ChannelSibsonInfo

/-- Composition of `discreteChannelToKernel W` with `p.toMeasure` equals
`(channelOutputPMF p W).toMeasure`. -/
theorem comp_discreteChannelToKernel {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    discreteChannelToKernel W ∘ₘ p.toMeasure = (channelOutputPMF p W).toMeasure := by
  classical
  let _ := Fintype.ofFinite X
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _), lintegral_fintype,
    PMF.toMeasure_apply_singleton (channelOutputPMF p W) y (measurableSet_singleton y),
    channelOutputPMF_apply_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [discreteChannelToKernel_apply,
    PMF.toMeasure_apply_singleton (W x) y (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton p x (measurableSet_singleton x), mul_comm]

/-- Semidirect product `p.toMeasure ⊗ₘ discreteChannelToKernel W` equals
`(channelJointPMF p W).toMeasure`. -/
theorem compProd_discreteChannelToKernel {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    p.toMeasure ⊗ₘ discreteChannelToKernel W = (channelJointPMF p W).toMeasure := by
  classical
  let _ := Fintype.ofFinite X
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    ← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
    Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp only [indicator_of_mem (Set.mem_singleton x), discreteChannelToKernel_apply]
  rw [PMF.toMeasure_apply_singleton (W x) y (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton p x (measurableSet_singleton x),
    Set.singleton_prod_singleton,
    PMF.toMeasure_apply_singleton (channelJointPMF p W) (x, y) (measurableSet_singleton (x, y)),
    channelJointPMF_apply, mul_comm]

private lemma isProbabilityMeasure_inv_card_smul_count (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] :
    IsProbabilityMeasure ((Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)) := ⟨by
  simp only [_root_.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)⟩

private lemma sibsonMutualInfo_discreteChannel_le_log_card_right {X Y : Type*}
    [Finite X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonMutualInfo α p.toMeasure (discreteChannelToKernel W) ≤
      ENNReal.ofReal (Real.log (Fintype.card Y)) := by
  let _ := Fintype.ofFinite X
  let _ : Nonempty X := p.support_nonempty.nonempty
  let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  let U : Measure Y := (Fintype.card Y : ℝ≥0∞)⁻¹ • Measure.count
  have hU_prob : IsProbabilityMeasure U := isProbabilityMeasure_inv_card_smul_count Y
  calc sibsonMutualInfo α p.toMeasure (discreteChannelToKernel W)
      ≤ sibsonMutualInfo ∞ p.toMeasure (discreteChannelToKernel W) :=
        sibsonMutualInfo_mono p.toMeasure (discreteChannelToKernel W) le_top
    _ ≤ renyiDiv ∞ (p.toMeasure ⊗ₘ discreteChannelToKernel W) (p.toMeasure.prod U) :=
        sibsonMutualInfo_le_of_isProbabilityMeasure ∞ p.toMeasure (discreteChannelToKernel W) U
    _ = maxDiv (p.toMeasure ⊗ₘ discreteChannelToKernel W) (p.toMeasure.prod U) :=
        renyiDiv_top _ _
    _ ≤ ENNReal.ofReal (Real.log (Fintype.card Y)) := by
        have hlog_nn : 0 ≤ Real.log (Fintype.card Y) :=
          Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
        rw [maxDiv_le_ofReal_iff hlog_nn, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
        refine Measure.le_iff.2 fun E _ ↦ ?_
        rw [← (Set.toFinite E).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
        refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
        rw [compProd_discreteChannelToKernel,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
          channelJointPMF_apply, ← Set.singleton_prod_singleton, _root_.smul_apply,
          Measure.prod_prod, smul_eq_mul]
        have hU_sing : U {y} = (Fintype.card Y : ℝ≥0∞)⁻¹ := by simp [U, _root_.smul_apply]
        rw [hU_sing, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
          ENNReal.ofReal_natCast, mul_comm (Fintype.card Y : ℝ≥0∞), mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), mul_one]
        exact mul_le_of_le_one_right zero_le ((W x).coe_le_one y)

private lemma sibsonMutualInfo_discreteChannel_ne_top {X Y : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonMutualInfo α p.toMeasure (discreteChannelToKernel W) ≠ ∞ := by
  let _ := Fintype.ofFinite Y
  exact ((sibsonMutualInfo_discreteChannel_le_log_card_right α p W).trans_lt
    ENNReal.ofReal_lt_top).ne

private lemma sibsonMutualInfo_discreteChannel_eq_top_inst {X Y : Type*} [Finite X]
    (mX : MeasurableSpace X) [MeasurableSingletonClass X]
    (mY : MeasurableSpace Y) [MeasurableSingletonClass Y]
    (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y)
    (hmX : mX = ⊤) (hmY : mY = ⊤) :
    @sibsonMutualInfo X Y mX mY α (@PMF.toMeasure X mX p)
      (@discreteChannelToKernel X Y mX inferInstance mY W) =
      @sibsonMutualInfo X Y ⊤ ⊤ α (@PMF.toMeasure X ⊤ p)
        (@discreteChannelToKernel X Y ⊤ inferInstance ⊤ W) := by
  subst hmX hmY
  rfl

section SibsonDefs

variable {X Y : Type*}

/-- Finite-alphabet channel Sibson mutual information of extended order $\alpha \in [0, \infty]$
between an input distribution `p : PMF X` and a discrete channel `W : DiscreteChannel X Y`:
$I_\alpha(p, W) = \inf_{Q \in \mathrm{PMF}(Y)} D_\alpha(p \ltimes W \Vert p \times Q)$. -/
def channelSibsonMutualInfo (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  (@sibsonMutualInfo X Y ⊤ ⊤ α (@PMF.toMeasure X ⊤ p)
    (@ProbabilityTheory.Kernel.mk X Y ⊤ ⊤
      (fun x ↦ @PMF.toMeasure Y ⊤ (W x)) (fun _ _ ↦ trivial))).toReal

/-- Definitional unfolding of `channelSibsonMutualInfo`. -/
lemma channelSibsonMutualInfo_def (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo α p W =
      (@sibsonMutualInfo X Y ⊤ ⊤ α (@PMF.toMeasure X ⊤ p)
        (@ProbabilityTheory.Kernel.mk X Y ⊤ ⊤
          (fun x ↦ @PMF.toMeasure Y ⊤ (W x)) (fun _ _ ↦ trivial))).toReal := rfl

private lemma channelSibsonMutualInfo_eq_top_toReal
    (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo α p W =
      (@sibsonMutualInfo X Y ⊤ ⊤ α (@PMF.toMeasure X ⊤ p)
        (@discreteChannelToKernel X Y ⊤ inferInstance ⊤ W)).toReal := rfl

/-- Exact equality between `ENNReal.ofReal (channelSibsonMutualInfo α p W)` and
measure-theoretic `sibsonMutualInfo α p.toMeasure (discreteChannelToKernel W)` for any
`MeasurableSingletonClass` measurable structures on `X` and `Y`. -/
theorem ofReal_channelSibsonMutualInfo [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (channelSibsonMutualInfo α p W) =
      sibsonMutualInfo α p.toMeasure (discreteChannelToKernel W) := by
  have hmX : (‹MeasurableSpace X› : MeasurableSpace X) = ⊤ :=
    eq_top_iff.2 fun s _ ↦ (Set.toFinite s).measurableSet
  have hmY : (‹MeasurableSpace Y› : MeasurableSpace Y) = ⊤ :=
    eq_top_iff.2 fun s _ ↦ (Set.toFinite s).measurableSet
  rw [channelSibsonMutualInfo_eq_top_toReal,
    ← sibsonMutualInfo_discreteChannel_eq_top_inst ‹_› ‹_› α p W hmX hmY]
  exact ENNReal.ofReal_toReal (sibsonMutualInfo_discreteChannel_ne_top α p W)

/-- Exact equality between `channelSibsonMutualInfo α p W` and
`(sibsonMutualInfo α p.toMeasure (discreteChannelToKernel W)).toReal`. -/
theorem channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo α p W =
      (sibsonMutualInfo α p.toMeasure (discreteChannelToKernel W)).toReal := by
  have hmX : (‹MeasurableSpace X› : MeasurableSpace X) = ⊤ :=
    eq_top_iff.2 fun s _ ↦ (Set.toFinite s).measurableSet
  have hmY : (‹MeasurableSpace Y› : MeasurableSpace Y) = ⊤ :=
    eq_top_iff.2 fun s _ ↦ (Set.toFinite s).measurableSet
  rw [channelSibsonMutualInfo_eq_top_toReal,
    ← sibsonMutualInfo_discreteChannel_eq_top_inst ‹_› ‹_› α p W hmX hmY]

/-- Finite-alphabet Sibson partition function
$Z_\alpha(p, W) = \sum_{y \in Y} (\sum_{x \in X} p(x)\, W(y \mid x)^\alpha)^{1/\alpha}$. -/
def sibsonPartitionSum [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) : ℝ :=
  ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹

/-- Definitional unfolding of `sibsonPartitionSum`. -/
lemma sibsonPartitionSum_def [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) :
    sibsonPartitionSum α p W =
      ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹ := rfl

private lemma sibsonPartitionSum_pos_aux [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y) :
    0 < sibsonPartitionSum α p W := by
  have hpos := sibsonPartition_pos α p.toMeasure (discreteChannelToKernel W)
  rw [sibsonPartition_def] at hpos
  have hp_sing : ∀ x : X, p.toMeasure {x} = p x := fun x ↦
    PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)
  have hW_sing : ∀ (x : X) (y : Y), (discreteChannelToKernel W x) {y} = W x y := fun x y ↦ by
    rw [discreteChannelToKernel_apply]
    exact PMF.toMeasure_apply_singleton (W x) y (measurableSet_singleton y)
  simpa only [sibsonPartitionSum_def, hp_sing, hW_sing] using hpos

/-- Strict positivity $Z_\alpha(p, W) > 0$ of the finite-alphabet Sibson partition sum. -/
theorem sibsonPartitionSum_pos [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) :
    0 < sibsonPartitionSum α p W :=
  @sibsonPartitionSum_pos_aux X Y _ _ ⊤
    (@MeasurableSingletonClass.mk X ⊤ fun _ ↦ trivial) ⊤
    (@MeasurableSingletonClass.mk Y ⊤ fun _ ↦ trivial) α p W

private lemma sibsonPartitionSum_le_one_of_lt_one [Fintype X] [Fintype Y] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonPartitionSum α p W ≤ 1 := by
  calc sibsonPartitionSum α p W
      = ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹ := rfl
    _ ≤ ∑ y : Y, ∑ x : X, (p x).toReal * ((W x y).toReal ^ α) ^ α⁻¹ := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        exact Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
          (fun x ↦ (p x).toReal) (fun x ↦ (W x y).toReal ^ α)
          (fun _ _ ↦ ENNReal.toReal_nonneg) p.sum_toReal_eq_one
          (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α)
          (one_le_inv₀ hα₀ |>.mpr hα₁.le)
    _ = ∑ y : Y, ∑ x : X, (p x).toReal * (W x y).toReal := by
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
    _ = ∑ x : X, (p x).toReal * ∑ y : Y, (W x y).toReal := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 1 := by
        simp_rw [(W _).sum_toReal_eq_one, mul_one, p.sum_toReal_eq_one]

private lemma one_le_sibsonPartitionSum_of_one_lt [Fintype X] [Fintype Y] {α : ℝ} (hα : 1 < α)
    (p : PMF X) (W : DiscreteChannel X Y) :
    1 ≤ sibsonPartitionSum α p W := by
  calc (1 : ℝ)
      = ∑ x : X, (p x).toReal * ∑ y : Y, (W x y).toReal := by
        simp_rw [(W _).sum_toReal_eq_one, mul_one, p.sum_toReal_eq_one]
    _ = ∑ y : Y, ∑ x : X, (p x).toReal * (W x y).toReal := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ (1 / α) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        exact Real.arith_mean_le_rpow_mean Finset.univ
          (fun x ↦ (p x).toReal) (fun x ↦ (W x y).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) p.sum_toReal_eq_one
          (fun _ _ ↦ ENNReal.toReal_nonneg) hα.le
    _ = sibsonPartitionSum α p W := by simp [sibsonPartitionSum_def, one_div]

private lemma channelSibsonMutualInfo_ofReal_eq_aux [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo (ENNReal.ofReal α) p W =
      α / (α - 1) * Real.log (sibsonPartitionSum α p W) := by
  have hEq := sibsonMutualInfo_ofReal_eq p.toMeasure (discreteChannelToKernel W) hα₀ hα₁
  have hp_sing : ∀ x : X, p.toMeasure {x} = p x := fun x ↦
    PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)
  have hW_sing : ∀ (x : X) (y : Y), (discreteChannelToKernel W x) {y} = W x y := fun x y ↦ by
    rw [discreteChannelToKernel_apply]
    exact PMF.toMeasure_apply_singleton (W x) y (measurableSet_singleton y)
  have hpart : sibsonPartition α p.toMeasure (discreteChannelToKernel W) =
      sibsonPartitionSum α p W := by
    simp only [sibsonPartition_def, sibsonPartitionSum_def, hp_sing, hW_sing]
  have hZpos : 0 < sibsonPartitionSum α p W := sibsonPartitionSum_pos α p W
  have hnn : 0 ≤ α / (α - 1) * Real.log (sibsonPartitionSum α p W) := by
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · have hlog : Real.log (sibsonPartitionSum α p W) ≤ 0 :=
        Real.log_nonpos hZpos.le (sibsonPartitionSum_le_one_of_lt_one hα₀ hlt p W)
      exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos hα₀.le (sub_nonpos.2 hlt.le)) hlog
    · have hlog : 0 ≤ Real.log (sibsonPartitionSum α p W) :=
        Real.log_nonneg (one_le_sibsonPartitionSum_of_one_lt hgt p W)
      exact mul_nonneg (div_nonneg hα₀.le (sub_nonneg.2 hgt.le)) hlog
  rw [channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo, hEq, hpart, ENNReal.toReal_ofReal hnn]

/-- Closed-form Sibson mutual information for $\alpha \in (0, 1) \cup (1, \infty)$:
$I_\alpha(p, W) = \frac{\alpha}{\alpha - 1} \log Z_\alpha(p, W)$. -/
theorem channelSibsonMutualInfo_ofReal_eq [Fintype X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo (ENNReal.ofReal α) p W =
      α / (α - 1) * Real.log (sibsonPartitionSum α p W) :=
  @channelSibsonMutualInfo_ofReal_eq_aux X Y _ _ ⊤
    (@MeasurableSingletonClass.mk X ⊤ fun _ ↦ trivial) ⊤
    (@MeasurableSingletonClass.mk Y ⊤ fun _ ↦ trivial)
    α hα₀ hα₁ p W

/-- Finite-alphabet channel Sibson mutual information is always nonnegative:
`0 ≤ channelSibsonMutualInfo α p W`. -/
theorem channelSibsonMutualInfo_nonneg (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ channelSibsonMutualInfo α p W := ENNReal.toReal_nonneg

/-- Output-alphabet cardinality bound on channel Sibson mutual information:
`channelSibsonMutualInfo α p W ≤ Real.log (Fintype.card Y)`. -/
theorem channelSibsonMutualInfo_le_log_card_right [Finite X] [Fintype Y]
    (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo α p W ≤ Real.log (Fintype.card Y) := by
  let _ := Fintype.ofFinite X
  let mX : MeasurableSpace X := ⊤
  let mY : MeasurableSpace Y := ⊤
  have hmX : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  have hmY : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  let _ : Nonempty X := p.support_nonempty.nonempty
  let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  have hlog_nn : 0 ≤ Real.log (Fintype.card Y) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  rw [← ENNReal.ofReal_le_ofReal_iff hlog_nn, ofReal_channelSibsonMutualInfo]
  exact sibsonMutualInfo_discreteChannel_le_log_card_right α p W

/-- Input-alphabet cardinality bound on channel Sibson mutual information:
`channelSibsonMutualInfo α p W ≤ Real.log (Fintype.card X)`. -/
theorem channelSibsonMutualInfo_le_log_card_left [Fintype X] [Finite Y]
    (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo α p W ≤ Real.log (Fintype.card X) := by
  let mX : MeasurableSpace X := ⊤
  let mY : MeasurableSpace Y := ⊤
  have hmX : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  have hmY : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  let _ : Nonempty X := p.support_nonempty.nonempty
  have hlog_nn : 0 ≤ Real.log (Fintype.card X) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  let U : Measure X := (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count
  have hU_prob : IsProbabilityMeasure U := isProbabilityMeasure_inv_card_smul_count X
  let Q : Measure Y := discreteChannelToKernel W ∘ₘ U
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp [measure_univ, hU_prob.measure_univ]⟩
  have hle : sibsonMutualInfo α p.toMeasure (discreteChannelToKernel W) ≤
      ENNReal.ofReal (Real.log (Fintype.card X)) := by
    calc sibsonMutualInfo α p.toMeasure (discreteChannelToKernel W)
        ≤ sibsonMutualInfo ∞ p.toMeasure (discreteChannelToKernel W) :=
          sibsonMutualInfo_mono p.toMeasure (discreteChannelToKernel W) le_top
      _ ≤ renyiDiv ∞ (p.toMeasure ⊗ₘ discreteChannelToKernel W) (p.toMeasure.prod Q) :=
          sibsonMutualInfo_le_of_isProbabilityMeasure ∞ p.toMeasure (discreteChannelToKernel W) Q
      _ = maxDiv (p.toMeasure ⊗ₘ discreteChannelToKernel W) (p.toMeasure.prod Q) :=
          renyiDiv_top _ _
      _ ≤ ENNReal.ofReal (Real.log (Fintype.card X)) := by
          rw [maxDiv_le_ofReal_iff hlog_nn, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
          refine Measure.le_iff.2 fun E _ ↦ ?_
          rw [← (Set.toFinite E).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
          refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
          rw [compProd_discreteChannelToKernel,
            PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
            channelJointPMF_apply, ← Set.singleton_prod_singleton, _root_.smul_apply,
            Measure.prod_prod, smul_eq_mul,
            PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), ENNReal.ofReal_natCast]
          have hQy : (Fintype.card X : ℝ≥0∞)⁻¹ * W x y ≤ Q {y} := by
            rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
              lintegral_fintype]
            refine (le_of_eq ?_).trans
              (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ x))
            rw [discreteChannelToKernel_apply,
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
            simp [U, _root_.smul_apply, mul_comm]
          calc p x * W x y
              = (Fintype.card X : ℝ≥0∞) * (p x * ((Fintype.card X : ℝ≥0∞)⁻¹ * W x y)) := by
                rw [mul_left_comm (p x), ← mul_assoc (Fintype.card X : ℝ≥0∞),
                  ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
                    (ENNReal.natCast_ne_top _), one_mul]
            _ ≤ (Fintype.card X : ℝ≥0∞) * (p x * Q {y}) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQy zero_le) zero_le
  rw [← ENNReal.ofReal_le_ofReal_iff hlog_nn, ofReal_channelSibsonMutualInfo]
  exact hle

/-- Channel Sibson mutual information under a deterministic Dirac input `PMF.pure x₀` vanishes. -/
@[simp, grind =]
theorem channelSibsonMutualInfo_pure [Finite X] [Finite Y]
    (α : ℝ≥0∞) (x₀ : X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo α (PMF.pure x₀) W = 0 := by
  let mX : MeasurableSpace X := ⊤
  let mY : MeasurableSpace Y := ⊤
  have hmX : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  have hmY : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  have hcomp : (PMF.pure x₀).toMeasure ⊗ₘ discreteChannelToKernel W =
      (PMF.pure x₀).toMeasure.prod (discreteChannelToKernel W ∘ₘ (PMF.pure x₀).toMeasure) := by
    refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
    rw [compProd_discreteChannelToKernel,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
      channelJointPMF_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
      PMF.toMeasure_pure, lintegral_dirac, discreteChannelToKernel_apply,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    by_cases hx : x = x₀
    · subst hx; simp [PMF.pure_apply]
    · simp [PMF.pure_apply, hx, Ne.symm hx]
  rw [channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo,
    sibsonMutualInfo_eq_zero_of_compProd_eq α hcomp, ENNReal.toReal_zero]

/-- Monotonicity of `channelSibsonMutualInfo` in the extended order `α ∈ [0, ∞]`. -/
theorem channelSibsonMutualInfo_mono [Finite X] [Finite Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    Monotone (fun α : ℝ≥0∞ ↦ channelSibsonMutualInfo α p W) := by
  intro α β hαβ
  let mX : MeasurableSpace X := ⊤
  let mY : MeasurableSpace Y := ⊤
  have hmX : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  have hmY : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  dsimp only
  rw [channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo,
    channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo]
  exact ENNReal.toReal_mono (sibsonMutualInfo_discreteChannel_ne_top β p W)
    (sibsonMutualInfo_mono p.toMeasure (discreteChannelToKernel W) hαβ)

/-- Order monotonicity $I_\alpha(p, W) \le I_\beta(p, W)$ for $\alpha \le \beta$. -/
theorem channelSibsonMutualInfo_le_channelSibsonMutualInfo [Finite X] [Finite Y]
    (p : PMF X) (W : DiscreteChannel X Y) {α β : ℝ≥0∞} (hαβ : α ≤ β) :
    channelSibsonMutualInfo α p W ≤ channelSibsonMutualInfo β p W :=
  channelSibsonMutualInfo_mono p W hαβ

end SibsonDefs

end ChannelSibsonInfo

/-! ### Extended-order Rényi channel capacity -/

section RenyiCapacityDefs

variable {X Y : Type*}

/-- Extended-order Rényi channel capacity (in nats)
$R_\alpha(W) = \sup_{p \in \mathrm{PMF}(X)} I_\alpha(p, W)$ of a discrete channel
`W : DiscreteChannel X Y` for any order `α : ℝ≥0∞` ($\alpha \in [0, \infty]$). -/
def renyiCapacity (α : ℝ≥0∞) (W : DiscreteChannel X Y) : ℝ :=
  sSup (Set.range fun p : PMF X ↦ channelSibsonMutualInfo α p W)

/-- Definitional unfolding of `renyiCapacity`. -/
lemma renyiCapacity_def (α : ℝ≥0∞) (W : DiscreteChannel X Y) :
    renyiCapacity α W = sSup (Set.range fun p : PMF X ↦ channelSibsonMutualInfo α p W) := rfl

/-- `Set.range (channelSibsonMutualInfo α · W)` is bounded above by `Real.log (Fintype.card Y)`.
-/
theorem bddAbove_range_channelSibsonMutualInfo [Finite X] [Finite Y]
    (α : ℝ≥0∞) (W : DiscreteChannel X Y) :
    BddAbove (Set.range fun p : PMF X ↦ channelSibsonMutualInfo α p W) := by
  let _ := Fintype.ofFinite Y
  exact ⟨Real.log (Fintype.card Y), by
    rintro _ ⟨p, rfl⟩; exact channelSibsonMutualInfo_le_log_card_right α p W⟩

/-- Every input distribution `p` achieves at most `renyiCapacity α W`:
`channelSibsonMutualInfo α p W ≤ renyiCapacity α W`. -/
theorem channelSibsonMutualInfo_le_renyiCapacity [Finite X] [Finite Y]
    (α : ℝ≥0∞) (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo α p W ≤ renyiCapacity α W :=
  le_csSup (bddAbove_range_channelSibsonMutualInfo α W) ⟨p, rfl⟩

/-- When the input alphabet `X` is empty, `renyiCapacity α W = 0`. -/
@[simp]
theorem renyiCapacity_eq_zero_of_isEmpty [IsEmpty X] (α : ℝ≥0∞) (W : DiscreteChannel X Y) :
    renyiCapacity α W = 0 := by
  have hempty : IsEmpty (PMF X) := ⟨fun p ↦ by
    obtain ⟨x, _⟩ := p.support_nonempty
    exact IsEmpty.false x⟩
  rw [renyiCapacity_def, Set.range_eq_empty, Real.sSup_empty]

/-- Rényi channel capacity is always nonnegative: `0 ≤ renyiCapacity α W`. -/
theorem renyiCapacity_nonneg [Finite X] [Finite Y] (α : ℝ≥0∞) (W : DiscreteChannel X Y) :
    0 ≤ renyiCapacity α W := by
  let _ := Fintype.ofFinite X
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · exact (channelSibsonMutualInfo_nonneg α (PMF.uniformFintype X) W).trans
      (channelSibsonMutualInfo_le_renyiCapacity α (PMF.uniformFintype X) W)

/-- Output-alphabet cardinality bound on Rényi channel capacity:
`renyiCapacity α W ≤ Real.log (Fintype.card Y)`. -/
theorem renyiCapacity_le_log_card [Finite X] [Nonempty X] [Fintype Y]
    (α : ℝ≥0∞) (W : DiscreteChannel X Y) :
    renyiCapacity α W ≤ Real.log (Fintype.card Y) := by
  let _ := Fintype.ofFinite X
  rw [renyiCapacity_def]
  exact csSup_le ⟨channelSibsonMutualInfo α (PMF.uniformFintype X) W, ⟨PMF.uniformFintype X, rfl⟩⟩
    fun _ ⟨p, hp⟩ ↦ hp ▸ channelSibsonMutualInfo_le_log_card_right α p W

/-- Input-alphabet cardinality bound on Rényi channel capacity:
`renyiCapacity α W ≤ Real.log (Fintype.card X)`. -/
theorem renyiCapacity_le_log_card_left [Fintype X] [Nonempty X] [Finite Y]
    (α : ℝ≥0∞) (W : DiscreteChannel X Y) :
    renyiCapacity α W ≤ Real.log (Fintype.card X) := by
  rw [renyiCapacity_def]
  exact csSup_le ⟨channelSibsonMutualInfo α (PMF.uniformFintype X) W, ⟨PMF.uniformFintype X, rfl⟩⟩
    fun _ ⟨p, hp⟩ ↦ hp ▸ channelSibsonMutualInfo_le_log_card_left α p W

/-- Order monotonicity of Rényi channel capacity across `α ∈ [0, ∞]`. -/
theorem renyiCapacity_mono [Finite X] [Finite Y] (W : DiscreteChannel X Y) :
    Monotone (fun α : ℝ≥0∞ ↦ renyiCapacity α W) := by
  intro α β hαβ
  dsimp only
  let _ := Fintype.ofFinite X
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · rw [renyiCapacity_def, renyiCapacity_def]
    exact csSup_le
      ⟨channelSibsonMutualInfo α (PMF.uniformFintype X) W, ⟨PMF.uniformFintype X, rfl⟩⟩
      fun _ ⟨p, hp⟩ ↦ hp ▸ (channelSibsonMutualInfo_mono p W hαβ).trans
        (channelSibsonMutualInfo_le_renyiCapacity β p W)

/-- Order monotonicity $R_\alpha(W) \le R_\beta(W)$ for $\alpha \le \beta$. -/
theorem renyiCapacity_le_renyiCapacity [Finite X] [Finite Y] (W : DiscreteChannel X Y)
    {α β : ℝ≥0∞} (hαβ : α ≤ β) :
    renyiCapacity α W ≤ renyiCapacity β W :=
  renyiCapacity_mono W hαβ

/-- Extreme-value attainment of `renyiCapacity (ENNReal.ofReal α) W` on `PMF X` for every finite
positive order `0 < α` with `α ≠ 1` when `Nonempty X`. -/
theorem exists_isMaxOn_channelSibsonMutualInfo_of_pos [Finite X] [Nonempty X] [Finite Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (W : DiscreteChannel X Y) :
    ∃ p₀ : PMF X, IsMaxOn (fun p : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) p W)
      Set.univ p₀ ∧
      channelSibsonMutualInfo (ENNReal.ofReal α) p₀ W = renyiCapacity (ENNReal.ofReal α) W := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let Δ : Set (X → ℝ) := {w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x : X, w x = 1}
  have hΔ_eq : Δ = (⋂ x : X, {w : X → ℝ | 0 ≤ w x}) ∩ {w : X → ℝ | ∑ x : X, w x = 1} := by
    ext w; simp [Δ]
  have hΔ_closed : IsClosed Δ := by
    rw [hΔ_eq]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_sub : Δ ⊆ Set.Icc (0 : X → ℝ) 1 := fun w ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun x ↦ (Finset.single_le_sum (fun x' _ ↦ hw0 x') (Finset.mem_univ x)).trans_eq hw1⟩
  have hΔ_comp : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub
  let u₀ : X → ℝ := fun x ↦ (PMF.uniformFintype X x).toReal
  have hΔ_ne : Δ.Nonempty := ⟨u₀, fun _ ↦ ENNReal.toReal_nonneg,
    (PMF.uniformFintype X).sum_toReal_eq_one⟩
  let Φ : (X → ℝ) → ℝ := fun w ↦
    α / (α - 1) * Real.log (∑ y : Y, (∑ x : X, w x * (W x y).toReal ^ α) ^ α⁻¹)
  have hΦ_cont : ContinuousOn Φ Δ := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun w hw ↦ ?_)
    · fun_prop
    · obtain ⟨hw0, hw1⟩ := hw
      let p : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw0 x, hw1, ENNReal.ofReal_one])
      have hp_toReal : ∀ x, (p x).toReal = w x := fun x ↦ by
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 x)]
      simpa [sibsonPartitionSum_def, hp_toReal] using (sibsonPartitionSum_pos α p W).ne'
  obtain ⟨w₀, ⟨hw₀_nn, hw₀_sum⟩, hw₀_max⟩ := hΔ_comp.exists_isMaxOn hΔ_ne hΦ_cont
  let p₀ : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (w₀ x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw₀_nn x, hw₀_sum, ENNReal.ofReal_one])
  have hp₀_toReal : (fun x ↦ (p₀ x).toReal) = w₀ := funext fun x ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₀_nn x)]
  have hΦ_pmf : ∀ p : PMF X, Φ (fun x ↦ (p x).toReal) =
      channelSibsonMutualInfo (ENNReal.ofReal α) p W := fun p ↦ by
    dsimp [Φ]
    rw [channelSibsonMutualInfo_ofReal_eq hα₀ hα₁, sibsonPartitionSum_def]
  have hmax : IsMaxOn (fun p : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) p W)
      Set.univ p₀ := by
    intro p _
    change channelSibsonMutualInfo (ENNReal.ofReal α) p W ≤
      channelSibsonMutualInfo (ENNReal.ofReal α) p₀ W
    rw [← hΦ_pmf p, ← hΦ_pmf p₀, hp₀_toReal]
    exact hw₀_max ⟨fun _ ↦ ENNReal.toReal_nonneg, p.sum_toReal_eq_one⟩
  refine ⟨p₀, hmax, le_antisymm (channelSibsonMutualInfo_le_renyiCapacity _ p₀ W) ?_⟩
  rw [renyiCapacity_def]
  exact csSup_le ⟨channelSibsonMutualInfo (ENNReal.ofReal α) p₀ W, ⟨p₀, rfl⟩⟩
    fun _ ⟨p, hp⟩ ↦ hp ▸ hmax (Set.mem_univ p)

end RenyiCapacityDefs

end InformationTheory

end
