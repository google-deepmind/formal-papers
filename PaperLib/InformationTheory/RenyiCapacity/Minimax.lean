module

public import PaperLib.InformationTheory.RenyiCapacity.Basic

import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sibson Tilted Output Distributions, KKT Optimality, and Csiszár Minimax Duality

This module develops the Sibson output geometry and minimax theory of finite-alphabet Rényi channel
capacity $R_\alpha(W)$:

1. **Sibson Tilted PMF and KKT Optimality**: the discrete tilted output distribution
   $q_{\alpha, p}^*$, Pythagorean decomposition and unique attainment of $I_\alpha(p, W)$,
   Karush–Kuhn–Tucker optimality conditions, and uniqueness of the capacity-achieving output law.
2. **Csiszár Minimax Duality and Exponential Rényi Centers**: input-supremum reduction across
   all extended orders $\alpha \in [0, \infty]$, Csiszár's minimax identity, unique output
   minimizer characterization, and exponential Rényi-center representations in both $0 < \alpha < 1$
   and $\alpha > 1$ (including full output domination in the supercritical regime).

## Main declarations

- `InformationTheory.sibsonTiltedPMF`, `InformationTheory.sibsonTiltedPMF_def`,
  `InformationTheory.sibsonTiltedPMF_apply`, `InformationTheory.toReal_sibsonTiltedPMF_apply`,
  `InformationTheory.sibsonTiltedPMF_toMeasure_eq`,
  `InformationTheory.renyiDiv_compProd_prod_eq_add_sibson_pmf`,
  `InformationTheory.renyiDiv_compProd_prod_eq_channelSibsonMutualInfo_iff`,
  `InformationTheory.isMaxOn_channelSibsonMutualInfo_iff_kkt`,
  `InformationTheory.sibsonTiltedPMF_eq_of_isMaxOn`: Sibson tilted PMF, KKT optimality, and
  uniqueness of the optimal output law.
- `InformationTheory.iSup_pmf_renyiDiv_eq_iSup_input`,
  `InformationTheory.renyiCapacity_eq_iInf_iSup_renyiDiv_of_pos`,
  `InformationTheory.isMinOn_iSup_renyiDiv_iff_eq_sibsonTiltedPMF`,
  `InformationTheory.exists_renyiCenter_of_lt_one`,
  `InformationTheory.exp_sub_one_mul_renyiCapacity_eq_iSup_iInf`,
  `InformationTheory.exists_renyiCenter_of_one_lt`,
  `InformationTheory.exp_sub_one_mul_renyiCapacity_eq_iInf_iSup`,
  `InformationTheory.ennreal_exp_sub_one_mul_renyiCapacity_eq_iInf_iSup`: Csiszár minimax duality
  and exponential Rényi-center representations.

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

/-! ### Private measure and Hellinger–Rényi helpers -/

section Helpers

private lemma channelJointPMF_toMeasure_singleton {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) :
    (channelJointPMF p W).toMeasure {(x, y)} = p x * W x y := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
    channelJointPMF_apply]

private lemma prod_toMeasure_singleton {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (p : PMF X) (Q : Measure Y) [SFinite Q] (x : X) (y : Y) :
    (p.toMeasure.prod Q) {(x, y)} = p x * Q {y} := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]

private lemma sibsonPartition_discreteChannel_eq {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonPartition α p.toMeasure (discreteChannelToKernel W) = sibsonPartitionSum α p W := by
  rw [sibsonPartition_def, sibsonPartitionSum_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton p x (measurableSet_singleton x),
    discreteChannelToKernel_apply,
    PMF.toMeasure_apply_singleton (W x) y (measurableSet_singleton y)]

end Helpers

/-! ### Sibson tilted PMF and Karush–Kuhn–Tucker optimality -/

section TiltedAndKKT

/-- Order-$\alpha$ Sibson tilted output distribution $q_{\alpha, p}^* \in \mathrm{PMF}(Y)$ given by
$q_{\alpha, p}^*(y) = Z_\alpha(p, W)^{-1} (\sum_{x \in X} p(x)\, W(y \mid x)^\alpha)^{1/\alpha}$. -/
def sibsonTiltedPMF {X Y : Type*} [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) : PMF Y :=
  PMF.ofFintype
    (fun y : Y ↦ ENNReal.ofReal
      ((sibsonPartitionSum α p W)⁻¹ *
        (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹))
    (by
      have hZ : 0 < sibsonPartitionSum α p W := sibsonPartitionSum_pos α p W
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (inv_nonneg.2 hZ.le)
        (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg ENNReal.toReal_nonneg α)) α⁻¹),
        ← Finset.mul_sum, ← sibsonPartitionSum_def, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `sibsonTiltedPMF`. -/
lemma sibsonTiltedPMF_def {X Y : Type*} [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) :
    sibsonTiltedPMF α p W =
      PMF.ofFintype
        (fun y : Y ↦ ENNReal.ofReal
          ((sibsonPartitionSum α p W)⁻¹ *
            (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹))
        (by
          have hZ : 0 < sibsonPartitionSum α p W := sibsonPartitionSum_pos α p W
          rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (inv_nonneg.2 hZ.le)
            (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (Real.rpow_nonneg ENNReal.toReal_nonneg α)) α⁻¹),
            ← Finset.mul_sum, ← sibsonPartitionSum_def, inv_mul_cancel₀ hZ.ne',
            ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `sibsonTiltedPMF α p W y` in `[0, ∞]`. -/
@[simp, grind =]
theorem sibsonTiltedPMF_apply {X Y : Type*} [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    sibsonTiltedPMF α p W y =
      ENNReal.ofReal
        ((sibsonPartitionSum α p W)⁻¹ *
          (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹) := rfl

/-- Real-valued pointwise evaluation `(sibsonTiltedPMF α p W y).toReal`. -/
theorem toReal_sibsonTiltedPMF_apply {X Y : Type*} [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    (sibsonTiltedPMF α p W y).toReal =
      (sibsonPartitionSum α p W)⁻¹ *
        (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹ := by
  have hZ : 0 < sibsonPartitionSum α p W := sibsonPartitionSum_pos α p W
  rw [sibsonTiltedPMF_apply, ENNReal.toReal_ofReal]
  exact mul_nonneg (inv_nonneg.2 hZ.le)
    (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg α)) α⁻¹)

/-- Measure bridge identifying `(sibsonTiltedPMF α p W).toMeasure` with
`sibsonTiltedMeasure α p.toMeasure (discreteChannelToKernel W)`. -/
theorem sibsonTiltedPMF_toMeasure_eq {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y) :
    (sibsonTiltedPMF α p W).toMeasure =
      sibsonTiltedMeasure α p.toMeasure (discreteChannelToKernel W) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    sibsonTiltedPMF_apply, sibsonTiltedMeasure_singleton, sibsonPartition_discreteChannel_eq]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    discreteChannelToKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- **Sibson–Pythagorean identity for discrete channels**: for $\alpha \in (0, 1) \cup (1, \infty)$,
$D_\alpha(p \ltimes W \Vert p \times q) = D_\alpha(q_{\alpha, p}^* \Vert q) + I_\alpha(p, W)$. -/
theorem renyiDiv_compProd_prod_eq_add_sibson_pmf {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (p : PMF X) (W : DiscreteChannel X Y) (q : PMF Y) :
    renyiDiv (ENNReal.ofReal α) (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure) =
      renyiDiv (ENNReal.ofReal α) (sibsonTiltedPMF α p W).toMeasure q.toMeasure +
        ENNReal.ofReal (channelSibsonMutualInfo (ENNReal.ofReal α) p W) := by
  rw [← compProd_discreteChannelToKernel p W, sibsonTiltedPMF_toMeasure_eq,
    renyiDiv_compProd_prod_eq_add_sibson p.toMeasure (discreteChannelToKernel W) hα₀ hα₁
      q.toMeasure,
    sibsonPartition_discreteChannel_eq, ← channelSibsonMutualInfo_ofReal_eq hα₀ hα₁ p W]

/-- **Unique attainment of channel Sibson mutual information**: for
$\alpha \in (0, 1) \cup (1, \infty)$, $D_\alpha(p \ltimes W \Vert p \times q) = I_\alpha(p, W)$
if and only if $q = q_{\alpha, p}^*$. -/
theorem renyiDiv_compProd_prod_eq_channelSibsonMutualInfo_iff {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (p : PMF X) (W : DiscreteChannel X Y) (q : PMF Y) :
    renyiDiv (ENNReal.ofReal α) (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure) =
      ENNReal.ofReal (channelSibsonMutualInfo (ENNReal.ofReal α) p W) ↔
        q = sibsonTiltedPMF α p W := by
  rw [← compProd_discreteChannelToKernel p W, ofReal_channelSibsonMutualInfo,
    renyiDiv_compProd_prod_eq_sibsonMutualInfo_iff p.toMeasure (discreteChannelToKernel W)
      hα₀ hα₁ q.toMeasure, ← sibsonTiltedPMF_toMeasure_eq]
  exact ⟨fun h ↦ PMF.toMeasure_injective h, fun h ↦ h ▸ rfl⟩

private lemma hellingerIntegral_eq_sum_fintype {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    hellingerIntegral α μ ν = ∑ ω : Ω, μ {ω} ^ α * ν {ω} ^ (1 - α) := by
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · rw [hellingerIntegral_fintype_of_pos_of_le_one μ hα₀ hlt.le,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω ↦ 0 < ν {ω})]
    have hzero : ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ¬ 0 < ν {ω}),
        μ {ω} ^ α * ν {ω} ^ (1 - α) = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by
        have hν0 : ν {ω} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 (Finset.mem_filter.1 hω).2)
        simp [hν0, ENNReal.zero_rpow_of_pos (sub_pos.2 hlt)]
    rw [hzero, add_zero]
  · rw [hellingerIntegral_fintype_of_one_lt μ hgt]
    by_cases hdom : ∀ ω : Ω, ν {ω} = 0 → μ {ω} = 0
    · rw [ite_eq_left hdom, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ω : Ω ↦ 0 < ν {ω})]
      have hzero : ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ¬ 0 < ν {ω}),
          μ {ω} ^ α * ν {ω} ^ (1 - α) = 0 :=
        Finset.sum_eq_zero fun ω hω ↦ by
          have hν0 : ν {ω} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 (Finset.mem_filter.1 hω).2)
          simp [hdom ω hν0, ENNReal.zero_rpow_of_pos hα₀]
      rw [hzero, add_zero]
    · rw [ite_eq_right hdom, eq_comm]
      push Not at hdom
      obtain ⟨ω₀, hν0, hμne⟩ := hdom
      have htop : μ {ω₀} ^ α * ν {ω₀} ^ (1 - α) = ⊤ := by
        rw [hν0, ENNReal.zero_rpow_of_neg (sub_neg.2 hgt),
          ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.2 hμne) (measure_ne_top μ _)).ne']
      exact top_unique (htop ▸ Finset.single_le_sum (f := fun ω : Ω ↦ μ {ω} ^ α * ν {ω} ^ (1 - α))
        (fun _ _ ↦ zero_le) (Finset.mem_univ ω₀))

private lemma hellingerIntegral_channelJointPMF_prod_eq {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1)
    (p : PMF X) (W : DiscreteChannel X Y) (q : PMF Y) :
    hellingerIntegral r (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure) =
      ∑ x : X, p x * hellingerIntegral r (W x).toMeasure q.toMeasure := by
  let _ := Fintype.ofFinite Y
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [hellingerIntegral_zero_fintype, Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [hellingerIntegral_zero_fintype, Finset.sum_filter, Finset.mul_sum,
      channelJointPMF_toMeasure_singleton, prod_toMeasure_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rcases eq_or_ne (p x) 0 with hp0 | hpne
    · simp [hp0]
    · simp [pos_iff_ne_zero, hpne]
  · rw [hellingerIntegral_eq_sum_fintype _ _ hr_pos hr1, Fintype.sum_prod_type]
    simp_rw [hellingerIntegral_eq_sum_fintype _ _ hr_pos hr1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [channelJointPMF_toMeasure_singleton, prod_toMeasure_singleton,
      PMF.toMeasure_apply_singleton (W x) y (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton q y (measurableSet_singleton y)]
    rcases eq_or_ne (p x) 0 with hp0 | hpne
    · simp [hp0, ENNReal.zero_rpow_of_pos hr_pos]
    · have hptop : p x ≠ ⊤ := p.apply_ne_top x
      rw [ENNReal.mul_rpow_of_ne_top hptop ((W x).apply_ne_top y),
        ENNReal.mul_rpow_of_ne_top hptop (q.apply_ne_top y)]
      calc (p x ^ r * W x y ^ r) * (p x ^ (1 - r) * q y ^ (1 - r))
          = (p x ^ r * p x ^ (1 - r)) * (W x y ^ r * q y ^ (1 - r)) := by ring
        _ = p x * (W x y ^ r * q y ^ (1 - r)) := by
            rw [← ENNReal.rpow_add r (1 - r) hpne hptop, add_sub_cancel, ENNReal.rpow_one]

private lemma hellingerIntegral_eq_exp_mul_renyiDiv {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    hellingerIntegral α μ ν =
      EReal.exp (((α - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) μ ν : EReal)) := by
  have hA0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have hA1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα₁ (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  simpa [ENNReal.toReal_ofReal hα₀.le] using
    (exp_mul_renyiDiv (μ := μ) (ν := ν) hA0 hA1 ENNReal.ofReal_ne_top).symm

private lemma renyiDiv_ofReal_order_aux {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α C : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    (0 ≤ C →
      (renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal C ↔
        if α < 1 then ENNReal.ofReal (Real.exp ((α - 1) * C)) ≤ hellingerIntegral α μ ν
        else hellingerIntegral α μ ν ≤ ENNReal.ofReal (Real.exp ((α - 1) * C)))) ∧
    (ENNReal.ofReal C ≤ renyiDiv (ENNReal.ofReal α) μ ν ↔
      if α < 1 then hellingerIntegral α μ ν ≤ ENNReal.ofReal (Real.exp ((α - 1) * C))
      else ENNReal.ofReal (Real.exp ((α - 1) * C)) ≤ hellingerIntegral α μ ν) := by
  have hexp := hellingerIntegral_eq_exp_mul_renyiDiv μ ν hα₀ hα₁
  rw [hexp, ← EReal.exp_coe]
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · simp only [hlt, ↓reduceIte, EReal.exp_le_exp_iff]
    have hneg : α - 1 < 0 := sub_neg.2 hlt
    rcases eq_or_ne (renyiDiv (ENNReal.ofReal α) μ ν) ⊤ with htop | hfin
    · rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_neg hneg]
      refine ⟨fun _ ↦ ?_, ?_⟩
      · rw [le_bot_iff]
        exact iff_of_false (not_le_of_gt ENNReal.ofReal_lt_top) (EReal.coe_ne_bot _)
      · simp
    · set D := renyiDiv (ENNReal.ofReal α) μ ν
      have hD_eq : D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hfin).symm
      have hD_coe : (D : EReal) = (D.toReal : EReal) := by
        conv_lhs => rw [hD_eq]
        rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
      have hmul_iff : ∀ a b : ℝ,
          (((α - 1) * a : ℝ) : EReal) ≤ (((α - 1) * b : ℝ) : EReal) ↔ b ≤ a := fun a b ↦ by
        rw [EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ by by_contra! hlt'; exact h.not_gt (mul_lt_mul_of_neg_left hlt' hneg),
          fun h ↦ mul_le_mul_of_nonpos_left h hneg.le⟩
      refine ⟨fun hC ↦ ?_, ?_⟩
      · rw [hD_coe, ← EReal.coe_mul, hmul_iff]
        conv_lhs => rw [hD_eq]
        rw [ENNReal.ofReal_le_ofReal_iff hC]
      · rw [hD_coe, ← EReal.coe_mul, hmul_iff]
        conv_lhs => rw [hD_eq]
        rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
  · have hnot : ¬ α < 1 := not_lt_of_gt hgt
    simp only [hnot, ↓reduceIte, EReal.exp_le_exp_iff]
    have hpos : 0 < α - 1 := sub_pos.2 hgt
    rcases eq_or_ne (renyiDiv (ENNReal.ofReal α) μ ν) ⊤ with htop | hfin
    · rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hpos]
      refine ⟨fun _ ↦ ?_, ?_⟩
      · rw [top_le_iff]
        exact iff_of_false ENNReal.ofReal_ne_top (not_le_of_gt (EReal.coe_lt_top _))
      · simp
    · set D := renyiDiv (ENNReal.ofReal α) μ ν
      have hD_eq : D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hfin).symm
      have hD_coe : (D : EReal) = (D.toReal : EReal) := by
        conv_lhs => rw [hD_eq]
        rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
      have hmul_iff : ∀ a b : ℝ,
          (((α - 1) * a : ℝ) : EReal) ≤ (((α - 1) * b : ℝ) : EReal) ↔ a ≤ b := fun a b ↦ by
        rw [EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ le_of_mul_le_mul_left h hpos, fun h ↦ mul_le_mul_of_nonneg_left h hpos.le⟩
      refine ⟨fun hC ↦ ?_, ?_⟩
      · rw [hD_coe, ← EReal.coe_mul, hmul_iff]
        conv_lhs => rw [hD_eq]
        rw [ENNReal.ofReal_le_ofReal_iff hC]
      · rw [hD_coe, ← EReal.coe_mul, hmul_iff]
        conv_lhs => rw [hD_eq]
        rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]

private lemma renyiDiv_ofReal_le_ofReal_iff_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α C : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hC : 0 ≤ C) :
    renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal C ↔
      ENNReal.ofReal (Real.exp ((α - 1) * C)) ≤ hellingerIntegral α μ ν := by
  simpa [hα₁] using (renyiDiv_ofReal_order_aux μ ν hα₀ hα₁.ne (C := C)).1 hC

private lemma renyiDiv_ofReal_le_ofReal_iff_of_one_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α C : ℝ} (hα : 1 < α) (hC : 0 ≤ C) :
    renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal C ↔
      hellingerIntegral α μ ν ≤ ENNReal.ofReal (Real.exp ((α - 1) * C)) := by
  simpa [not_lt_of_gt hα] using
    (renyiDiv_ofReal_order_aux μ ν (zero_lt_one.trans hα) hα.ne' (C := C)).1 hC

private lemma ofReal_le_renyiDiv_ofReal_iff_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α C : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ENNReal.ofReal C ≤ renyiDiv (ENNReal.ofReal α) μ ν ↔
      hellingerIntegral α μ ν ≤ ENNReal.ofReal (Real.exp ((α - 1) * C)) := by
  simpa [hα₁] using (renyiDiv_ofReal_order_aux μ ν hα₀ hα₁.ne (C := C)).2

private lemma ofReal_le_renyiDiv_ofReal_iff_of_one_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α C : ℝ} (hα : 1 < α) :
    ENNReal.ofReal C ≤ renyiDiv (ENNReal.ofReal α) μ ν ↔
      ENNReal.ofReal (Real.exp ((α - 1) * C)) ≤ hellingerIntegral α μ ν := by
  simpa [not_lt_of_gt hα] using
    (renyiDiv_ofReal_order_aux μ ν (zero_lt_one.trans hα) hα.ne' (C := C)).2

private lemma renyiDiv_ofReal_eq_ofReal_iff_of_ne_one {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α C : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hC : 0 ≤ C) :
    renyiDiv (ENNReal.ofReal α) μ ν = ENNReal.ofReal C ↔
      hellingerIntegral α μ ν = ENNReal.ofReal (Real.exp ((α - 1) * C)) := by
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · simp [le_antisymm_iff, renyiDiv_ofReal_le_ofReal_iff_of_lt_one μ ν hα₀ hlt hC,
      ofReal_le_renyiDiv_ofReal_iff_of_lt_one μ ν hα₀ hlt, and_comm]
  · simp [le_antisymm_iff, renyiDiv_ofReal_le_ofReal_iff_of_one_lt μ ν hgt hC,
      ofReal_le_renyiDiv_ofReal_iff_of_one_lt μ ν hgt]

private lemma kkt_hellinger_term {X Y : Type*} [Fintype X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (W : DiscreteChannel X Y) (p : PMF X) (x : X) (y : Y)
    (hy : 0 < ∑ x' : X, (p x').toReal * (W x' y).toReal ^ α) :
    W x y ^ α * sibsonTiltedPMF α p W y ^ (1 - α) =
      ENNReal.ofReal (sibsonPartitionSum α p W ^ (α - 1) *
        ((W x y).toReal ^ α * (∑ x' : X, (p x').toReal * (W x' y).toReal ^ α) ^ (α⁻¹ - 1))) := by
  set Z : ℝ := sibsonPartitionSum α p W
  have hZ : 0 < Z := sibsonPartitionSum_pos α p W
  have hq_toReal : (sibsonTiltedPMF α p W y).toReal =
      Z⁻¹ * (∑ x' : X, (p x').toReal * (W x' y).toReal ^ α) ^ α⁻¹ :=
    toReal_sibsonTiltedPMF_apply α p W y
  have hq_pos : 0 < (sibsonTiltedPMF α p W y).toReal := by
    rw [hq_toReal]
    exact mul_pos (inv_pos.2 hZ) (Real.rpow_pos_of_pos hy α⁻¹)
  have hW_pow : W x y ^ α = ENNReal.ofReal ((W x y).toReal ^ α) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le,
      ENNReal.ofReal_toReal ((W x).apply_ne_top y)]
  have hq_pow : sibsonTiltedPMF α p W y ^ (1 - α) =
      ENNReal.ofReal ((sibsonTiltedPMF α p W y).toReal ^ (1 - α)) := by
    rw [← ENNReal.ofReal_rpow_of_pos hq_pos,
      ENNReal.ofReal_toReal ((sibsonTiltedPMF α p W).apply_ne_top y)]
  rw [hW_pow, hq_pow, ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg α)]
  congr 1
  rw [hq_toReal, Real.mul_rpow (inv_nonneg.2 hZ.le) (Real.rpow_nonneg hy.le α⁻¹),
    Real.inv_rpow hZ.le, ← Real.rpow_neg hZ.le, ← Real.rpow_mul hy.le,
    show -(1 - α) = α - 1 by ring, show α⁻¹ * (1 - α) = α⁻¹ - 1 by field_simp]
  ring

private lemma kkt_hellinger_bridge {X Y : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (W : DiscreteChannel X Y) (p : PMF X)
    (x : X) (hzero : ∀ y : Y, (∑ x' : X, (p x').toReal * (W x' y).toReal ^ α) = 0 → W x y = 0) :
    let u : Y → ℝ := fun y ↦ ∑ x' : X, (p x').toReal * (W x' y).toReal ^ α
    let Z : ℝ := sibsonPartitionSum α p W
    let D : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < u y),
      (W x y).toReal ^ α * u y ^ (α⁻¹ - 1)
    hellingerIntegral α (W x).toMeasure (sibsonTiltedPMF α p W).toMeasure =
      ENNReal.ofReal (Z ^ (α - 1) * D) := by
  intro u Z D
  have hZ : 0 < Z := sibsonPartitionSum_pos α p W
  have hu_nn : ∀ y : Y, 0 ≤ u y := fun y ↦ Finset.sum_nonneg fun x' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
  rw [hellingerIntegral_eq_sum_fintype _ _ hα₀ hα₁, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (Real.rpow_pos_of_pos hZ (α - 1)).le
      (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α) (Real.rpow_nonneg (hu_nn y) _)),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ 0 < u y)]
  have hrem : ∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ 0 < u y),
      (W x).toMeasure {y} ^ α * (sibsonTiltedPMF α p W).toMeasure {y} ^ (1 - α) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have hy0 : u y = 0 := le_antisymm (not_lt.1 (Finset.mem_filter.1 hy).2) (hu_nn y)
      rw [PMF.toMeasure_apply_singleton (W x) y (measurableSet_singleton y),
        PMF.toMeasure_apply_singleton (sibsonTiltedPMF α p W) y (measurableSet_singleton y),
        hzero y hy0, ENNReal.zero_rpow_of_pos hα₀, zero_mul]
  rw [hrem, add_zero]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [PMF.toMeasure_apply_singleton (W x) y (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton (sibsonTiltedPMF α p W) y (measurableSet_singleton y)]
  exact kkt_hellinger_term hα₀ W p x y (Finset.mem_filter.1 hy).2

private lemma sum_mix_pure_rpow {X Y : Type*} [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (α : ℝ) (x : X) {a b : ℝ≥0} (hab : a + b = 1) (y : Y) :
    ∑ x' : X, ((p.mix hab (PMF.pure x)) x').toReal * (W x' y).toReal ^ α =
      (a : ℝ) * (∑ x' : X, (p x').toReal * (W x' y).toReal ^ α) +
        (b : ℝ) * (W x y).toReal ^ α := by
  classical
  have hterm : ∀ x' : X, ((p.mix hab (PMF.pure x)) x').toReal * (W x' y).toReal ^ α =
      (a : ℝ) * ((p x').toReal * (W x' y).toReal ^ α) +
        (b : ℝ) * ((PMF.pure x x').toReal * (W x' y).toReal ^ α) := fun x' ↦ by
    rw [PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x'))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure x).apply_ne_top x')),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'; simp [PMF.pure_apply, hx']
  · intro hx'; exact False.elim (hx' (Finset.mem_univ x))

/-- **Karush–Kuhn–Tucker optimality characterization for finite-order Rényi capacity**:
for $\alpha \in (0, 1) \cup (1, \infty)$, an input distribution $p^* \in \mathrm{PMF}(X)$ achieves
$R_\alpha(W)$ if and only if its Sibson tilted output distribution $q^* = q_{\alpha, p^*}^*$
satisfies $D_\alpha(W(\cdot \mid x) \Vert q^*) \le R_\alpha(W)$ for all $x \in X$, with equality
for every $x \in \mathrm{supp}(p^*)$. -/
theorem isMaxOn_channelSibsonMutualInfo_iff_kkt {X Y : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (W : DiscreteChannel X Y) (p : PMF X) :
    IsMaxOn (fun p' : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) p' W) Set.univ p ↔
      (∀ x : X, renyiDiv (ENNReal.ofReal α) (W x).toMeasure (sibsonTiltedPMF α p W).toMeasure ≤
        ENNReal.ofReal (renyiCapacity (ENNReal.ofReal α) W)) ∧
      (∀ x ∈ p.support,
        renyiDiv (ENNReal.ofReal α) (W x).toMeasure (sibsonTiltedPMF α p W).toMeasure =
          ENNReal.ofReal (renyiCapacity (ENNReal.ofReal α) W)) := by
  classical
  let _ : Nonempty X := p.support_nonempty.nonempty
  let mX : MeasurableSpace X := ⊤
  have _ : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  set C : ℝ := renyiCapacity (ENNReal.ofReal α) W
  have hC : 0 ≤ C := renyiCapacity_nonneg _ W
  set qStar : PMF Y := sibsonTiltedPMF α p W
  set Z : ℝ := sibsonPartitionSum α p W
  have hZ : 0 < Z := sibsonPartitionSum_pos α p W
  let u : Y → ℝ := fun y ↦ ∑ x' : X, (p x').toReal * (W x' y).toReal ^ α
  have hu_nn : ∀ y : Y, 0 ≤ u y := fun y ↦ Finset.sum_nonneg fun x' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
  have hZ_eq : Z = ∑ y : Y, u y ^ α⁻¹ := sibsonPartitionSum_def α p W
  let D : X → ℝ := fun x ↦ ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < u y),
    (W x y).toReal ^ α * u y ^ (α⁻¹ - 1)
  have hpD_sum : ∑ x : X, (p x).toReal * D x = Z := by
    simp_rw [D, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hfilter : ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < u y),
        ∑ x : X, (p x).toReal * ((W x y).toReal ^ α * u y ^ (α⁻¹ - 1)) =
        ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < u y), u y ^ α⁻¹ := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy_pos : 0 < u y := (Finset.mem_filter.1 hy).2
      have hterm : ∑ x : X, (p x).toReal * ((W x y).toReal ^ α * u y ^ (α⁻¹ - 1)) =
          u y * u y ^ (α⁻¹ - 1) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        rfl
      rw [hterm, ← Real.rpow_one_add' hy_pos.le (show 1 + (α⁻¹ - 1) ≠ 0 by simp [hα₀.ne']),
        add_sub_cancel]
    rw [hfilter, hZ_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ 0 < u y)]
    have hrem : ∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ 0 < u y), u y ^ α⁻¹ = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have hy0 : u y = 0 := le_antisymm (not_lt.1 (Finset.mem_filter.1 hy).2) (hu_nn y)
        simp [hy0, inv_ne_zero hα₀.ne']
    rw [hrem, add_zero]
  constructor
  · intro hmax
    have hIp_eq : channelSibsonMutualInfo (ENNReal.ofReal α) p W = C := by
      obtain ⟨p₀, _, hp₀_eq⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hα₀ hα₁ W
      exact le_antisymm (channelSibsonMutualInfo_le_renyiCapacity _ p W)
        (calc C = channelSibsonMutualInfo (ENNReal.ofReal α) p₀ W := hp₀_eq.symm
          _ ≤ channelSibsonMutualInfo (ENNReal.ofReal α) p W := hmax (mem_univ p₀))
    have hC_eq : C = α / (α - 1) * Real.log Z := by
      rw [← hIp_eq, channelSibsonMutualInfo_ofReal_eq hα₀ hα₁]
    have hExpC : Real.exp ((α - 1) * C) = Z ^ α := by
      rw [hC_eq, show (α - 1) * (α / (α - 1) * Real.log Z) = α * Real.log Z by field_simp,
        ← Real.log_rpow hZ, Real.exp_log (Real.rpow_pos_of_pos hZ α)]
    have hminZ_of_lt_one : α < 1 → ∀ pt : PMF X, Z ≤ sibsonPartitionSum α pt W := fun hlt pt ↦ by
      have hle : α / (α - 1) * Real.log (sibsonPartitionSum α pt W) ≤
          α / (α - 1) * Real.log Z := by
        have h := hmax (mem_univ pt)
        change channelSibsonMutualInfo (ENNReal.ofReal α) pt W ≤
          channelSibsonMutualInfo (ENNReal.ofReal α) p W at h
        rwa [channelSibsonMutualInfo_ofReal_eq hα₀ hα₁,
          channelSibsonMutualInfo_ofReal_eq hα₀ hα₁] at h
      have hlog : Real.log Z ≤ Real.log (sibsonPartitionSum α pt W) := by
        by_contra! hgt
        exact hle.not_gt (mul_lt_mul_of_neg_left hgt (div_neg_of_pos_of_neg hα₀ (sub_neg.2 hlt)))
      exact (Real.log_le_log_iff hZ (sibsonPartitionSum_pos α pt W)).1 hlog
    have hmaxZ_of_one_lt : 1 < α → ∀ pt : PMF X, sibsonPartitionSum α pt W ≤ Z := fun hgt pt ↦ by
      have hle : α / (α - 1) * Real.log (sibsonPartitionSum α pt W) ≤
          α / (α - 1) * Real.log Z := by
        have h := hmax (mem_univ pt)
        change channelSibsonMutualInfo (ENNReal.ofReal α) pt W ≤
          channelSibsonMutualInfo (ENNReal.ofReal α) p W at h
        rwa [channelSibsonMutualInfo_ofReal_eq hα₀ hα₁,
          channelSibsonMutualInfo_ofReal_eq hα₀ hα₁] at h
      have hlog : Real.log (sibsonPartitionSum α pt W) ≤ Real.log Z :=
        le_of_mul_le_mul_left hle (div_pos hα₀ (sub_pos.2 hgt))
      exact (Real.log_le_log_iff (sibsonPartitionSum_pos α pt W) hZ).1 hlog
    have hzero_of_one_lt : 1 < α → ∀ y : Y, u y = 0 → ∀ x : X, W x y = 0 := by
      intro hgt y hy0 x₀
      by_contra hWne
      have hWpos : 0 < (W x₀ y).toReal :=
        ENNReal.toReal_pos hWne ((W x₀).apply_ne_top y)
      have hexp1 : 0 < 1 - α⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hgt)
      let t : ℝ := min (1 / 2) (((W x₀ y).toReal / (2 * Z)) ^ (1 - α⁻¹)⁻¹)
      have ht0 : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
      have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let a : ℝ≥0 := ⟨1 - t, sub_nonneg.2 ht1.le⟩
      let b : ℝ≥0 := ⟨t, ht0.le⟩
      have hab : a + b = 1 := NNReal.eq (show (1 - t) + t = 1 by ring)
      let pt : PMF X := p.mix hab (PMF.pure x₀)
      have hZ_pt : sibsonPartitionSum α pt W > Z := by
        rw [sibsonPartitionSum_def]
        dsimp only [pt]
        simp_rw [sum_mix_pure_rpow p W α x₀ hab]
        change Z < ∑ y' : Y, ((a : ℝ) * (∑ x' : X, (p x').toReal * (W x' y').toReal ^ α) +
            (b : ℝ) * (W x₀ y').toReal ^ α) ^ α⁻¹
        have hy_term : ((a : ℝ) * u y + (b : ℝ) * (W x₀ y).toReal ^ α) ^ α⁻¹ =
            t ^ α⁻¹ * (W x₀ y).toReal := by
          change ((1 - t) * u y + t * (W x₀ y).toReal ^ α) ^ α⁻¹ = _
          rw [hy0, mul_zero, zero_add,
            Real.mul_rpow ht0.le (Real.rpow_nonneg hWpos.le α),
            ← Real.rpow_mul hWpos.le, mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
        have hother : ∀ y' ∈ Finset.univ.erase y,
            (1 - t) * u y' ^ α⁻¹ ≤ ((a : ℝ) * u y' + (b : ℝ) * (W x₀ y').toReal ^ α) ^ α⁻¹ :=
          fun y' _ ↦ by
            change _ ≤ ((1 - t) * u y' + t * (W x₀ y').toReal ^ α) ^ α⁻¹
            have hle1 : (1 - t) * u y' ≤ (1 - t) * u y' + t * (W x₀ y').toReal ^ α :=
              le_add_of_nonneg_right (mul_nonneg ht0.le (Real.rpow_nonneg ENNReal.toReal_nonneg α))
            have hle2 : ((1 - t) * u y') ^ α⁻¹ ≤
                ((1 - t) * u y' + t * (W x₀ y').toReal ^ α) ^ α⁻¹ :=
              Real.rpow_le_rpow (mul_nonneg (sub_pos.2 ht1).le (hu_nn y')) hle1
                (inv_nonneg.2 hα₀.le)
            rw [Real.mul_rpow (sub_pos.2 ht1).le (hu_nn y')] at hle2
            have h1t : (1 - t) ^ (1 : ℝ) ≤ (1 - t) ^ α⁻¹ :=
              Real.rpow_le_rpow_of_exponent_ge (sub_pos.2 ht1) (sub_le_self 1 ht0.le)
                (inv_le_one_of_one_le₀ hgt.le)
            rw [Real.rpow_one] at h1t
            exact (mul_le_mul_of_nonneg_right h1t (Real.rpow_nonneg (hu_nn y') α⁻¹)).trans hle2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), hy_term]
        have herase_sum : ∑ y' ∈ Finset.univ.erase y, u y' ^ α⁻¹ = Z := by
          have hadd := Finset.add_sum_erase Finset.univ (fun y' : Y ↦ u y' ^ α⁻¹)
            (Finset.mem_univ y)
          rw [hy0, Real.zero_rpow (inv_ne_zero hα₀.ne'), zero_add, ← hZ_eq] at hadd
          exact hadd
        have hsum_ge : t ^ α⁻¹ * (W x₀ y).toReal + (1 - t) * Z ≤
            t ^ α⁻¹ * (W x₀ y).toReal +
              ∑ y' ∈ Finset.univ.erase y,
                ((a : ℝ) * u y' + (b : ℝ) * (W x₀ y').toReal ^ α) ^ α⁻¹ := by
          gcongr
          rw [← herase_sum, Finset.mul_sum]
          exact Finset.sum_le_sum hother
        have ht_pow : Z < t ^ (α⁻¹ - 1) * (W x₀ y).toReal := by
          have h1 : t ^ (1 - α⁻¹) ≤ (W x₀ y).toReal / (2 * Z) := by
            calc t ^ (1 - α⁻¹)
                ≤ (((W x₀ y).toReal / (2 * Z)) ^ (1 - α⁻¹)⁻¹) ^ (1 - α⁻¹) :=
                  Real.rpow_le_rpow ht0.le (min_le_right _ _) hexp1.le
              _ = (W x₀ y).toReal / (2 * Z) := by
                  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hexp1.ne', Real.rpow_one]
          have h2 : (W x₀ y).toReal / (2 * Z) < (W x₀ y).toReal / Z := by
            have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
            calc (W x₀ y).toReal / (2 * Z)
                = (1 / 2) * ((W x₀ y).toReal / Z) := by ring
              _ < 1 * ((W x₀ y).toReal / Z) :=
                  mul_lt_mul_of_pos_right hhalf (div_pos hWpos hZ)
              _ = (W x₀ y).toReal / Z := one_mul _
          have h3 : t ^ (1 - α⁻¹) < (W x₀ y).toReal / Z := h1.trans_lt h2
          rw [show (1 - α⁻¹ : ℝ) = -(α⁻¹ - 1) by ring, Real.rpow_neg ht0.le] at h3
          rw [lt_div_iff₀ hZ] at h3
          calc Z = Z * 1 := (mul_one Z).symm
            _ = Z * (t ^ (α⁻¹ - 1) * (t ^ (α⁻¹ - 1))⁻¹) := by
                rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos ht0 _).ne']
            _ = ((t ^ (α⁻¹ - 1))⁻¹ * Z) * t ^ (α⁻¹ - 1) := by ring
            _ < (W x₀ y).toReal * t ^ (α⁻¹ - 1) :=
                mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos ht0 _)
            _ = t ^ (α⁻¹ - 1) * (W x₀ y).toReal := mul_comm _ _
        have hstrict : Z < t ^ α⁻¹ * (W x₀ y).toReal + (1 - t) * Z := by
          have hsub_pos : 0 < t * (t ^ (α⁻¹ - 1) * (W x₀ y).toReal - Z) :=
            mul_pos ht0 (sub_pos.2 ht_pow)
          have hident : t ^ α⁻¹ * (W x₀ y).toReal + (1 - t) * Z - Z =
              t * (t ^ (α⁻¹ - 1) * (W x₀ y).toReal - Z) := by
            have ht_split : t ^ α⁻¹ = t * t ^ (α⁻¹ - 1) := by
              have hne : 1 + (α⁻¹ - 1) ≠ 0 := by
                rw [add_sub_cancel]
                exact inv_ne_zero hα₀.ne'
              rw [← Real.rpow_one_add' ht0.le hne, add_sub_cancel]
            rw [ht_split]
            ring
          linarith
        exact hstrict.trans_le hsum_ge
      exact (not_lt.2 (hmaxZ_of_one_lt hgt pt)) hZ_pt
    have hD_ineq : ∀ x : X, (α < 1 → Z ≤ D x) ∧ (1 < α → D x ≤ Z) := by
      intro x
      let L : Y → ℝ → ℝ := fun y t ↦ (1 - t) * u y + t * (W x y).toReal ^ α
      let f : Y → ℝ → ℝ := fun y t ↦ (L y t) ^ α⁻¹
      have hL_deriv : ∀ y : Y, HasDerivAt (L y) ((W x y).toReal ^ α - u y) 0 := by
        intro y
        have hL_eq : L y = fun t : ℝ ↦ u y + t * ((W x y).toReal ^ α - u y) := by
          ext t; dsimp [L]; ring
        rw [hL_eq]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((W x y).toReal ^ α - u y)).const_add (u y)
      have hf_deriv : ∀ y : Y, HasDerivAt (f y)
          (if 0 < u y then α⁻¹ * u y ^ (α⁻¹ - 1) * ((W x y).toReal ^ α - u y) else 0) 0 := by
        intro y
        split_ifs with hy_pos
        · have hL0 : L y 0 ≠ 0 := by simp [L, hy_pos.ne']
          have h := (Real.hasDerivAt_rpow_const (p := α⁻¹) (Or.inl hL0)).comp 0 (hL_deriv y)
          change HasDerivAt ((fun z : ℝ ↦ z ^ α⁻¹) ∘ L y) _ 0
          convert h using 1
          simp [L]
        · have hy0 : u y = 0 := le_antisymm (not_lt.1 hy_pos) (hu_nn y)
          rcases lt_or_gt_of_ne hα₁ with hlt | hgt
          · have h1le : 1 ≤ α⁻¹ := (one_le_inv₀ hα₀).2 hlt.le
            have h := (Real.hasDerivAt_rpow_const (p := α⁻¹) (Or.inr h1le)).comp 0 (hL_deriv y)
            change HasDerivAt ((fun z : ℝ ↦ z ^ α⁻¹) ∘ L y) 0 0
            convert h using 1
            simp [L, hy0, Real.zero_rpow (sub_ne_zero.2 ((one_lt_inv₀ hα₀).2 hlt).ne')]
          · have hW0 : W x y = 0 := hzero_of_one_lt hgt y hy0 x
            have hf0 : (fun t : ℝ ↦ L y t ^ α⁻¹) = fun _ ↦ 0 := by
              ext t
              simp [L, hy0, hW0, Real.zero_rpow hα₀.ne', Real.zero_rpow (inv_ne_zero hα₀.ne')]
            change HasDerivAt (fun t : ℝ ↦ L y t ^ α⁻¹) 0 0
            rw [hf0]
            exact hasDerivAt_const 0 0
      let F : ℝ → ℝ := fun t ↦ ∑ y : Y, f y t
      have hF_deriv : HasDerivAt F (α⁻¹ * D x - α⁻¹ * Z) 0 := by
        have h := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ hf_deriv y
        convert h using 1
        dsimp only [D]
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hsum_split : ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < u y),
            α⁻¹ * u y ^ (α⁻¹ - 1) * ((W x y).toReal ^ α - u y) =
            (∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < u y),
              α⁻¹ * ((W x y).toReal ^ α * u y ^ (α⁻¹ - 1))) -
            (∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < u y),
              α⁻¹ * (u y * u y ^ (α⁻¹ - 1))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          ring
        rw [hsum_split]
        congr 1
        rw [← Finset.mul_sum, hZ_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun y : Y ↦ 0 < u y)]
        have hrem : ∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ 0 < u y), u y ^ α⁻¹ = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            have hy0 : u y = 0 := le_antisymm (not_lt.1 (Finset.mem_filter.1 hy).2) (hu_nn y)
            simp [hy0, inv_ne_zero hα₀.ne']
        rw [hrem, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy_pos : 0 < u y := (Finset.mem_filter.1 hy).2
        have hne : 1 + (α⁻¹ - 1) ≠ 0 := by
          rw [add_sub_cancel]
          exact inv_ne_zero hα₀.ne'
        rw [← Real.rpow_one_add' hy_pos.le hne, add_sub_cancel]
      have hF_eq_Z : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ pt : PMF X, F t = sibsonPartitionSum α pt W := by
        intro t ⟨ht0, ht1⟩
        let a : ℝ≥0 := ⟨1 - t, sub_nonneg.2 ht1.le⟩
        let b : ℝ≥0 := ⟨t, ht0.le⟩
        have hab : a + b = 1 := NNReal.eq (show (1 - t) + t = 1 by ring)
        refine ⟨p.mix hab (PMF.pure x), ?_⟩
        rw [sibsonPartitionSum_def]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        change (L y t) ^ α⁻¹ = _
        rw [sum_mix_pure_rpow p W α x hab y]
        rfl
      have hF0 : F 0 = Z := by
        simp [F, f, L, hZ_eq]
      have hslope := hF_deriv.tendsto_slope_zero_right
      simp only [zero_add, smul_eq_mul, hF0] at hslope
      refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
      · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ * (F t - Z) := by
          refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
          obtain ⟨pt, hpt⟩ := hF_eq_Z t ht
          exact mul_nonneg (inv_nonneg.2 ht.1.le) (sub_nonneg.2 (hpt ▸ hminZ_of_lt_one hlt pt))
        have hd_nn : 0 ≤ α⁻¹ * D x - α⁻¹ * Z := ge_of_tendsto hslope hev
        have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.1 hd_nn) hα₀.le
        rwa [mul_inv_cancel_left₀ hα₀.ne', mul_inv_cancel_left₀ hα₀.ne'] at hmul
      · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (F t - Z) ≤ 0 := by
          refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
          obtain ⟨pt, hpt⟩ := hF_eq_Z t ht
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le)
            (sub_nonpos.2 (hpt ▸ hmaxZ_of_one_lt hgt pt))
        have hd_np : α⁻¹ * D x - α⁻¹ * Z ≤ 0 := le_of_tendsto hslope hev
        have hmul := mul_le_mul_of_nonneg_left (sub_nonpos.1 hd_np) hα₀.le
        rwa [mul_inv_cancel_left₀ hα₀.ne', mul_inv_cancel_left₀ hα₀.ne'] at hmul
    have hD_supp : ∀ x ∈ p.support, D x = Z := by
      intro x hx
      have hpx_pos : 0 < (p x).toReal :=
        ENNReal.toReal_pos ((p.mem_support_iff x).1 hx) (p.apply_ne_top x)
      rcases lt_or_gt_of_ne hα₁ with hlt | hgt
      · have hsum0 : ∑ x' : X, (p x').toReal * (D x' - Z) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one,
            one_mul, hpD_sum, sub_self]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 ((hD_ineq x').1 hlt))).1
          hsum0 x (Finset.mem_univ x)
        exact sub_eq_zero.1 ((mul_eq_zero.1 hterm0).resolve_left hpx_pos.ne')
      · have hsum0 : ∑ x' : X, (p x').toReal * (Z - D x') = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one,
            one_mul, hpD_sum, sub_self]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 ((hD_ineq x').2 hgt))).1
          hsum0 x (Finset.mem_univ x)
        exact (sub_eq_zero.1 ((mul_eq_zero.1 hterm0).resolve_left hpx_pos.ne')).symm
    have hZ_pow : Z ^ α = Z ^ (α - 1) * Z := by
      rw [← Real.rpow_add_one hZ.ne' (α - 1), sub_add_cancel]
    have hZa_pos : 0 < Z ^ (α - 1) := Real.rpow_pos_of_pos hZ (α - 1)
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rcases lt_or_gt_of_ne hα₁ with hlt | hgt
      · have hhell_ge : ENNReal.ofReal (Z ^ (α - 1) * D x) ≤
            hellingerIntegral α (W x).toMeasure qStar.toMeasure := by
          rw [hellingerIntegral_eq_sum_fintype _ _ hα₀ hα₁,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ 0 < u y)]
          refine le_add_of_le_of_nonneg ?_ zero_le
          dsimp [D]
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun y _ ↦
            mul_nonneg hZa_pos.le (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
              (Real.rpow_nonneg (hu_nn y) _))]
          refine Finset.sum_le_sum fun y hy ↦ le_of_eq ?_
          rw [PMF.toMeasure_apply_singleton (W x) y (measurableSet_singleton y),
            PMF.toMeasure_apply_singleton qStar y (measurableSet_singleton y)]
          exact (kkt_hellinger_term hα₀ W p x y (Finset.mem_filter.1 hy).2).symm
        rw [renyiDiv_ofReal_le_ofReal_iff_of_lt_one _ _ hα₀ hlt hC, hExpC, hZ_pow]
        exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((hD_ineq x).1 hlt)
          hZa_pos.le)).trans hhell_ge
      · rw [renyiDiv_ofReal_le_ofReal_iff_of_one_lt _ _ hgt hC,
          kkt_hellinger_bridge hα₀ hα₁ W p x (fun y hy0 ↦ hzero_of_one_lt hgt y hy0 x),
          hExpC, hZ_pow]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((hD_ineq x).2 hgt) hZa_pos.le)
    · have hzero_x : ∀ y : Y, u y = 0 → W x y = 0 := fun y hy0 ↦ by
        have hpx_pos : 0 < (p x).toReal :=
          ENNReal.toReal_pos ((p.mem_support_iff x).1 hx) (p.apply_ne_top x)
        have hterm_le : (p x).toReal * (W x y).toReal ^ α ≤ u y :=
          Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal ^ α)
            (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (Real.rpow_nonneg ENNReal.toReal_nonneg α)) (Finset.mem_univ x)
        have hW0 : (W x y).toReal ^ α = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right (hterm_le.trans hy0.le) hpx_pos)
            (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        have hWreal0 : (W x y).toReal = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)) α).ne'
            hW0
        exact (ENNReal.toReal_eq_zero_iff (W x y)).1 hWreal0 |>.resolve_right
          ((W x).apply_ne_top y)
      rw [renyiDiv_ofReal_eq_ofReal_iff_of_ne_one _ _ hα₀ hα₁ hC,
        kkt_hellinger_bridge hα₀ hα₁ W p x hzero_x, hExpC, hZ_pow]
      exact congrArg ENNReal.ofReal (congrArg (Z ^ (α - 1) * ·) (hD_supp x hx))
  · rintro ⟨hkkt_le, hkkt_eq⟩
    have hExpC : hellingerIntegral α (channelJointPMF p W).toMeasure
        (p.toMeasure.prod qStar.toMeasure) = ENNReal.ofReal (Real.exp ((α - 1) * C)) := by
      rw [hellingerIntegral_channelJointPMF_prod_eq hα₀.le hα₁ p W qStar]
      have hterm : ∀ x : X, p x * hellingerIntegral α (W x).toMeasure qStar.toMeasure =
          p x * ENNReal.ofReal (Real.exp ((α - 1) * C)) := fun x ↦ by
        by_cases hx : x ∈ p.support
        · rw [(renyiDiv_ofReal_eq_ofReal_iff_of_ne_one _ _ hα₀ hα₁ hC).1 (hkkt_eq x hx)]
        · simp [(p.apply_eq_zero_iff x).2 hx]
      simp_rw [hterm, ← Finset.sum_mul]
      have hsum1 : ∑ x : X, p x = 1 :=
        (tsum_fintype (fun x : X ↦ p x)).symm.trans p.tsum_coe
      rw [hsum1, one_mul]
    have hdiv_p : renyiDiv (ENNReal.ofReal α) (channelJointPMF p W).toMeasure
        (p.toMeasure.prod qStar.toMeasure) = ENNReal.ofReal C :=
      (renyiDiv_ofReal_eq_ofReal_iff_of_ne_one _ _ hα₀ hα₁ hC).2 hExpC
    have hIp_eq_C : channelSibsonMutualInfo (ENNReal.ofReal α) p W = C := by
      have h1 := renyiDiv_compProd_prod_eq_add_sibson_pmf hα₀ hα₁ p W qStar
      rw [hdiv_p, renyiDiv_self (ENNReal.ofReal α) (sibsonTiltedPMF α p W).toMeasure,
        zero_add] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff
        (channelSibsonMutualInfo_nonneg (ENNReal.ofReal α) p W) hC).1 h1.symm
    intro p' _
    change channelSibsonMutualInfo (ENNReal.ofReal α) p' W ≤
      channelSibsonMutualInfo (ENNReal.ofReal α) p W
    rw [hIp_eq_C]
    exact channelSibsonMutualInfo_le_renyiCapacity (ENNReal.ofReal α) p' W

/-- **Uniqueness of the capacity-achieving output distribution**: for
$\alpha \in (0, 1) \cup (1, \infty)$, any two capacity-achieving input distributions $p_1, p_2$
induce the same Sibson tilted output distribution $q_{\alpha, p_1}^* = q_{\alpha, p_2}^*$. -/
theorem sibsonTiltedPMF_eq_of_isMaxOn {X Y : Type*} [Fintype X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (W : DiscreteChannel X Y) {p₁ p₂ : PMF X}
    (hp₁ : IsMaxOn (fun p : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) p W) Set.univ p₁)
    (hp₂ : IsMaxOn (fun p : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) p W) Set.univ p₂) :
    sibsonTiltedPMF α p₁ W = sibsonTiltedPMF α p₂ W := by
  let _ : Nonempty X := p₁.support_nonempty.nonempty
  let mX : MeasurableSpace X := ⊤
  let mY : MeasurableSpace Y := ⊤
  have _ : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  have _ : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  set C : ℝ := renyiCapacity (ENNReal.ofReal α) W
  have hC : 0 ≤ C := renyiCapacity_nonneg _ W
  set q₂ : PMF Y := sibsonTiltedPMF α p₂ W
  have hkkt₂ := (isMaxOn_channelSibsonMutualInfo_iff_kkt hα₀ hα₁ W p₂).1 hp₂
  have hIp₁_eq : channelSibsonMutualInfo (ENNReal.ofReal α) p₁ W = C := by
    obtain ⟨p₀, _, hp₀_eq⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hα₀ hα₁ W
    exact le_antisymm (channelSibsonMutualInfo_le_renyiCapacity _ p₁ W)
      (calc C = channelSibsonMutualInfo (ENNReal.ofReal α) p₀ W := hp₀_eq.symm
        _ ≤ channelSibsonMutualInfo (ENNReal.ofReal α) p₁ W := hp₁ (mem_univ p₀))
  have hdiv_le : renyiDiv (ENNReal.ofReal α) (channelJointPMF p₁ W).toMeasure
      (p₁.toMeasure.prod q₂.toMeasure) ≤ ENNReal.ofReal C := by
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · rw [renyiDiv_ofReal_le_ofReal_iff_of_lt_one _ _ hα₀ hlt hC,
        hellingerIntegral_channelJointPMF_prod_eq hα₀.le hα₁ p₁ W q₂]
      have hterm : ∀ x : X, p₁ x * ENNReal.ofReal (Real.exp ((α - 1) * C)) ≤
          p₁ x * hellingerIntegral α (W x).toMeasure q₂.toMeasure := fun x ↦
        mul_le_mul_of_nonneg_left
          ((renyiDiv_ofReal_le_ofReal_iff_of_lt_one _ _ hα₀ hlt hC).1 (hkkt₂.1 x)) zero_le
      calc ENNReal.ofReal (Real.exp ((α - 1) * C))
          = (∑ x : X, p₁ x) * ENNReal.ofReal (Real.exp ((α - 1) * C)) := by
              rw [(tsum_fintype (fun x : X ↦ p₁ x)).symm.trans p₁.tsum_coe, one_mul]
        _ = ∑ x : X, p₁ x * ENNReal.ofReal (Real.exp ((α - 1) * C)) := Finset.sum_mul _ _ _
        _ ≤ ∑ x : X, p₁ x * hellingerIntegral α (W x).toMeasure q₂.toMeasure :=
            Finset.sum_le_sum fun x _ ↦ hterm x
    · rw [renyiDiv_ofReal_le_ofReal_iff_of_one_lt _ _ hgt hC,
        hellingerIntegral_channelJointPMF_prod_eq hα₀.le hα₁ p₁ W q₂]
      have hterm : ∀ x : X, p₁ x * hellingerIntegral α (W x).toMeasure q₂.toMeasure ≤
          p₁ x * ENNReal.ofReal (Real.exp ((α - 1) * C)) := fun x ↦
        mul_le_mul_of_nonneg_left
          ((renyiDiv_ofReal_le_ofReal_iff_of_one_lt _ _ hgt hC).1 (hkkt₂.1 x)) zero_le
      calc ∑ x : X, p₁ x * hellingerIntegral α (W x).toMeasure q₂.toMeasure
          ≤ ∑ x : X, p₁ x * ENNReal.ofReal (Real.exp ((α - 1) * C)) :=
            Finset.sum_le_sum fun x _ ↦ hterm x
        _ = (∑ x : X, p₁ x) * ENNReal.ofReal (Real.exp ((α - 1) * C)) :=
            (Finset.sum_mul _ _ _).symm
        _ = ENNReal.ofReal (Real.exp ((α - 1) * C)) := by
            rw [(tsum_fintype (fun x : X ↦ p₁ x)).symm.trans p₁.tsum_coe, one_mul]
  have hdiv_ge : ENNReal.ofReal C ≤ renyiDiv (ENNReal.ofReal α) (channelJointPMF p₁ W).toMeasure
      (p₁.toMeasure.prod q₂.toMeasure) := by
    rw [← hIp₁_eq, ofReal_channelSibsonMutualInfo, ← compProd_discreteChannelToKernel p₁ W]
    exact sibsonMutualInfo_le_of_isProbabilityMeasure (ENNReal.ofReal α)
      p₁.toMeasure (discreteChannelToKernel W) q₂.toMeasure
  have hdiv_eq : renyiDiv (ENNReal.ofReal α) (channelJointPMF p₁ W).toMeasure
      (p₁.toMeasure.prod q₂.toMeasure) =
      ENNReal.ofReal (channelSibsonMutualInfo (ENNReal.ofReal α) p₁ W) :=
    hIp₁_eq ▸ le_antisymm hdiv_le hdiv_ge
  exact ((renyiDiv_compProd_prod_eq_channelSibsonMutualInfo_iff hα₀ hα₁ p₁ W q₂).1 hdiv_eq).symm

end TiltedAndKKT

/-! ### Csiszár minimax duality and exponential Rényi-center representations -/

section MinimaxAndCenters

/-- **Input-supremum reduction of joint Rényi divergence**: for every extended order
$\alpha \in [0, \infty]$ and output distribution $q \in \mathrm{PMF}(Y)$,
$\sup_{p \in \mathrm{PMF}(X)} D_\alpha(p \ltimes W \Vert p \times q) =
  \sup_{x \in X} D_\alpha(W(\cdot \mid x) \Vert q)$. -/
theorem iSup_pmf_renyiDiv_eq_iSup_input {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ≥0∞) (W : DiscreteChannel X Y) (q : PMF Y) :
    (⨆ p : PMF X, renyiDiv α (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure)) =
      ⨆ x : X, renyiDiv α (W x).toMeasure q.toMeasure := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rcases isEmpty_or_nonempty X with hX_empty | hX_ne
  · have hPMF_empty : IsEmpty (PMF X) := ⟨fun p ↦ hX_empty.false p.support_nonempty.some⟩
    simp
  have hpure_eq : ∀ x : X,
      renyiDiv α (channelJointPMF (PMF.pure x) W).toMeasure
        ((PMF.pure x).toMeasure.prod q.toMeasure) =
      renyiDiv α (W x).toMeasure q.toMeasure := by
    intro x
    by_cases h0 : α = 0
    · subst h0
      rw [renyiDiv_zero, renyiDiv_zero,
        hellingerIntegral_channelJointPMF_prod_eq le_rfl zero_ne_one (PMF.pure x) W q,
        Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [PMF.pure_apply, hx'])
          (fun hx' ↦ False.elim (hx' (Finset.mem_univ x)))]
      simp
    by_cases h1 : α = 1
    · subst h1
      rw [renyiDiv_one, renyiDiv_one, ← compProd_discreteChannelToKernel (PMF.pure x) W,
        ← Measure.compProd_const, TauCeti.klDiv_compProd_right, lintegral_fintype,
        Finset.sum_eq_single x
          (fun x' _ hx' ↦ by
            simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
              PMF.pure_apply, hx'])
          (fun hx' ↦ False.elim (hx' (Finset.mem_univ x)))]
      simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    by_cases htop : α = ⊤
    · subst htop
      rw [renyiDiv_top, renyiDiv_top]
      refine le_antisymm ?_ ?_
      · by_contra! hlt
        obtain ⟨c, hc1, hc2⟩ := exists_between hlt
        have hdom := (maxDiv_le_iff hc2.ne_top).1 hc1.le
        have hle : maxDiv (channelJointPMF (PMF.pure x) W).toMeasure
            ((PMF.pure x).toMeasure.prod q.toMeasure) ≤ c := by
          rw [maxDiv_le_iff hc2.ne_top, Measure.le_iff]
          intro s _
          rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
          refine Finset.sum_le_sum fun ⟨x', y⟩ _ ↦ ?_
          rw [channelJointPMF_toMeasure_singleton, _root_.smul_apply, smul_eq_mul,
            prod_toMeasure_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
          by_cases hx' : x' = x
          · subst hx'
            simp only [PMF.pure_apply, ↓reduceIte, one_mul]
            have hdomy := hdom {y}
            rwa [_root_.smul_apply, smul_eq_mul,
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at hdomy
          · simp [PMF.pure_apply, hx']
        exact (not_le.2 hc2) hle
      · by_contra! hlt
        obtain ⟨c, hc1, hc2⟩ := exists_between hlt
        have hdom := (maxDiv_le_iff hc2.ne_top).1 hc1.le
        have hle : maxDiv (W x).toMeasure q.toMeasure ≤ c := by
          rw [maxDiv_le_iff hc2.ne_top, Measure.le_iff]
          intro s _
          rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hdomy := hdom {(x, y)}
          rw [channelJointPMF_toMeasure_singleton, _root_.smul_apply, smul_eq_mul,
            prod_toMeasure_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
            PMF.pure_apply, ite_eq_left rfl, one_mul, one_mul] at hdomy
          simp only [_root_.smul_apply, smul_eq_mul,
            PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
          exact hdomy
        exact (not_le.2 hc2) hle
    have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 htop
    have hr₁ : α.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
    rw [renyiDiv_of_ne h0 h1 htop, renyiDiv_of_ne h0 h1 htop,
      hellingerIntegral_channelJointPMF_prod_eq hr₀.le hr₁ (PMF.pure x) W q,
      Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [PMF.pure_apply, hx'])
        (fun hx' ↦ False.elim (hx' (Finset.mem_univ x)))]
    simp
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun x ↦ (hpure_eq x) ▸ le_iSup
    (fun p : PMF X ↦ renyiDiv α (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure))
    (PMF.pure x))
  set M : ℝ≥0∞ := ⨆ x : X, renyiDiv α (W x).toMeasure q.toMeasure
  rcases eq_or_ne M ⊤ with hM_top | hM_fin
  · rw [hM_top]
    exact le_top
  have hM_nn : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hM_eq : M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM_fin).symm
  rw [hM_eq]
  have hx_le : ∀ x : X, renyiDiv α (W x).toMeasure q.toMeasure ≤ ENNReal.ofReal M.toReal :=
    fun x ↦ (le_iSup (fun x' : X ↦ renyiDiv α (W x').toMeasure q.toMeasure) x).trans_eq hM_eq
  by_cases h0 : α = 0
  · subst h0
    have hhell_x : ∀ x : X, ENNReal.ofReal (Real.exp (-M.toReal)) ≤
        hellingerIntegral 0 (W x).toMeasure q.toMeasure := by
      intro x
      have hx := hx_le x
      rw [renyiDiv_zero] at hx
      by_cases hhell0 : hellingerIntegral 0 (W x).toMeasure q.toMeasure = 0
      · simp [hhell0] at hx
      · have hhell_top : hellingerIntegral 0 (W x).toMeasure q.toMeasure ≠ ⊤ :=
          ((hellingerIntegral_le_one zero_le_one).trans_lt ENNReal.one_lt_top).ne
        have hpos : 0 < (hellingerIntegral 0 (W x).toMeasure q.toMeasure).toReal :=
          ENNReal.toReal_pos hhell0 hhell_top
        rw [← ENNReal.ofReal_toReal hhell_top, ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_neg,
          EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hM_nn] at hx
        rw [← ENNReal.ofReal_toReal hhell_top, ENNReal.ofReal_le_ofReal_iff hpos.le,
          ← Real.exp_log hpos, Real.exp_le_exp]
        linarith
    have hhell_p : ENNReal.ofReal (Real.exp (-M.toReal)) ≤
        hellingerIntegral 0 (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure) := by
      rw [hellingerIntegral_channelJointPMF_prod_eq le_rfl zero_ne_one p W q]
      calc ENNReal.ofReal (Real.exp (-M.toReal))
          = (∑ x : X, p x) * ENNReal.ofReal (Real.exp (-M.toReal)) := by
              rw [(tsum_fintype (fun x : X ↦ p x)).symm.trans p.tsum_coe, one_mul]
        _ = ∑ x : X, p x * ENNReal.ofReal (Real.exp (-M.toReal)) := Finset.sum_mul _ _ _
        _ ≤ ∑ x : X, p x * hellingerIntegral 0 (W x).toMeasure q.toMeasure :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hhell_x x) zero_le
    rw [renyiDiv_zero]
    have hhell_top :
        hellingerIntegral 0 (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure) ≠ ⊤ :=
      ((hellingerIntegral_le_one zero_le_one).trans_lt ENNReal.one_lt_top).ne
    have hpos : 0 < (hellingerIntegral 0
        (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure)).toReal :=
      ENNReal.toReal_pos
        (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) hhell_p).ne' hhell_top
    rw [← ENNReal.ofReal_toReal hhell_top, ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_neg,
      EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hM_nn]
    rw [← ENNReal.ofReal_toReal hhell_top, ENNReal.ofReal_le_ofReal_iff hpos.le,
      ← Real.exp_log hpos, Real.exp_le_exp] at hhell_p
    linarith
  by_cases h1 : α = 1
  · subst h1
    rw [renyiDiv_one, ← compProd_discreteChannelToKernel p W, ← Measure.compProd_const,
      TauCeti.klDiv_compProd_right, lintegral_fintype]
    calc ∑ x : X, klDiv (discreteChannelToKernel W x) (Kernel.const X q.toMeasure x) *
            (p.toMeasure {x})
        = ∑ x : X, p x * renyiDiv 1 (W x).toMeasure q.toMeasure := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [PMF.toMeasure_apply_singleton p x (measurableSet_singleton x),
              discreteChannelToKernel_apply, Kernel.const_apply, renyiDiv_one, mul_comm]
      _ ≤ ∑ x : X, p x * ENNReal.ofReal M.toReal :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hx_le x) zero_le
      _ = (∑ x : X, p x) * ENNReal.ofReal M.toReal := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal M.toReal := by
            rw [(tsum_fintype (fun x : X ↦ p x)).symm.trans p.tsum_coe, one_mul]
  by_cases htop : α = ⊤
  · subst htop
    rw [renyiDiv_top, maxDiv_le_ofReal_iff hM_nn, Measure.le_iff]
    intro s _
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
    rw [channelJointPMF_toMeasure_singleton, _root_.smul_apply, smul_eq_mul,
      prod_toMeasure_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    have hdom := (maxDiv_le_ofReal_iff hM_nn).1 (by simpa [renyiDiv_top] using hx_le x) {y}
    rw [_root_.smul_apply, smul_eq_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at hdom
    calc p x * W x y ≤ p x * (ENNReal.ofReal (Real.exp M.toReal) * q y) :=
          mul_le_mul_of_nonneg_left hdom zero_le
      _ = ENNReal.ofReal (Real.exp M.toReal) * (p x * q y) := by ring
  have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have hr₁ : α.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
  have hA_eq : α = ENNReal.ofReal α.toReal := (ENNReal.ofReal_toReal htop).symm
  rw [hA_eq]
  rcases lt_or_gt_of_ne hr₁ with hlt | hgt
  · rw [renyiDiv_ofReal_le_ofReal_iff_of_lt_one _ _ hr₀ hlt hM_nn,
      hellingerIntegral_channelJointPMF_prod_eq hr₀.le hr₁ p W q]
    calc ENNReal.ofReal (Real.exp ((α.toReal - 1) * M.toReal))
        = (∑ x : X, p x) * ENNReal.ofReal (Real.exp ((α.toReal - 1) * M.toReal)) := by
            rw [(tsum_fintype (fun x : X ↦ p x)).symm.trans p.tsum_coe, one_mul]
      _ = ∑ x : X, p x * ENNReal.ofReal (Real.exp ((α.toReal - 1) * M.toReal)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ x : X, p x * hellingerIntegral α.toReal (W x).toMeasure q.toMeasure :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            ((renyiDiv_ofReal_le_ofReal_iff_of_lt_one _ _ hr₀ hlt hM_nn).1
              (hA_eq ▸ hx_le x)) zero_le
  · rw [renyiDiv_ofReal_le_ofReal_iff_of_one_lt _ _ hgt hM_nn,
      hellingerIntegral_channelJointPMF_prod_eq hr₀.le hr₁ p W q]
    calc ∑ x : X, p x * hellingerIntegral α.toReal (W x).toMeasure q.toMeasure
        ≤ ∑ x : X, p x * ENNReal.ofReal (Real.exp ((α.toReal - 1) * M.toReal)) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            ((renyiDiv_ofReal_le_ofReal_iff_of_one_lt _ _ hgt hM_nn).1
              (hA_eq ▸ hx_le x)) zero_le
      _ = (∑ x : X, p x) * ENNReal.ofReal (Real.exp ((α.toReal - 1) * M.toReal)) :=
          (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (Real.exp ((α.toReal - 1) * M.toReal)) := by
          rw [(tsum_fintype (fun x : X ↦ p x)).symm.trans p.tsum_coe, one_mul]

/-- **Csiszár's minimax identity for finite non-unit orders**: for
$\alpha \in (0, 1) \cup (1, \infty)$ and `Nonempty X`,
$R_\alpha(W) = \inf_{q \in \mathrm{PMF}(Y)} \sup_{x \in X} D_\alpha(W(\cdot \mid x) \Vert q)$. -/
theorem renyiCapacity_eq_iInf_iSup_renyiDiv_of_pos {X Y : Type*}
    [Finite X] [Nonempty X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (renyiCapacity (ENNReal.ofReal α) W) =
      ⨅ q : PMF Y, ⨆ x : X, renyiDiv (ENNReal.ofReal α) (W x).toMeasure q.toMeasure := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let mX : MeasurableSpace X := ⊤
  have _ : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  obtain ⟨pStar, hpStar, hcap⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hα₀ hα₁ W
  refine le_antisymm (le_iInf fun q ↦ ?_) ?_
  · rw [← iSup_pmf_renyiDiv_eq_iSup_input (ENNReal.ofReal α) W q, ← hcap,
      ofReal_channelSibsonMutualInfo]
    have hle := sibsonMutualInfo_le_of_isProbabilityMeasure (ENNReal.ofReal α)
      pStar.toMeasure (discreteChannelToKernel W) q.toMeasure
    rw [compProd_discreteChannelToKernel pStar W] at hle
    exact hle.trans (le_iSup
      (fun p : PMF X ↦ renyiDiv (ENNReal.ofReal α) (channelJointPMF p W).toMeasure
        (p.toMeasure.prod q.toMeasure)) pStar)
  · have hkkt := (isMaxOn_channelSibsonMutualInfo_iff_kkt hα₀ hα₁ W pStar).1 hpStar
    exact (iInf_le _ (sibsonTiltedPMF α pStar W)).trans (iSup_le hkkt.1)

/-- **Unique minimax output minimizer characterization**: for $\alpha \in (0, 1) \cup (1, \infty)$,
if $p^*$ achieves $R_\alpha(W)$, then $q \in \mathrm{PMF}(Y)$ minimizes
$q' \mapsto \sup_{x \in X} D_\alpha(W(\cdot \mid x) \Vert q')$ if and only if
$q = q_{\alpha, p^*}^*$. -/
theorem isMinOn_iSup_renyiDiv_iff_eq_sibsonTiltedPMF {X Y : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (W : DiscreteChannel X Y) {pStar : PMF X}
    (hpStar : IsMaxOn (fun p : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) p W)
      Set.univ pStar)
    (q : PMF Y) :
    IsMinOn (fun q' : PMF Y ↦ ⨆ x : X, renyiDiv (ENNReal.ofReal α) (W x).toMeasure q'.toMeasure)
      Set.univ q ↔ q = sibsonTiltedPMF α pStar W := by
  let _ : Nonempty X := pStar.support_nonempty.nonempty
  let mX : MeasurableSpace X := ⊤
  have _ : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  have hmin_eq : (⨅ q' : PMF Y, ⨆ x : X,
      renyiDiv (ENNReal.ofReal α) (W x).toMeasure q'.toMeasure) =
      ENNReal.ofReal (renyiCapacity (ENNReal.ofReal α) W) :=
    (renyiCapacity_eq_iInf_iSup_renyiDiv_of_pos hα₀ hα₁ W).symm
  have hIpStar : channelSibsonMutualInfo (ENNReal.ofReal α) pStar W =
      renyiCapacity (ENNReal.ofReal α) W := by
    obtain ⟨p₀, _, hp₀_eq⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hα₀ hα₁ W
    exact le_antisymm (channelSibsonMutualInfo_le_renyiCapacity _ pStar W)
      (hp₀_eq ▸ hpStar (mem_univ p₀))
  constructor
  · intro hmin
    have hq_le : (⨆ x : X, renyiDiv (ENNReal.ofReal α) (W x).toMeasure q.toMeasure) ≤
        ENNReal.ofReal (renyiCapacity (ENNReal.ofReal α) W) := by
      have h1 : (⨆ x : X, renyiDiv (ENNReal.ofReal α) (W x).toMeasure q.toMeasure) ≤
          ⨅ q' : PMF Y, ⨆ x : X, renyiDiv (ENNReal.ofReal α) (W x).toMeasure q'.toMeasure :=
        le_iInf fun q' ↦ hmin (mem_univ q')
      exact h1.trans_eq hmin_eq
    have hdiv_le : renyiDiv (ENNReal.ofReal α) (channelJointPMF pStar W).toMeasure
        (pStar.toMeasure.prod q.toMeasure) ≤
        ENNReal.ofReal (renyiCapacity (ENNReal.ofReal α) W) := by
      rw [← iSup_pmf_renyiDiv_eq_iSup_input (ENNReal.ofReal α) W q] at hq_le
      exact (le_iSup _ pStar).trans hq_le
    have hdiv_ge : ENNReal.ofReal (renyiCapacity (ENNReal.ofReal α) W) ≤
        renyiDiv (ENNReal.ofReal α) (channelJointPMF pStar W).toMeasure
          (pStar.toMeasure.prod q.toMeasure) := by
      rw [← hIpStar, ofReal_channelSibsonMutualInfo, ← compProd_discreteChannelToKernel pStar W]
      exact sibsonMutualInfo_le_of_isProbabilityMeasure (ENNReal.ofReal α)
        pStar.toMeasure (discreteChannelToKernel W) q.toMeasure
    have hdiv_eq : renyiDiv (ENNReal.ofReal α) (channelJointPMF pStar W).toMeasure
        (pStar.toMeasure.prod q.toMeasure) =
        ENNReal.ofReal (channelSibsonMutualInfo (ENNReal.ofReal α) pStar W) :=
      hIpStar ▸ le_antisymm hdiv_le hdiv_ge
    exact (renyiDiv_compProd_prod_eq_channelSibsonMutualInfo_iff hα₀ hα₁ pStar W q).1 hdiv_eq
  · rintro rfl q' _
    have hkkt := (isMaxOn_channelSibsonMutualInfo_iff_kkt hα₀ hα₁ W pStar).1 hpStar
    exact (iSup_le hkkt.1).trans
      ((renyiCapacity_eq_iInf_iSup_renyiDiv_of_pos hα₀ hα₁ W).trans_le (iInf_le _ q'))

private lemma hellingerIntegral_eq_ofReal_sum_of_lt_one {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (p q : PMF Y) :
    hellingerIntegral α p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ y : Y, (p y).toReal ^ α * (q y).toReal ^ (1 - α)) := by
  rw [hellingerIntegral_eq_sum_fintype _ _ hα₀ hα₁.ne,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
      (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg α),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le,
    ENNReal.ofReal_toReal (p.apply_ne_top y),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_pos.2 hα₁).le,
    ENNReal.ofReal_toReal (q.apply_ne_top y)]

/-- **Existence of a subcritical Rényi center ($0 < \alpha < 1$)**: there exists
$\tilde{q} \in \mathrm{PMF}(Y)$ achieving
$\inf_{x \in X} \sum_{y \in Y} W(y \mid x)^\alpha \tilde{q}(y)^{1 - \alpha} =
  \exp((\alpha - 1) R_\alpha(W))$. -/
theorem exists_renyiCenter_of_lt_one {X Y : Type*}
    [Finite X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (W : DiscreteChannel X Y) :
    ∃ qtilde : PMF Y,
      (∀ x : X, Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) ≤
        ∑ y : Y, (W x y).toReal ^ α * (qtilde y).toReal ^ (1 - α)) ∧
      (⨅ x : X, ∑ y : Y, (W x y).toReal ^ α * (qtilde y).toReal ^ (1 - α)) =
        Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) := by
  let _ := Fintype.ofFinite X
  let mY : MeasurableSpace Y := ⊤
  have _ : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  obtain ⟨pStar, hpStar, _⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hα₀ hα₁.ne W
  obtain ⟨hkkt_le, hkkt_eq⟩ := (isMaxOn_channelSibsonMutualInfo_iff_kkt hα₀ hα₁.ne W pStar).1 hpStar
  have hC : 0 ≤ renyiCapacity (ENNReal.ofReal α) W := renyiCapacity_nonneg _ W
  let qtilde : PMF Y := sibsonTiltedPMF α pStar W
  have hge : ∀ x : X, Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) ≤
      ∑ y : Y, (W x y).toReal ^ α * (qtilde y).toReal ^ (1 - α) := by
    intro x
    have h1 := (renyiDiv_ofReal_le_ofReal_iff_of_lt_one _ _ hα₀ hα₁ hC).1 (hkkt_le x)
    rw [hellingerIntegral_eq_ofReal_sum_of_lt_one hα₀ hα₁ (W x) qtilde] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α)))).1 h1
  obtain ⟨x₀, hx₀⟩ := pStar.support_nonempty
  have heq_x₀ : ∑ y : Y, (W x₀ y).toReal ^ α * (qtilde y).toReal ^ (1 - α) =
      Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) := by
    have h1 := (renyiDiv_ofReal_eq_ofReal_iff_of_ne_one _ _ hα₀ hα₁.ne hC).1 (hkkt_eq x₀ hx₀)
    rw [hellingerIntegral_eq_ofReal_sum_of_lt_one hα₀ hα₁ (W x₀) qtilde] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))) (Real.exp_pos _).le).1 h1
  have hbdd : BddBelow (Set.range fun x : X ↦
      ∑ y : Y, (W x y).toReal ^ α * (qtilde y).toReal ^ (1 - α)) :=
    Set.Finite.bddBelow (Set.finite_range _)
  exact ⟨qtilde, hge, le_antisymm ((ciInf_le hbdd x₀).trans_eq heq_x₀) (le_ciInf hge)⟩

/-- **Subcritical exponential minimax representation ($0 < \alpha < 1$)**:
$\exp((\alpha - 1) R_\alpha(W))$ equals
$\sup_{q \in \mathrm{PMF}(Y)} \inf_{x \in X} \sum_{y \in Y} W(y \mid x)^\alpha q(y)^{1 - \alpha}$.
-/
theorem exp_sub_one_mul_renyiCapacity_eq_iSup_iInf {X Y : Type*}
    [Finite X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (W : DiscreteChannel X Y) :
    Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) =
      ⨆ q : PMF Y, ⨅ x : X, ∑ y : Y, (W x y).toReal ^ α * (q y).toReal ^ (1 - α) := by
  let mY : MeasurableSpace Y := ⊤
  have _ : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  let _ : Nonempty (PMF Y) := ⟨PMF.uniformFintype Y⟩
  have hle : ∀ q : PMF Y, (⨅ x : X, ∑ y : Y, (W x y).toReal ^ α * (q y).toReal ^ (1 - α)) ≤
      Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) := by
    intro q
    have hmin : ENNReal.ofReal (renyiCapacity (ENNReal.ofReal α) W) ≤
        ⨆ x : X, renyiDiv (ENNReal.ofReal α) (W x).toMeasure q.toMeasure :=
      (renyiCapacity_eq_iInf_iSup_renyiDiv_of_pos hα₀ hα₁.ne W).trans_le (iInf_le _ q)
    obtain ⟨x₀, hx₀⟩ := exists_eq_ciSup_of_finite
      (f := fun x : X ↦ renyiDiv (ENNReal.ofReal α) (W x).toMeasure q.toMeasure)
    rw [← hx₀, ofReal_le_renyiDiv_ofReal_iff_of_lt_one _ _ hα₀ hα₁,
      hellingerIntegral_eq_ofReal_sum_of_lt_one hα₀ hα₁ (W x₀) q] at hmin
    have hreal : (∑ y : Y, (W x₀ y).toReal ^ α * (q y).toReal ^ (1 - α)) ≤
        Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) :=
      (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hmin
    have hbdd_x : BddBelow (Set.range fun x : X ↦
        ∑ y : Y, (W x y).toReal ^ α * (q y).toReal ^ (1 - α)) :=
      Set.Finite.bddBelow (Set.finite_range _)
    exact (ciInf_le hbdd_x x₀).trans hreal
  obtain ⟨qtilde, _, hqtilde⟩ := exists_renyiCenter_of_lt_one hα₀ hα₁ W
  have hbdd_q : BddAbove (Set.range fun q : PMF Y ↦
      ⨅ x : X, ∑ y : Y, (W x y).toReal ^ α * (q y).toReal ^ (1 - α)) :=
    ⟨Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W), Set.forall_mem_range.2 hle⟩
  exact le_antisymm (hqtilde ▸ le_ciSup hbdd_q qtilde) (ciSup_le hle)

private lemma hellingerIntegral_eq_sum_ennreal_of_one_lt {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα : 1 < α) (p q : PMF Y) :
    hellingerIntegral α p.toMeasure q.toMeasure = ∑ y : Y, p y ^ α * q y ^ (1 - α) := by
  rw [hellingerIntegral_eq_sum_fintype _ _ (zero_lt_one.trans hα) hα.ne']
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]

private lemma hellingerIntegral_eq_ofReal_sum_of_covering {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα : 1 < α) (p q : PMF Y) (hq : ∀ y, 0 < p y → 0 < q y) :
    hellingerIntegral α p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ y : Y, (p y).toReal ^ α * (q y).toReal ^ (1 - α)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  rw [hellingerIntegral_eq_sum_ennreal_of_one_lt hα p q,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
      (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases eq_or_ne (p y) 0 with hp0 | hpne
  · simp [hp0, ENNReal.zero_rpow_of_pos hα₀, Real.zero_rpow hα₀.ne']
  · have hqpos : 0 < (q y).toReal :=
      ENNReal.toReal_pos (hq y (pos_iff_ne_zero.2 hpne)).ne' (q.apply_ne_top y)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg α),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le,
      ENNReal.ofReal_toReal (p.apply_ne_top y), ← ENNReal.ofReal_rpow_of_pos hqpos,
      ENNReal.ofReal_toReal (q.apply_ne_top y)]

/-- **Existence of a supercritical Rényi center ($\alpha > 1$)**: there exists
$\tilde{q} \in \mathrm{PMF}(Y)$ dominating every $W(\cdot \mid x)$
($W(y \mid x) > 0 \implies \tilde{q}(y) > 0$) and achieving
$\sup_{x \in X} \sum_{y \in Y} W(y \mid x)^\alpha \tilde{q}(y)^{1 - \alpha} =
  \exp((\alpha - 1) R_\alpha(W))$. -/
theorem exists_renyiCenter_of_one_lt {X Y : Type*}
    [Finite X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα : 1 < α) (W : DiscreteChannel X Y) :
    ∃ qtilde : PMF Y,
      (∀ x y, 0 < W x y → 0 < qtilde y) ∧
      (∀ x : X, ∑ y : Y, (W x y).toReal ^ α * (qtilde y).toReal ^ (1 - α) ≤
        Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W)) ∧
      (⨆ x : X, ∑ y : Y, (W x y).toReal ^ α * (qtilde y).toReal ^ (1 - α)) =
        Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  let _ := Fintype.ofFinite X
  let mY : MeasurableSpace Y := ⊤
  have _ : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  obtain ⟨pStar, hpStar, _⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hα₀ hα.ne' W
  obtain ⟨hkkt_le, hkkt_eq⟩ := (isMaxOn_channelSibsonMutualInfo_iff_kkt hα₀ hα.ne' W pStar).1 hpStar
  have hC : 0 ≤ renyiCapacity (ENNReal.ofReal α) W := renyiCapacity_nonneg _ W
  let qtilde : PMF Y := sibsonTiltedPMF α pStar W
  have hcov : ∀ x y, 0 < W x y → 0 < qtilde y := by
    intro x y hW
    have hlt_top : hellingerIntegral α (W x).toMeasure qtilde.toMeasure < ⊤ :=
      lt_of_le_of_lt ((renyiDiv_ofReal_le_ofReal_iff_of_one_lt _ _ hα hC).1 (hkkt_le x))
        ENNReal.ofReal_lt_top
    by_contra hq0
    have hq_zero : qtilde y = 0 := by simpa using hq0
    have htop : (W x y) ^ α * qtilde y ^ (1 - α) = ⊤ := by
      rw [hq_zero, ENNReal.zero_rpow_of_neg (sub_neg.2 hα),
        ENNReal.mul_top (ENNReal.rpow_pos hW ((W x).apply_ne_top y)).ne']
    have hsum_top : hellingerIntegral α (W x).toMeasure qtilde.toMeasure = ⊤ := by
      rw [hellingerIntegral_eq_sum_ennreal_of_one_lt hα]
      exact top_unique (htop ▸ Finset.single_le_sum
        (f := fun y' : Y ↦ W x y' ^ α * qtilde y' ^ (1 - α)) (fun _ _ ↦ zero_le)
        (Finset.mem_univ y))
    exact hlt_top.ne hsum_top
  have hle : ∀ x : X, ∑ y : Y, (W x y).toReal ^ α * (qtilde y).toReal ^ (1 - α) ≤
      Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) := by
    intro x
    have h1 := (renyiDiv_ofReal_le_ofReal_iff_of_one_lt _ _ hα hC).1 (hkkt_le x)
    rw [hellingerIntegral_eq_ofReal_sum_of_covering hα (W x) qtilde (hcov x)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h1
  obtain ⟨x₀, hx₀⟩ := pStar.support_nonempty
  have heq_x₀ : ∑ y : Y, (W x₀ y).toReal ^ α * (qtilde y).toReal ^ (1 - α) =
      Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) := by
    have h1 := (renyiDiv_ofReal_eq_ofReal_iff_of_ne_one _ _ hα₀ hα.ne' hC).1 (hkkt_eq x₀ hx₀)
    rw [hellingerIntegral_eq_ofReal_sum_of_covering hα (W x₀) qtilde (hcov x₀)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))) (Real.exp_pos _).le).1 h1
  have hbdd : BddAbove (Set.range fun x : X ↦
      ∑ y : Y, (W x y).toReal ^ α * (qtilde y).toReal ^ (1 - α)) :=
    Set.Finite.bddAbove (Set.finite_range _)
  exact ⟨qtilde, hcov, hle, le_antisymm (ciSup_le hle) (heq_x₀ ▸ le_ciSup hbdd x₀)⟩

/-- **Supercritical exponential minimax representation in $\mathbb{R}$ ($\alpha > 1$)**:
$\exp((\alpha - 1) R_\alpha(W)) =
  \inf_{q : \forall x y,\, 0 < W(y \mid x) \to 0 < q(y)}
  \sup_{x \in X} \sum_{y \in Y} W(y \mid x)^\alpha q(y)^{1 - \alpha}$. -/
theorem exp_sub_one_mul_renyiCapacity_eq_iInf_iSup {X Y : Type*}
    [Finite X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα : 1 < α) (W : DiscreteChannel X Y) :
    Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) =
      ⨅ q : {q : PMF Y // ∀ x y, 0 < W x y → 0 < q y},
        ⨆ x : X, ∑ y : Y, (W x y).toReal ^ α * (q.val y).toReal ^ (1 - α) := by
  let mY : MeasurableSpace Y := ⊤
  have _ : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  have hge : ∀ q : {q : PMF Y // ∀ x y, 0 < W x y → 0 < q y},
      Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) ≤
        ⨆ x : X, ∑ y : Y, (W x y).toReal ^ α * (q.val y).toReal ^ (1 - α) := by
    intro q
    have hmin : ENNReal.ofReal (renyiCapacity (ENNReal.ofReal α) W) ≤
        ⨆ x : X, renyiDiv (ENNReal.ofReal α) (W x).toMeasure q.val.toMeasure :=
      (renyiCapacity_eq_iInf_iSup_renyiDiv_of_pos (zero_lt_one.trans hα) hα.ne' W).trans_le
        (iInf_le _ q.val)
    obtain ⟨x₀, hx₀⟩ := exists_eq_ciSup_of_finite
      (f := fun x : X ↦ renyiDiv (ENNReal.ofReal α) (W x).toMeasure q.val.toMeasure)
    rw [← hx₀, ofReal_le_renyiDiv_ofReal_iff_of_one_lt _ _ hα,
      hellingerIntegral_eq_ofReal_sum_of_covering hα (W x₀) q.val (q.property x₀)] at hmin
    have hreal : Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) ≤
        ∑ y : Y, (W x₀ y).toReal ^ α * (q.val y).toReal ^ (1 - α) :=
      (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
          (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α)))).1 hmin
    have hbdd_x : BddAbove (Set.range fun x : X ↦
        ∑ y : Y, (W x y).toReal ^ α * (q.val y).toReal ^ (1 - α)) :=
      Set.Finite.bddAbove (Set.finite_range _)
    exact hreal.trans (le_ciSup hbdd_x x₀)
  obtain ⟨qtilde, hcov, _, hqtilde⟩ := exists_renyiCenter_of_one_lt hα W
  let _ : Nonempty {q : PMF Y // ∀ x y, 0 < W x y → 0 < q y} := ⟨⟨qtilde, hcov⟩⟩
  have hbdd_q : BddBelow
      (Set.range fun q : {q : PMF Y // ∀ x y, 0 < W x y → 0 < q y} ↦
        ⨆ x : X, ∑ y : Y, (W x y).toReal ^ α * (q.val y).toReal ^ (1 - α)) :=
    ⟨Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W), Set.forall_mem_range.2 hge⟩
  exact le_antisymm (le_ciInf hge) ((ciInf_le hbdd_q ⟨qtilde, hcov⟩).trans_eq hqtilde)

/-- **Supercritical exponential minimax representation in $[0, \infty]$ ($\alpha > 1$)**:
$\exp((\alpha - 1) R_\alpha(W)) =
  \inf_{q \in \mathrm{PMF}(Y)} \sup_{x \in X} \sum_{y \in Y} W(y \mid x)^\alpha q(y)^{1 - \alpha}$.
-/
theorem ennreal_exp_sub_one_mul_renyiCapacity_eq_iInf_iSup {X Y : Type*}
    [Finite X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα : 1 < α) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W)) =
      ⨅ q : PMF Y, ⨆ x : X, ∑ y : Y, W x y ^ α * q y ^ (1 - α) := by
  let mY : MeasurableSpace Y := ⊤
  have _ : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  refine le_antisymm (le_iInf fun q ↦ ?_) ?_
  · have hmin : ENNReal.ofReal (renyiCapacity (ENNReal.ofReal α) W) ≤
        ⨆ x : X, renyiDiv (ENNReal.ofReal α) (W x).toMeasure q.toMeasure :=
      (renyiCapacity_eq_iInf_iSup_renyiDiv_of_pos (zero_lt_one.trans hα) hα.ne' W).trans_le
        (iInf_le _ q)
    obtain ⟨x₀, hx₀⟩ := exists_eq_ciSup_of_finite
      (f := fun x : X ↦ renyiDiv (ENNReal.ofReal α) (W x).toMeasure q.toMeasure)
    rw [← hx₀, ofReal_le_renyiDiv_ofReal_iff_of_one_lt _ _ hα,
      hellingerIntegral_eq_sum_ennreal_of_one_lt hα (W x₀) q] at hmin
    exact hmin.trans (le_iSup (fun x : X ↦ ∑ y : Y, W x y ^ α * q y ^ (1 - α)) x₀)
  · obtain ⟨qtilde, hcov, hle, _⟩ := exists_renyiCenter_of_one_lt hα W
    refine (iInf_le _ qtilde).trans (iSup_le fun x ↦ ?_)
    rw [← hellingerIntegral_eq_sum_ennreal_of_one_lt hα (W x) qtilde,
      hellingerIntegral_eq_ofReal_sum_of_covering hα (W x) qtilde (hcov x)]
    exact ENNReal.ofReal_le_ofReal (hle x)

end MinimaxAndCenters

end InformationTheory

end
