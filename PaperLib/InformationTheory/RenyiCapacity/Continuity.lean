module

public import PaperLib.InformationTheory.RenyiCapacity.Endpoints

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Boundary Continuity of Rényi Channel Capacity at Orders $0$ and $\infty$

This module establishes quantitative bounds and boundary limit theorems for the finite-alphabet
Rényi channel capacity $R_\alpha(W)$ at the two extreme orders $\alpha = 0$ and $\alpha = \infty$:

1. **Minimum Positive Transition Weight and Right-Continuity at $\alpha = 0$**: defining the
   minimum positive transition probability $w_{\min}(W) \in (0, 1]$, we prove the quantitative
   subcritical upper bound
   $$I_\alpha(p, W) \le I_0(p, W) +
     \frac{\alpha}{1 - \alpha} \bigl(-\log w_{\min}(W) + \log |Y|\bigr)$$
   for all $0 < \alpha < 1$, deduce
   $R_0(W) \le R_\alpha(W) \le R_0(W) + \frac{\alpha}{1 - \alpha} (-\log w_{\min}(W) + \log |Y|)$,
   and conclude right-continuity $\lim_{\alpha \downarrow 0} R_\alpha(W) = R_0(W)$ both along
   $\alpha \in \mathbb{R}_{>0}$ and along $\alpha \in (0, \infty]$.
2. **Limit at $\alpha = \infty$**: comparing $I_\alpha(U_X, W)$ under the uniform input distribution
   with $R_\infty(W) = \log \sum_{y \in Y} \max_{x \in X} W(y \mid x)$, we prove
   $\lim_{\alpha \to \infty} R_\alpha(W) = R_\infty(W)$ both along $\alpha \in \mathbb{R}$ and
   along $\alpha \in [0, \infty]$.

## Main declarations

- `InformationTheory.minPosTransitionProb`, `InformationTheory.minPosTransitionProb_def`,
  `InformationTheory.minPosTransitionProb_pos`, `InformationTheory.minPosTransitionProb_le_one`,
  `InformationTheory.minPosTransitionProb_le`: minimum positive transition weight $w_{\min}(W)$
  of a discrete channel.
- `InformationTheory.channelSibsonMutualInfo_le_zero_add`,
  `InformationTheory.renyiCapacity_le_zero_add`,
  `InformationTheory.tendsto_renyiCapacity_ofReal_nhdsGT_zero`,
  `InformationTheory.tendsto_renyiCapacity_nhdsGT_zero`: quantitative order-$0$ sandwich and
  right-continuity $\lim_{\alpha \downarrow 0} R_\alpha(W) = R_0(W)$.
- `InformationTheory.tendsto_renyiCapacity_ofReal_atTop`,
  `InformationTheory.tendsto_renyiCapacity_nhdsLT_top`: limit at infinity
  $\lim_{\alpha \to \infty} R_\alpha(W) = R_\infty(W)$.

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

/-! ### Minimum positive transition weight and right-continuity at order zero -/

section MinProb

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Minimum positive transition probability
$w_{\min}(W) = \min (\{1\} \cup \{W(y \mid x) : W(y \mid x) > 0\}) \in (0, 1]$ of a discrete
channel `W : DiscreteChannel X Y`. -/
def minPosTransitionProb (W : DiscreteChannel X Y) : ℝ :=
  ({1} ∪ (Finset.univ.filter (fun xy : X × Y ↦ 0 < W xy.1 xy.2)).image
    (fun xy : X × Y ↦ (W xy.1 xy.2).toReal)).min'
    (by simp)

/-- Definitional unfolding of `minPosTransitionProb`. -/
lemma minPosTransitionProb_def (W : DiscreteChannel X Y) :
    minPosTransitionProb W =
      ({1} ∪ (Finset.univ.filter (fun xy : X × Y ↦ 0 < W xy.1 xy.2)).image
        (fun xy : X × Y ↦ (W xy.1 xy.2).toReal)).min'
        (by simp) := rfl

/-- Strict positivity `0 < minPosTransitionProb W`. -/
theorem minPosTransitionProb_pos (W : DiscreteChannel X Y) :
    0 < minPosTransitionProb W := by
  rw [minPosTransitionProb_def, Finset.lt_min'_iff]
  intro r hr
  rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hr
  rcases hr with rfl | ⟨⟨x, y⟩, hxy, rfl⟩
  · exact zero_lt_one
  · rw [Finset.mem_filter] at hxy
    exact ENNReal.toReal_pos hxy.2.ne' ((W x).apply_ne_top y)

/-- Upper bound `minPosTransitionProb W ≤ 1`. -/
theorem minPosTransitionProb_le_one (W : DiscreteChannel X Y) :
    minPosTransitionProb W ≤ 1 :=
  Finset.min'_le _ 1 (by simp)

/-- Every strictly positive transition probability satisfies
`minPosTransitionProb W ≤ (W x y).toReal`. -/
theorem minPosTransitionProb_le (W : DiscreteChannel X Y) {x : X} {y : Y} (hW : 0 < W x y) :
    minPosTransitionProb W ≤ (W x y).toReal := by
  refine Finset.min'_le _ _ ?_
  rw [Finset.mem_union, Finset.mem_image]
  right
  exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ (x, y), hW⟩, rfl⟩

/-- Quantitative subcritical upper bound on channel Sibson mutual information:
for $0 < \alpha < 1$,
$$I_\alpha(p, W) \le
  I_0(p, W) + \frac{\alpha}{1 - \alpha}\bigl(-\log w_{\min}(W) + \log |Y|\bigr).$$ -/
theorem channelSibsonMutualInfo_le_zero_add {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo (ENNReal.ofReal α) p W ≤
      channelSibsonMutualInfo 0 p W +
        α / (1 - α) * (-Real.log (minPosTransitionProb W) + Real.log (Fintype.card Y)) := by
  let _ : Nonempty X := p.support_nonempty.nonempty
  let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  set wmin : ℝ := minPosTransitionProb W
  have hwmin_pos : 0 < wmin := minPosTransitionProb_pos W
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  set M₀ : ℝ := ⨆ y : Y, channelZeroWeight p W y
  have hM₀_pos : 0 < M₀ := by
    obtain ⟨x₀, hx₀⟩ := p.support_nonempty
    obtain ⟨y₀, hy₀⟩ := (W x₀).support_nonempty
    have hpx₀ : 0 < (p x₀).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff p x₀).1 hx₀) (p.apply_ne_top x₀)
    have hW_pos : 0 < W x₀ y₀ :=
      pos_iff_ne_zero.2 ((PMF.mem_support_iff (W x₀) y₀).1 hy₀)
    have hw_le : (p x₀).toReal ≤ channelZeroWeight p W y₀ := by
      rw [channelZeroWeight_def]
      exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_filter.2 ⟨Finset.mem_univ x₀, hW_pos⟩)
    exact (hpx₀.trans_le hw_le).trans_le (le_ciSup (Finite.bddAbove_range _) y₀)
  have hZ_ge : wmin * M₀ ^ α⁻¹ ≤ sibsonPartitionSum α p W := by
    obtain ⟨y_star, _, hy_star⟩ :=
      Finset.exists_max_image Finset.univ (channelZeroWeight p W) Finset.univ_nonempty
    have hM₀_eq : channelZeroWeight p W y_star = M₀ :=
      le_antisymm (le_ciSup (Finite.bddAbove_range _) y_star)
        (ciSup_le fun y ↦ hy_star y (Finset.mem_univ y))
    have hinner : wmin ^ α * M₀ ≤ ∑ x : X, (p x).toReal * (W x y_star).toReal ^ α := by
      rw [← hM₀_eq, channelZeroWeight_def, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with hW
      · rw [mul_comm (wmin ^ α)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hwmin_pos.le (minPosTransitionProb_le W hW) hα₀.le)
          ENNReal.toReal_nonneg
      · exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
    calc wmin * M₀ ^ α⁻¹
        = (wmin ^ α) ^ α⁻¹ * M₀ ^ α⁻¹ := by
            rw [← Real.rpow_mul hwmin_pos.le, mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
      _ = (wmin ^ α * M₀) ^ α⁻¹ :=
            (Real.mul_rpow (Real.rpow_nonneg hwmin_pos.le α) hM₀_pos.le).symm
      _ ≤ (∑ x : X, (p x).toReal * (W x y_star).toReal ^ α) ^ α⁻¹ :=
            Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hwmin_pos.le α) hM₀_pos.le)
              hinner (inv_nonneg.2 hα₀.le)
      _ ≤ sibsonPartitionSum α p W := by
            rw [sibsonPartitionSum_def]
            exact Finset.single_le_sum
              (f := fun y : Y ↦ (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹)
              (fun y _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦
                mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)) α⁻¹)
              (Finset.mem_univ y_star)
  have hlog : Real.log (wmin * M₀ ^ α⁻¹) ≤ Real.log (sibsonPartitionSum α p W) :=
    Real.log_le_log (mul_pos hwmin_pos (Real.rpow_pos_of_pos hM₀_pos α⁻¹)) hZ_ge
  rw [Real.log_mul hwmin_pos.ne' (Real.rpow_pos_of_pos hM₀_pos α⁻¹).ne',
    Real.log_rpow hM₀_pos] at hlog
  rw [channelSibsonMutualInfo_ofReal_eq hα₀ hα₁.ne, channelSibsonMutualInfo_zero_eq]
  have hneg : α / (α - 1) < 0 := div_neg_of_pos_of_neg hα₀ (sub_neg.2 hα₁)
  have hmul := mul_le_mul_of_nonpos_left hlog hneg.le
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hM₀_ge_inv : (Fintype.card Y : ℝ)⁻¹ ≤ M₀ := by
    rw [← one_div, div_le_iff₀' hcard_pos]
    have hsum1 : (1 : ℝ) ≤ ∑ y : Y, channelZeroWeight p W y := by
      have hp1 : ∑ x : X, (p x).toReal = 1 := by
        rw [← ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
        have h1 : ∑ x : X, p x = 1 := (tsum_fintype (fun x : X ↦ p x)).symm.trans p.tsum_coe
        rw [h1, ENNReal.toReal_one]
      calc (1 : ℝ) = ∑ x : X, (p x).toReal := hp1.symm
        _ ≤ ∑ x : X, ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < W x y), (p x).toReal := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              obtain ⟨y₀, hy₀⟩ := (W x).support_nonempty
              have hW_pos : 0 < W x y₀ :=
                pos_iff_ne_zero.2 ((PMF.mem_support_iff (W x) y₀).1 hy₀)
              have hne : (Finset.univ.filter (fun y : Y ↦ 0 < W x y)).Nonempty :=
                ⟨y₀, Finset.mem_filter.2 ⟨Finset.mem_univ y₀, hW_pos⟩⟩
              rw [Finset.sum_const, nsmul_eq_mul]
              exact le_mul_of_one_le_left ENNReal.toReal_nonneg
                (Nat.one_le_cast.2 (Finset.Nonempty.card_pos hne))
        _ = ∑ y : Y, channelZeroWeight p W y := by
              simp_rw [channelZeroWeight_def, Finset.sum_filter]
              exact Finset.sum_comm
    calc (1 : ℝ) ≤ ∑ y : Y, channelZeroWeight p W y := hsum1
      _ ≤ ∑ _ : Y, M₀ := Finset.sum_le_sum fun y _ ↦ le_ciSup (Finite.bddAbove_range _) y
      _ = Fintype.card Y * M₀ := by simp
  have hneg_log_M₀ : -Real.log M₀ ≤ Real.log (Fintype.card Y) := by
    calc -Real.log M₀ ≤ -Real.log (Fintype.card Y : ℝ)⁻¹ :=
          neg_le_neg (Real.log_le_log (inv_pos.2 hcard_pos) hM₀_ge_inv)
      _ = Real.log (Fintype.card Y) := by rw [Real.log_inv, neg_neg]
  have hne2 : 1 - α ≠ 0 := h1α.ne'
  have hne0 : α ≠ 0 := hα₀.ne'
  have hneg_eq : α / (α - 1) = -(α / (1 - α)) := by
    rw [← neg_sub 1 α, div_neg]
  have hinv_eq : α / (α - 1) * (α⁻¹ * Real.log M₀) =
      -Real.log M₀ + α / (1 - α) * (-Real.log M₀) := by
    have hne1 : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne
    field_simp [hne1, hne2, hne0]
    ring
  have hM₀_eq' : (⨆ y : Y, channelZeroWeight p W y) = M₀ := rfl
  rw [hM₀_eq']
  have hcoeff_nn : 0 ≤ α / (1 - α) := div_nonneg hα₀.le h1α.le
  calc α / (α - 1) * Real.log (sibsonPartitionSum α p W)
      ≤ α / (α - 1) * (Real.log wmin + α⁻¹ * Real.log M₀) := hmul
    _ = -Real.log M₀ + α / (1 - α) * (-Real.log wmin) + α / (1 - α) * (-Real.log M₀) := by
          rw [mul_add, hinv_eq, hneg_eq]
          ring
    _ ≤ -Real.log M₀ + α / (1 - α) * (-Real.log wmin) +
          α / (1 - α) * Real.log (Fintype.card Y) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hneg_log_M₀ hcoeff_nn) _
    _ = -Real.log M₀ +
          α / (1 - α) * (-Real.log (minPosTransitionProb W) + Real.log (Fintype.card Y)) := by
          ring

/-- Quantitative subcritical upper bound on Rényi channel capacity:
for $0 < \alpha < 1$,
$$R_\alpha(W) \le R_0(W) + \frac{\alpha}{1 - \alpha}\bigl(-\log w_{\min}(W) + \log |Y|\bigr).$$ -/
theorem renyiCapacity_le_zero_add {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (W : DiscreteChannel X Y) :
    renyiCapacity (ENNReal.ofReal α) W ≤
      renyiCapacity 0 W +
        α / (1 - α) * (-Real.log (minPosTransitionProb W) + Real.log (Fintype.card Y)) := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hlogw_nn : 0 ≤ -Real.log (minPosTransitionProb W) :=
      neg_nonneg.2 (Real.log_nonpos (minPosTransitionProb_pos W).le (minPosTransitionProb_le_one W))
    have hcard_nn : 0 ≤ Real.log (Fintype.card Y) := by
      rcases isEmpty_or_nonempty Y with _ | _
      · simp
      · exact Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
    simp only [renyiCapacity_eq_zero_of_isEmpty, zero_add]
    exact mul_nonneg (div_nonneg hα₀.le (sub_pos.2 hα₁).le) (add_nonneg hlogw_nn hcard_nn)
  · obtain ⟨pStar, _, hpStar⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hα₀ hα₁.ne W
    rw [← hpStar]
    exact (channelSibsonMutualInfo_le_zero_add hα₀ hα₁ pStar W).trans
      (add_le_add_left (channelSibsonMutualInfo_le_renyiCapacity 0 pStar W) _)

end MinProb

/-! ### Boundary limits of Rényi channel capacity at $0$ and $\infty$ -/

section BoundaryLimits

variable {X Y : Type*} [Finite X] [Finite Y]

/-- **Right-continuity of Rényi channel capacity at $\alpha = 0$ along positive reals**:
$\lim_{\alpha \downarrow 0} R_\alpha(W) = R_0(W)$. -/
theorem tendsto_renyiCapacity_ofReal_nhdsGT_zero (W : DiscreteChannel X Y) :
    Tendsto (fun α : ℝ ↦ renyiCapacity (ENNReal.ofReal α) W)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (renyiCapacity 0 W)) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let g : ℝ → ℝ := fun α ↦
    renyiCapacity 0 W +
      α / (1 - α) * (-Real.log (minPosTransitionProb W) + Real.log (Fintype.card Y))
  have hg_cont : ContinuousAt g 0 := by
    dsimp [g]
    exact continuousAt_const.add
      ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)).mul
        continuousAt_const)
  have hg_tendsto : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (renyiCapacity 0 W)) := by
    simpa [g] using hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with α _
    exact renyiCapacity_mono W zero_le
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with α ⟨hα₀, hα₁⟩
    exact renyiCapacity_le_zero_add hα₀ hα₁ W

/-- **Right-continuity of Rényi channel capacity at $\alpha = 0$ in $[0, \infty]$**:
$\lim_{\alpha \downarrow 0} R_\alpha(W) = R_0(W)$ along `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem tendsto_renyiCapacity_nhdsGT_zero (W : DiscreteChannel X Y) :
    Tendsto (fun α : ℝ≥0∞ ↦ renyiCapacity α W)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (renyiCapacity 0 W)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with α _
    exact ha.trans_le (renyiCapacity_mono W zero_le)
  · have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
        renyiCapacity (ENNReal.ofReal x) W < b :=
      (tendsto_renyiCapacity_ofReal_nhdsGT_zero W).eventually (Iio_mem_nhds hb)
    obtain ⟨r, hr0, hrb⟩ :=
      (eventually_nhdsWithin_iff.1 hev).exists_gt
    filter_upwards [Ioo_mem_nhdsGT (ENNReal.ofReal_pos.2 hr0)] with α ⟨_, hα_lt⟩
    exact (renyiCapacity_mono W hα_lt.le).trans_lt (hrb hr0)

/-- **Limit of Rényi channel capacity as $\alpha \to \infty$ along reals**:
$\lim_{\alpha \to \infty} R_\alpha(W) = R_\infty(W)$. -/
theorem tendsto_renyiCapacity_ofReal_atTop (W : DiscreteChannel X Y) :
    Tendsto (fun α : ℝ ↦ renyiCapacity (ENNReal.ofReal α) W)
      atTop (nhds (renyiCapacity ∞ W)) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
    let pU : PMF X := PMF.uniformFintype X
    let m : Y → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ (W x y).toReal)
    have hm_pos : ∀ y : Y, 0 ≤ m y := fun y ↦
      ENNReal.toReal_nonneg.trans (Finset.le_sup' (fun x : X ↦ (W x y).toReal)
        (Finset.mem_univ (Classical.arbitrary X)))
    set S : ℝ := ∑ y : Y, m y
    have hS_pos : 0 < S := by
      obtain ⟨y₀, hy₀⟩ := (W (Classical.arbitrary X)).support_nonempty
      have hw_pos : 0 < (W (Classical.arbitrary X) y₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ y₀).1 hy₀)
          ((W (Classical.arbitrary X)).apply_ne_top y₀)
      exact (hw_pos.trans_le (Finset.le_sup' (fun x : X ↦ (W x y₀).toReal)
        (Finset.mem_univ (Classical.arbitrary X)))).trans_le
        (Finset.single_le_sum (fun y _ ↦ hm_pos y) (Finset.mem_univ y₀))
    have hRtop : renyiCapacity ∞ W = Real.log S := by
      rw [renyiCapacity_top_eq_log_sum_sup']
    let g : ℝ → ℝ := fun α ↦
      α / (α - 1) * (Real.log S - α⁻¹ * Real.log (Fintype.card X))
    have hg_tendsto : Tendsto g atTop (nhds (renyiCapacity ∞ W)) := by
      have h1 : Tendsto (fun α : ℝ ↦ α / (α - 1)) atTop (nhds 1) := by
        have hsub : Tendsto (fun α : ℝ ↦ 1 + (α - 1)⁻¹) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
            (tendsto_id.atTop_add tendsto_const_nhds))
        rw [add_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
        have hne : α - 1 ≠ 0 := (sub_pos.2 hα).ne'
        field_simp
        ring
      have h2 : Tendsto (fun α : ℝ ↦ Real.log S - α⁻¹ * Real.log (Fintype.card X))
          atTop (nhds (Real.log S - 0 * Real.log (Fintype.card X))) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.mul tendsto_const_nhds)
      rw [zero_mul, sub_zero] at h2
      simpa [g, hRtop] using h1.mul h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_tendsto tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      have hα₀ : 0 < α := zero_lt_one.trans hα
      have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
      have hZ_ge : (Fintype.card X : ℝ) ^ (-α⁻¹) * S ≤ sibsonPartitionSum α pU W := by
        rw [sibsonPartitionSum_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        obtain ⟨x_y, _, hx_y⟩ :=
          Finset.exists_max_image Finset.univ (fun x : X ↦ (W x y).toReal) Finset.univ_nonempty
        have hm_eq : (W x_y y).toReal = m y :=
          le_antisymm (Finset.le_sup' (fun x : X ↦ (W x y).toReal) (Finset.mem_univ x_y))
            (Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ hx_y x (Finset.mem_univ x))
        have hterm : (Fintype.card X : ℝ)⁻¹ * (W x_y y).toReal ^ α ≤
            ∑ x : X, (pU x).toReal * (W x y).toReal ^ α := by
          have hpU : (pU x_y).toReal = (Fintype.card X : ℝ)⁻¹ := by
            simp [pU, PMF.uniformFintype_apply]
          rw [← hpU]
          exact Finset.single_le_sum
            (f := fun x : X ↦ (pU x).toReal * (W x y).toReal ^ α)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))
            (Finset.mem_univ x_y)
        have hpow_eq : ((Fintype.card X : ℝ)⁻¹ * (W x_y y).toReal ^ α) ^ α⁻¹ =
            (Fintype.card X : ℝ) ^ (-α⁻¹) * m y := by
          rw [Real.mul_rpow (inv_nonneg.2 hcard_pos.le)
            (Real.rpow_nonneg ENNReal.toReal_nonneg α),
            ← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hα₀.ne',
            Real.rpow_one, hm_eq, Real.inv_rpow hcard_pos.le,
            ← Real.rpow_neg hcard_pos.le]
        rw [← hpow_eq]
        exact Real.rpow_le_rpow (mul_nonneg (inv_nonneg.2 hcard_pos.le)
          (Real.rpow_nonneg ENNReal.toReal_nonneg α)) hterm (inv_nonneg.2 hα₀.le)
      have hlog : Real.log ((Fintype.card X : ℝ) ^ (-α⁻¹) * S) ≤
          Real.log (sibsonPartitionSum α pU W) :=
        Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hcard_pos _) hS_pos) hZ_ge
      rw [Real.log_mul (Real.rpow_pos_of_pos hcard_pos _).ne' hS_pos.ne',
        Real.log_rpow hcard_pos] at hlog
      have hpos : 0 < α / (α - 1) := div_pos hα₀ (sub_pos.2 hα)
      calc g α
          = α / (α - 1) * (-α⁻¹ * Real.log (Fintype.card X) + Real.log S) := by
              dsimp [g]; ring
        _ ≤ α / (α - 1) * Real.log (sibsonPartitionSum α pU W) :=
              mul_le_mul_of_nonneg_left hlog hpos.le
        _ = channelSibsonMutualInfo (ENNReal.ofReal α) pU W :=
              (channelSibsonMutualInfo_ofReal_eq hα₀ hα.ne' pU W).symm
        _ ≤ renyiCapacity (ENNReal.ofReal α) W :=
              channelSibsonMutualInfo_le_renyiCapacity _ pU W
    · filter_upwards with α
      exact renyiCapacity_mono W le_top

/-- **Limit of Rényi channel capacity as $\alpha \to \infty$ in $[0, \infty]$**:
$\lim_{\alpha \uparrow \infty} R_\alpha(W) = R_\infty(W)$ along `nhdsWithin ∞ (Set.Iio ∞)`. -/
theorem tendsto_renyiCapacity_nhdsLT_top (W : DiscreteChannel X Y) :
    Tendsto (fun α : ℝ≥0∞ ↦ renyiCapacity α W)
      (nhdsWithin ∞ (Set.Iio ∞)) (nhds (renyiCapacity ∞ W)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hev : ∀ᶠ x : ℝ in atTop, a < renyiCapacity (ENNReal.ofReal x) W :=
      (tendsto_renyiCapacity_ofReal_atTop W).eventually (Ioi_mem_nhds ha)
    obtain ⟨r, hr⟩ := hev.exists
    filter_upwards [Ioo_mem_nhdsLT (ENNReal.ofReal_lt_top (r := r))] with α ⟨hα_gt, _⟩
    exact hr.trans_le (renyiCapacity_mono W hα_gt.le)
  · filter_upwards [self_mem_nhdsWithin] with α _
    exact (renyiCapacity_mono W le_top).trans_lt hb

end BoundaryLimits

end InformationTheory

end
