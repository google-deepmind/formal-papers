/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem

/-!
# Mismatched Channel Mutual Information, Maximum-Likelihood Decoding, and Achievability

Mismatched base-$2$ channel mutual information $I_{\mathrm{mis}}(p, W, \hat{W})$, divergence defect
identities, Bayes-posterior relative-entropy bound $I_{\mathrm{mis}}(p, W, \hat{W}) \le I(p, W)$
with equality characterization, concavity in $\hat{W}$ on output-marginal-preserving slices,
mismatched maximum-likelihood decoders (`IsMismatchedMLDecoder`, `mismatchedMLDecoder`),
non-asymptotic random-coding and tie-preserving half-codebook expurgation bounds, operational
mismatched capacities, and achievability coding theorems.

By Lean's totalization `Real.logb 2 0 = 0`, the real-valued definition `mismatchedMutualInfo`
evaluates unsupported summands where $\hat{W}(y \mid x) = 0$ (or $(p \hat{W})(y) = 0$) to $0$;
accordingly, all divergence, concavity, concentration, and coding theorems carry an explicit
support-domination hypothesis `∀ x y, W x y ≠ 0 → W_hat x y ≠ 0`, ensuring the logarithm argument
is strictly positive on every positive-probability pair.

## Main declarations

- `PaperLib.InformationTheory.mismatchedMutualInfo`,
  `PaperLib.InformationTheory.mismatchedMutualInfo_def`,
  `PaperLib.InformationTheory.mismatchedMutualInfo_self`,
  `PaperLib.InformationTheory.mismatchedMutualInfo_eq_sub_klDiv`,
  `PaperLib.InformationTheory.mismatchedMutualInfo_le_channelMutualInfo`,
  `PaperLib.InformationTheory.mismatchedMutualInfo_eq_channelMutualInfo_iff`,
  `PaperLib.InformationTheory.mismatchedMutualInfo_concave_right`.
- `PaperLib.InformationTheory.IsMismatchedMLDecoder`,
  `PaperLib.InformationTheory.isMismatchedMLDecoder_def`,
  `PaperLib.InformationTheory.isMismatchedMLDecoder_iff`,
  `PaperLib.InformationTheory.mismatchedMLDecoder`,
  `PaperLib.InformationTheory.isMismatchedMLDecoder_mismatchedMLDecoder`,
  `PaperLib.InformationTheory.mismatchedMLDecoder_orderEmbOfFin`.
- `PaperLib.InformationTheory.IsMismatchedAchievableMaxRate`,
  `PaperLib.InformationTheory.isMismatchedAchievableMaxRate_def`,
  `PaperLib.InformationTheory.isMismatchedAchievableMaxRate_iff`,
  `PaperLib.InformationTheory.IsMismatchedAchievableAvgRate`,
  `PaperLib.InformationTheory.isMismatchedAchievableAvgRate_def`,
  `PaperLib.InformationTheory.isMismatchedAchievableAvgRate_iff`,
  `PaperLib.InformationTheory.operationalMismatchedMaxCapacity`,
  `PaperLib.InformationTheory.operationalMismatchedMaxCapacity_def`,
  `PaperLib.InformationTheory.operationalMismatchedAvgCapacity`,
  `PaperLib.InformationTheory.operationalMismatchedAvgCapacity_def`,
  `PaperLib.InformationTheory.IsMismatchedAchievableMaxRate.isAchievableMaxRate`,
  `PaperLib.InformationTheory.IsMismatchedAchievableAvgRate.isAchievableAvgRate`,
  `PaperLib.InformationTheory.IsMismatchedAchievableMaxRate.isMismatchedAchievableAvgRate`,
  `PaperLib.InformationTheory.isMismatchedAchievableMaxRate_zero`,
  `PaperLib.InformationTheory.isMismatchedAchievableAvgRate_zero`,
  `PaperLib.InformationTheory.operationalMismatchedMaxCapacity_le_operationalMaxCapacity`,
  `PaperLib.InformationTheory.operationalMismatchedMaxCapacity_nonneg`,
  `PaperLib.InformationTheory.operationalMismatchedAvgCapacity_nonneg`,
  `PaperLib.InformationTheory.operationalMismatchedMaxCapacity_le_operationalMismatchedAvgCapacity`,
  `PaperLib.InformationTheory.operationalMismatchedAvgCapacity_le_operationalAvgCapacity`.
- `PaperLib.InformationTheory.mismatchedInfoVariance`,
  `PaperLib.InformationTheory.mismatchedInfoVariance_def`,
  `PaperLib.InformationTheory.mismatchedInfoVariance_nonneg`,
  `PaperLib.InformationTheory.sum_channelJointPMF_mul_mismatchedInfoDensity`,
  `PaperLib.InformationTheory.sum_channelJointPMF_pi_mul_mismatchedBlockInfoDensity`,
  `PaperLib.InformationTheory.sum_channelJointPMF_pi_mul_mismatchedBlockInfoDensity_sub_sq`,
  `PaperLib.InformationTheory.mismatchedThresholdSet_compl_prob_le_chebyshev`,
  `PaperLib.InformationTheory.mismatchedThresholdSet_falseAlarm_prob_le`,
  `PaperLib.InformationTheory.exists_mismatchedML_blockCode_avgBlockError_le`,
  `PaperLib.InformationTheory.exists_expurgated_mismatchedML_code_maxBlockError_le`,
  `PaperLib.InformationTheory.isMismatchedAchievableMaxRate_of_lt_mismatchedMutualInfo_pmf`,
  `PaperLib.InformationTheory.isMismatchedAchievableAvgRate_of_lt_mismatchedMutualInfo_pmf`,
  `PaperLib.InformationTheory.isMismatchedAchievableMaxRate_of_lt_mismatchedMutualInfo`,
  `PaperLib.InformationTheory.isMismatchedAchievableAvgRate_of_lt_mismatchedMutualInfo`,
  `PaperLib.InformationTheory.mismatchedMutualInfo_le_operationalMismatchedMaxCapacity`,
  `PaperLib.InformationTheory.mismatchedMutualInfo_le_operationalMismatchedAvgCapacity`,
  `PaperLib.InformationTheory.mismatchedMutualInfo_le_operationalMaxCapacity`,
  `PaperLib.InformationTheory.mismatchedMutualInfo_le_operationalAvgCapacity`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### Mismatched channel mutual information and divergence geometry -/

section MismatchedMutualInfo

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have h1 : ∑ a : α, μ a = 1 := (tsum_fintype (fun a ↦ μ a)).symm.trans μ.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a), h1, ENNReal.toReal_one]

private lemma outputPMF_toReal_pos_of_joint_ne_zero {X Y : Type*} [Finite X] (p : PMF X)
    (W : DiscreteChannel X Y) {x : X} {y : Y} (hpx : p x ≠ 0) (hwxy : W x y ≠ 0) :
    0 < (channelOutputPMF p W y).toReal := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [toReal_channelOutputPMF_apply]
  exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x))
    (ENNReal.toReal_pos hwxy ((W x).apply_ne_top y))) (Finset.single_le_sum
    (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))

private lemma outputPMF_hat_toReal_pos {X Y : Type*} [Finite X] (p : PMF X)
    (W W_hat : DiscreteChannel X Y) (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0)
    {y : Y} (hqy : channelOutputPMF p W y ≠ 0) :
    0 < (channelOutputPMF p W_hat y).toReal := by
  let _ : Fintype X := Fintype.ofFinite X
  have hqy_pos := ENNReal.toReal_pos hqy ((channelOutputPMF p W).apply_ne_top y)
  obtain ⟨x₀, hx₀⟩ : ∃ x : X, (p x).toReal * (W x y).toReal ≠ 0 := by
    by_contra hno; push Not at hno
    exact hqy_pos.ne'
      (by rw [toReal_channelOutputPMF_apply]; exact Finset.sum_eq_zero fun x _ ↦ hno x)
  exact outputPMF_toReal_pos_of_joint_ne_zero p W_hat
    (fun h ↦ hx₀ (by simp [h])) (hsupp x₀ y (fun h ↦ hx₀ (by simp [h])))

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Base-$2$ mismatched channel mutual information (in bits).

Note: By Lean's real-logarithm convention `Real.logb 2 0 = 0`, any summand where
`W_hat x y = 0` or `channelOutputPMF p W_hat y = 0` contributes `0`. Theorems relating this
quantity to Kullback–Leibler divergences, channel capacity, or error exponents require the support
condition `∀ x y, W x y ≠ 0 → W_hat x y ≠ 0` so that the ratio inside `Real.logb 2` is strictly
positive whenever `(p x).toReal * (W x y).toReal ≠ 0`. -/
def mismatchedMutualInfo (p : PMF X) (W W_hat : DiscreteChannel X Y) : ℝ :=
  ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal *
    Real.logb 2 ((W_hat x y).toReal / (channelOutputPMF p W_hat y).toReal)

/-- Definitional unfolding of `mismatchedMutualInfo`. -/
lemma mismatchedMutualInfo_def (p : PMF X) (W W_hat : DiscreteChannel X Y) :
    mismatchedMutualInfo p W W_hat = ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal *
      Real.logb 2 ((W_hat x y).toReal / (channelOutputPMF p W_hat y).toReal) := by rfl

/-- When `W_hat = W`, `mismatchedMutualInfo` coincides with `channelMutualInfo p W`. -/
@[simp, grind =]
theorem mismatchedMutualInfo_self (p : PMF X) (W : DiscreteChannel X Y) :
    mismatchedMutualInfo p W W = channelMutualInfo p W := by
  rw [mismatchedMutualInfo_def, channelMutualInfo_eq_sum]

/-- On the marginal-preserving slice `channelOutputPMF p W_hat = channelOutputPMF p W` with
`∀ x y, W x y ≠ 0 → W_hat x y ≠ 0`, `mismatchedMutualInfo p W W_hat` equals `channelMutualInfo p W`
minus the conditional base-$2$ Kullback–Leibler divergence. -/
theorem mismatchedMutualInfo_eq_sub_klDiv {p : PMF X} {W W_hat : DiscreteChannel X Y}
    (hmarg : channelOutputPMF p W_hat = channelOutputPMF p W)
    (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    mismatchedMutualInfo p W W_hat = channelMutualInfo p W - ∑ x : X, (p x).toReal *
      (discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (W_hat x y).toReal) / Real.log 2) := by
  rw [mismatchedMutualInfo_def, channelMutualInfo_eq_sum]
  simp_rw [discreteKLDiv_eq_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hpx : p x = 0; · simp [hpx]
  by_cases hw : W x y = 0; · simp [hw]
  have hw_pos := ENNReal.toReal_pos hw ((W x).apply_ne_top y)
  have hwh_pos := ENNReal.toReal_pos (hsupp x y hw) ((W_hat x).apply_ne_top y)
  have hq_pos := outputPMF_toReal_pos_of_joint_ne_zero p W hpx hw
  rw [hmarg, Real.logb, Real.logb, Real.log_div hwh_pos.ne' hq_pos.ne',
    Real.log_div hw_pos.ne' hq_pos.ne', Real.log_div hw_pos.ne' hwh_pos.ne']; ring

omit [Fintype Y] in
private lemma discreteKLDiv_eq_zero_iff_of_prob {u v : X → ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hv0 : ∀ a, 0 ≤ v a) (hu1 : ∑ a, u a = 1) (hv1 : ∑ a, v a = 1)
    (hsupp : ∀ a, v a = 0 → u a = 0) : discreteKLDiv u v = 0 ↔ ∀ a, u a = v a := by
  refine ⟨fun hkl a ↦ ?_, fun heq ↦ by simp [show u = v from funext heq]⟩
  let f : X → ℝ := fun x ↦ u x * Real.log (u x / v x) - (u x - v x)
  have hf_nn : ∀ x : X, 0 ≤ f x := fun x ↦ by
    by_cases hux : u x = 0; · dsimp [f]; simp [hux, hv0 x]
    · have hux_pos := lt_of_le_of_ne (hu0 x) (Ne.symm hux)
      have hvx_pos := lt_of_le_of_ne (hv0 x) (Ne.symm (mt (hsupp x) hux))
      have hlog := Real.log_le_sub_one_of_pos (div_pos hvx_pos hux_pos)
      rw [Real.log_div hvx_pos.ne' hux_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hux_pos.le
      rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hux_pos.ne'] at hmul
      dsimp [f]; rw [Real.log_div hux_pos.ne' hvx_pos.ne']; linarith
  have hfa : f a = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hf_nn x).mp
    (by dsimp [f]; simp_rw [Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum]; linarith)
    a (Finset.mem_univ a)
  by_cases hua : u a = 0
  · dsimp [f] at hfa; simp [hua] at hfa; exact hua.trans hfa.symm
  · have hua_pos := lt_of_le_of_ne (hu0 a) (Ne.symm hua)
    have hva_pos := lt_of_le_of_ne (hv0 a) (Ne.symm (mt (hsupp a) hua))
    have hrt_pos : 0 < Real.sqrt (v a / u a) := Real.sqrt_pos.mpr (div_pos hva_pos hua_pos)
    have hlog := Real.log_le_sub_one_of_pos hrt_pos
    have hlog2 : Real.log (v a / u a) = 2 * Real.log (Real.sqrt (v a / u a)) := by
      rw [← Real.log_rpow hrt_pos, Real.rpow_two, Real.sq_sqrt (div_pos hva_pos hua_pos).le]
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : Real.log (v a / u a) ≤ 2 * (Real.sqrt (v a / u a) - 1)) hua_pos.le
    rw [Real.log_div hva_pos.ne' hua_pos.ne', Real.sqrt_div hva_pos.le] at hmul
    have hmul_sqrt : u a * (2 * (Real.sqrt (v a) / Real.sqrt (u a) - 1)) =
        2 * (Real.sqrt (u a) * Real.sqrt (v a)) - 2 * u a := by
      calc u a * (2 * (Real.sqrt (v a) / Real.sqrt (u a) - 1))
          = 2 * ((u a / Real.sqrt (u a)) * Real.sqrt (v a)) - 2 * u a := by ring
        _ = 2 * (Real.sqrt (u a) * Real.sqrt (v a)) - 2 * u a := by
            rw [Real.div_sqrt]
    have hsq_le : (Real.sqrt (u a) - Real.sqrt (v a)) ^ 2 ≤ f a := by
      have hsu : Real.sqrt (u a) ^ 2 = u a := Real.sq_sqrt hua_pos.le
      have hsv : Real.sqrt (v a) ^ 2 = v a := Real.sq_sqrt hva_pos.le
      dsimp [f]; rw [Real.log_div hua_pos.ne' hva_pos.ne']; linarith [hmul, hmul_sqrt]
    exact (Real.sqrt_inj (hu0 a) (hv0 a)).mp (sub_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (hsq_le.trans_eq hfa) (sq_nonneg _))))

private lemma channelMutualInfo_sub_mismatchedMutualInfo_eq (p : PMF X)
    (W W_hat : DiscreteChannel X Y) (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    channelMutualInfo p W - mismatchedMutualInfo p W W_hat =
      ∑ y : Y, ((channelOutputPMF p W y).toReal / Real.log 2) * discreteKLDiv
        (fun x ↦ (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal)
        (fun x ↦ (p x).toReal * (W_hat x y).toReal / (channelOutputPMF p W_hat y).toReal) := by
  rw [channelMutualInfo_eq_sum, mismatchedMutualInfo_def, Finset.sum_comm]
  nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hqy : channelOutputPMF p W y = 0
  · have hterm0 : ∀ x : X, (p x).toReal * (W x y).toReal = 0 := fun x ↦ by
      have hle : (p x).toReal * (W x y).toReal ≤ (channelOutputPMF p W y).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
      rw [hqy] at hle; simp only [ENNReal.toReal_zero] at hle
      exact le_antisymm hle (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simp [hqy, hterm0]
  · have hqy_pos := ENNReal.toReal_pos hqy ((channelOutputPMF p W).apply_ne_top y)
    have hqhy_pos := outputPMF_hat_toReal_pos p W W_hat hsupp hqy
    rw [discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p x = 0; · simp [hpx]
    by_cases hw : W x y = 0; · simp [hw]
    have hpx_pos := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    have hw_pos := ENNReal.toReal_pos hw ((W x).apply_ne_top y)
    have hwh_pos := ENNReal.toReal_pos (hsupp x y hw) ((W_hat x).apply_ne_top y)
    have hdiv : ((p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal) /
        ((p x).toReal * (W_hat x y).toReal / (channelOutputPMF p W_hat y).toReal) =
        ((W x y).toReal / (channelOutputPMF p W y).toReal) /
        ((W_hat x y).toReal / (channelOutputPMF p W_hat y).toReal) := by field_simp
    have hmul : ((channelOutputPMF p W y).toReal / Real.log 2) *
        ((p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal) =
        (p x).toReal * (W x y).toReal / Real.log 2 := by field_simp
    rw [hdiv, ← mul_assoc, hmul,
      Real.log_div (div_pos hw_pos hqy_pos).ne' (div_pos hwh_pos hqhy_pos).ne',
      Real.logb, Real.logb]; ring

omit [Fintype Y] in
private lemma postW_klDiv_nonneg (p : PMF X) (W W_hat : DiscreteChannel X Y)
    (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) {y : Y} (hqy : channelOutputPMF p W y ≠ 0) :
    0 ≤ discreteKLDiv
      (fun x ↦ (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal)
      (fun x ↦ (p x).toReal * (W_hat x y).toReal / (channelOutputPMF p W_hat y).toReal) := by
  have hqy_pos := ENNReal.toReal_pos hqy ((channelOutputPMF p W).apply_ne_top y)
  have hqhy_pos := outputPMF_hat_toReal_pos p W W_hat hsupp hqy
  refine discreteKLDiv_nonneg
    (fun _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hqy_pos.le)
    (fun _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hqhy_pos.le)
    (by rw [← Finset.sum_div, ← toReal_channelOutputPMF_apply, div_self hqy_pos.ne'])
    (by rw [← Finset.sum_div, ← toReal_channelOutputPMF_apply, div_self hqhy_pos.ne'])
    (fun x hx ↦ ?_)
  rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right hqhy_pos.ne') with hp0 | hwh0
  · simp [hp0]
  · have hwh_z := ((ENNReal.toReal_eq_zero_iff _).mp hwh0).resolve_right ((W_hat x).apply_ne_top y)
    simp [show W x y = 0 from by by_contra hne; exact hsupp x y hne hwh_z]

/-- **Mismatched mutual information upper bound**: whenever `∀ x y, W x y ≠ 0 → W_hat x y ≠ 0`,
`mismatchedMutualInfo p W W_hat ≤ channelMutualInfo p W`. -/
theorem mismatchedMutualInfo_le_channelMutualInfo {p : PMF X} {W W_hat : DiscreteChannel X Y}
    (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    mismatchedMutualInfo p W W_hat ≤ channelMutualInfo p W := by
  have hnn : 0 ≤ channelMutualInfo p W - mismatchedMutualInfo p W W_hat := by
    rw [channelMutualInfo_sub_mismatchedMutualInfo_eq p W W_hat hsupp]
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hqy : channelOutputPMF p W y = 0; · simp [hqy]
    · exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg log_two_pos.le)
        (postW_klDiv_nonneg p W W_hat hsupp hqy)
  linarith

/-- **Equality characterization for mismatched mutual information**: assuming
`∀ x y, W x y ≠ 0 → W_hat x y ≠ 0`, `mismatchedMutualInfo p W W_hat = channelMutualInfo p W` iff
Bayes posterior likelihood ratios agree on `p.support ×ˢ (channelOutputPMF p W).support`. -/
theorem mismatchedMutualInfo_eq_channelMutualInfo_iff {p : PMF X}
    {W W_hat : DiscreteChannel X Y} (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    mismatchedMutualInfo p W W_hat = channelMutualInfo p W ↔
      ∀ x y, p x ≠ 0 → channelOutputPMF p W y ≠ 0 →
        (W x y).toReal / (channelOutputPMF p W y).toReal =
          (W_hat x y).toReal / (channelOutputPMF p W_hat y).toReal := by
  rw [eq_comm, ← sub_eq_zero, channelMutualInfo_sub_mismatchedMutualInfo_eq p W W_hat hsupp]
  have hterm_nn : ∀ y : Y, 0 ≤ ((channelOutputPMF p W y).toReal / Real.log 2) * discreteKLDiv
      (fun x ↦ (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal)
      (fun x ↦ (p x).toReal * (W_hat x y).toReal / (channelOutputPMF p W_hat y).toReal) :=
    fun y ↦ by
      by_cases hqy : channelOutputPMF p W y = 0; · simp [hqy]
      · exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg log_two_pos.le)
          (postW_klDiv_nonneg p W W_hat hsupp hqy)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn y]
  refine ⟨fun h x y hpx hqy ↦ ?_, fun h y _ ↦ ?_⟩
  · have hqy_pos := ENNReal.toReal_pos hqy ((channelOutputPMF p W).apply_ne_top y)
    have hqhy_pos := outputPMF_hat_toReal_pos p W W_hat hsupp hqy
    have hkl0 : discreteKLDiv
        (fun x' ↦ (p x').toReal * (W x' y).toReal / (channelOutputPMF p W y).toReal)
        (fun x' ↦ (p x').toReal * (W_hat x' y).toReal / (channelOutputPMF p W_hat y).toReal) = 0 :=
      (mul_eq_zero.mp (h y (Finset.mem_univ y))).resolve_left (div_pos hqy_pos log_two_pos).ne'
    have hpost := (discreteKLDiv_eq_zero_iff_of_prob
      (fun _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hqy_pos.le)
      (fun _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hqhy_pos.le)
      (by rw [← Finset.sum_div, ← toReal_channelOutputPMF_apply, div_self hqy_pos.ne'])
      (by rw [← Finset.sum_div, ← toReal_channelOutputPMF_apply, div_self hqhy_pos.ne'])
      (fun x' hx' ↦ by
        rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hx').resolve_right hqhy_pos.ne') with hp0 | hwh0
        · simp [hp0]
        · have hwh_z := ((ENNReal.toReal_eq_zero_iff _).mp hwh0).resolve_right
            ((W_hat x').apply_ne_top y)
          simp [show W x' y = 0 from by by_contra hne; exact hsupp x' y hne hwh_z])).mp hkl0 x
    exact mul_left_cancel₀ (ENNReal.toReal_pos hpx (p.apply_ne_top x)).ne'
      (by simpa [mul_div_assoc] using hpost)
  · by_cases hqy : channelOutputPMF p W y = 0; · simp [hqy]
    · have hpost : ∀ x : X,
          (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal =
            (p x).toReal * (W_hat x y).toReal / (channelOutputPMF p W_hat y).toReal := fun x ↦ by
        by_cases hpx : p x = 0; · simp [hpx]
        · simp_rw [mul_div_assoc, h x y hpx hqy]
      simp [show (fun x : X ↦ (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal) =
        (fun x : X ↦ (p x).toReal * (W_hat x y).toReal / (channelOutputPMF p W_hat y).toReal) from
        funext hpost]

/-- **Concavity of mismatched mutual information in `W_hat` on the marginal-preserving convex
slice**. -/
theorem mismatchedMutualInfo_concave_right {a b : ℝ≥0} (hab : a + b = 1) (p : PMF X)
    (W W_hat₁ W_hat₂ : DiscreteChannel X Y)
    (hmarg : channelOutputPMF p W_hat₁ = channelOutputPMF p W_hat₂)
    (hsupp₁ : ∀ x y, W x y ≠ 0 → W_hat₁ x y ≠ 0)
    (hsupp₂ : ∀ x y, W x y ≠ 0 → W_hat₂ x y ≠ 0) :
    (a : ℝ) * mismatchedMutualInfo p W W_hat₁ + (b : ℝ) * mismatchedMutualInfo p W W_hat₂ ≤
      mismatchedMutualInfo p W (channelMix hab W_hat₁ W_hat₂) := by
  have hmix_out : channelOutputPMF p (channelMix hab W_hat₁ W_hat₂) =
      channelOutputPMF p W_hat₁ := by
    rw [channelOutputPMF_channelMix, hmarg]
    ext y; simp only [PMF.mix_apply, ← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  rw [mismatchedMutualInfo_def, mismatchedMutualInfo_def, mismatchedMutualInfo_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hpx : p x = 0; · simp [hpx]
  by_cases hw : W x y = 0; · simp [hw]
  have hwh₁_pos := ENNReal.toReal_pos (hsupp₁ x y hw) ((W_hat₁ x).apply_ne_top y)
  have hwh₂_pos := ENNReal.toReal_pos (hsupp₂ x y hw) ((W_hat₂ x).apply_ne_top y)
  have hq₀_pos := outputPMF_toReal_pos_of_joint_ne_zero p W_hat₁ hpx (hsupp₁ x y hw)
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  set m := ((channelMix hab W_hat₁ W_hat₂) x y).toReal
  have hm_eq : m = (a : ℝ) * (W_hat₁ x y).toReal + (b : ℝ) * (W_hat₂ x y).toReal := by
    rw [show m = ((channelMix hab W_hat₁ W_hat₂) x y).toReal from rfl, channelMix_apply,
      PMF.mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ((W_hat₁ x).apply_ne_top y)) (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ((W_hat₂ x).apply_ne_top y)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hm_pos : 0 < m := by
    rw [hm_eq]; rcases eq_or_lt_of_le a.coe_nonneg with ha0 | ha_pos
    · have hb1 : (b : ℝ) = 1 := by linarith
      rw [← ha0, hb1]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hwh₁_pos) (mul_nonneg b.coe_nonneg hwh₂_pos.le)
  have hconc : (a : ℝ) * Real.log (W_hat₁ x y).toReal +
      (b : ℝ) * Real.log (W_hat₂ x y).toReal ≤ Real.log m := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hwh₁_pos hm_pos)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hwh₂_pos hm_pos)
    rw [Real.log_div hwh₁_pos.ne' hm_pos.ne'] at h1
    rw [Real.log_div hwh₂_pos.ne' hm_pos.ne'] at h2
    have hadd := add_le_add (mul_le_mul_of_nonneg_left h1 a.coe_nonneg)
      (mul_le_mul_of_nonneg_left h2 b.coe_nonneg)
    have hrhs : (a : ℝ) * ((W_hat₁ x y).toReal / m - 1) +
        (b : ℝ) * ((W_hat₂ x y).toReal / m - 1) = 0 := by
      calc _ = ((a : ℝ) * (W_hat₁ x y).toReal + (b : ℝ) * (W_hat₂ x y).toReal) / m -
              ((a : ℝ) + (b : ℝ)) := by ring
        _ = 1 - 1 := by rw [← hm_eq, div_self hm_pos.ne', hab_r]
        _ = 0 := sub_self 1
    have hlhs : (a : ℝ) * Real.log (W_hat₁ x y).toReal +
        (b : ℝ) * Real.log (W_hat₂ x y).toReal - Real.log m =
        (a : ℝ) * (Real.log (W_hat₁ x y).toReal - Real.log m) +
        (b : ℝ) * (Real.log (W_hat₂ x y).toReal - Real.log m) := by
      calc _ = (a : ℝ) * Real.log (W_hat₁ x y).toReal + (b : ℝ) * Real.log (W_hat₂ x y).toReal -
              ((a : ℝ) + (b : ℝ)) * Real.log m := by rw [hab_r, one_mul]
        _ = _ := by ring
    linarith
  have hq₂ : (channelOutputPMF p W_hat₂ y).toReal = (channelOutputPMF p W_hat₁ y).toReal := by
    rw [hmarg]
  have hlog_ineq :
      (a : ℝ) * Real.logb 2 ((W_hat₁ x y).toReal / (channelOutputPMF p W_hat₁ y).toReal) +
      (b : ℝ) * Real.logb 2 ((W_hat₂ x y).toReal / (channelOutputPMF p W_hat₂ y).toReal) ≤
      Real.logb 2 (m / (channelOutputPMF p (channelMix hab W_hat₁ W_hat₂) y).toReal) := by
    rw [hq₂, hmix_out, Real.logb, Real.logb, Real.logb,
      Real.log_div hwh₁_pos.ne' hq₀_pos.ne', Real.log_div hwh₂_pos.ne' hq₀_pos.ne',
      Real.log_div hm_pos.ne' hq₀_pos.ne', ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ log_two_pos.le
    calc (a : ℝ) * (Real.log (W_hat₁ x y).toReal - Real.log (channelOutputPMF p W_hat₁ y).toReal) +
          (b : ℝ) * (Real.log (W_hat₂ x y).toReal - Real.log (channelOutputPMF p W_hat₁ y).toReal)
        = (a : ℝ) * Real.log (W_hat₁ x y).toReal + (b : ℝ) * Real.log (W_hat₂ x y).toReal -
            ((a : ℝ) + (b : ℝ)) * Real.log (channelOutputPMF p W_hat₁ y).toReal := by ring
      _ ≤ Real.log m - Real.log (channelOutputPMF p W_hat₁ y).toReal := by
            rw [hab_r, one_mul]; linarith
  calc (a : ℝ) * ((p x).toReal * (W x y).toReal *
          Real.logb 2 ((W_hat₁ x y).toReal / (channelOutputPMF p W_hat₁ y).toReal)) +
        (b : ℝ) * ((p x).toReal * (W x y).toReal *
          Real.logb 2 ((W_hat₂ x y).toReal / (channelOutputPMF p W_hat₂ y).toReal))
      = ((p x).toReal * (W x y).toReal) *
          ((a : ℝ) * Real.logb 2 ((W_hat₁ x y).toReal / (channelOutputPMF p W_hat₁ y).toReal) +
            (b : ℝ) * Real.logb 2 ((W_hat₂ x y).toReal / (channelOutputPMF p W_hat₂ y).toReal)) :=
        by ring
    _ ≤ ((p x).toReal * (W x y).toReal) *
          Real.logb 2 (m / (channelOutputPMF p (channelMix hab W_hat₁ W_hat₂) y).toReal) :=
        mul_le_mul_of_nonneg_left hlog_ineq
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

end MismatchedMutualInfo

/-! ### Mismatched maximum-likelihood decoding and operational capacities -/

section MismatchedMLCodes

variable {X Y : Type*}

/-- Predicate asserting that an `(n, M)` block code `C` uses a mismatched maximum-likelihood
decoder with respect to channel `W_hat`. -/
def IsMismatchedMLDecoder (W_hat : DiscreteChannel X Y) {n M : ℕ}
    (C : ChannelBlockCode X Y n M) : Prop :=
  ∀ (y : Fin n → Y) (m : Fin M),
    dmcExtend n W_hat (C.encoder m) y ≤ dmcExtend n W_hat (C.encoder (C.decoder y)) y

/-- Definitional unfolding of `IsMismatchedMLDecoder`. -/
lemma isMismatchedMLDecoder_def (W_hat : DiscreteChannel X Y) {n M : ℕ}
    (C : ChannelBlockCode X Y n M) : IsMismatchedMLDecoder W_hat C = ∀ (y : Fin n → Y) (m : Fin M),
      dmcExtend n W_hat (C.encoder m) y ≤ dmcExtend n W_hat (C.encoder (C.decoder y)) y := by rfl

/-- Equivalence characterization of `IsMismatchedMLDecoder`. -/
theorem isMismatchedMLDecoder_iff {W_hat : DiscreteChannel X Y} {n M : ℕ}
    {C : ChannelBlockCode X Y n M} : IsMismatchedMLDecoder W_hat C ↔ ∀ (y : Fin n → Y) (m : Fin M),
      dmcExtend n W_hat (C.encoder m) y ≤
        dmcExtend n W_hat (C.encoder (C.decoder y)) y := by rfl

/-- Canonical mismatched maximum-likelihood decoder for encoder `enc : Fin M → (Fin n → X)`
(`0 < M`) under channel `W_hat`, breaking ties in favor of the smallest index via `Fin.find`. -/
def mismatchedMLDecoder (W_hat : DiscreteChannel X Y) {n M : ℕ} (hM : 0 < M)
    (enc : Fin M → (Fin n → X)) : (Fin n → Y) → Fin M := fun y ↦ by
  classical
  exact Fin.find (fun m : Fin M ↦
    ∀ m' : Fin M, dmcExtend n W_hat (enc m') y ≤ dmcExtend n W_hat (enc m) y)
    (by
      obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image Finset.univ
        (fun m : Fin M ↦ dmcExtend n W_hat (enc m) y) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      exact ⟨m₀, fun m' ↦ hm₀ m' (Finset.mem_univ m')⟩)

/-- Canonical mismatched ML decoding maximizes `dmcExtend n W_hat (enc m) y` over `m : Fin M`. -/
theorem isMismatchedMLDecoder_mismatchedMLDecoder (W_hat : DiscreteChannel X Y) {n M : ℕ}
    (hM : 0 < M) (enc : Fin M → (Fin n → X)) :
    IsMismatchedMLDecoder W_hat ⟨enc, mismatchedMLDecoder W_hat hM enc⟩ := by
  classical
  intro y m'
  exact Fin.find_spec (p := fun m : Fin M ↦
    ∀ m'' : Fin M, dmcExtend n W_hat (enc m'') y ≤ dmcExtend n W_hat (enc m) y) _ m'

/-- Canonical smallest-index tie-breaking preserves `mismatchedMLDecoder` under order-preserving
embeddings `S.orderEmbOfFin hScard : Fin M ↪o Fin N`. -/
theorem mismatchedMLDecoder_orderEmbOfFin (W_hat : DiscreteChannel X Y) {n M N : ℕ}
    (hM : 0 < M) (hN : 0 < N) (enc : Fin N → (Fin n → X))
    {S : Finset (Fin N)} (hScard : S.card = M) {y : Fin n → Y} {k : Fin M}
    (hdec : mismatchedMLDecoder W_hat hN enc y = S.orderEmbOfFin hScard k) :
    mismatchedMLDecoder W_hat hM (enc ∘ S.orderEmbOfFin hScard) y = k := by
  classical
  let ι : Fin M ↪o Fin N := S.orderEmbOfFin hScard
  let P_N : Fin N → Prop :=
    fun m ↦ ∀ m' : Fin N, dmcExtend n W_hat (enc m') y ≤ dmcExtend n W_hat (enc m) y
  let P_M : Fin M → Prop :=
    fun j ↦ ∀ j' : Fin M, dmcExtend n W_hat (enc (ι j')) y ≤ dmcExtend n W_hat (enc (ι j)) y
  have hex_N : ∃ m : Fin N, P_N m := by
    obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image Finset.univ
      (fun m : Fin N ↦ dmcExtend n W_hat (enc m) y) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    exact ⟨m₀, fun m' ↦ hm₀ m' (Finset.mem_univ m')⟩
  have hex_M : ∃ j : Fin M, P_M j := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin M ↦ dmcExtend n W_hat (enc (ι j)) y) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    exact ⟨j₀, fun j' ↦ hj₀ j' (Finset.mem_univ j')⟩
  have hdec' : Fin.find P_N hex_N = ι k := hdec
  set k' : Fin M := Fin.find P_M hex_M
  have hspec_N : P_N (ι k) := hdec' ▸ Fin.find_spec hex_N
  have hspec_M : P_M k' := Fin.find_spec hex_M
  refine le_antisymm (not_lt.mp fun hlt ↦ Fin.find_min hex_M hlt fun j' ↦ hspec_N (ι j'))
    (not_lt.mp fun hlt ↦ Fin.find_min hex_N (hdec'.symm ▸ ι.strictMono hlt)
      fun m' ↦ (hspec_N m').trans (hspec_M k))

section AchievableMismatchedRates

variable [Fintype Y]

/-- A rate `R ≥ 0` is achievable under mismatched ML decoding and maximum block error for
`(W, W_hat)`. -/
def IsMismatchedAchievableMaxRate (W W_hat : DiscreteChannel X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
    (∀ n, IsMismatchedMLDecoder W_hat (C n)) ∧
      (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
        Filter.Tendsto (fun n ↦ maxBlockError W (C n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsMismatchedAchievableMaxRate`. -/
lemma isMismatchedAchievableMaxRate_def (W W_hat : DiscreteChannel X Y) (R : ℝ) :
    IsMismatchedAchievableMaxRate W W_hat R =
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
        (∀ n, IsMismatchedMLDecoder W_hat (C n)) ∧
          (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
            Filter.Tendsto (fun n ↦ maxBlockError W (C n)) Filter.atTop (nhds 0)) := by rfl

/-- Equivalence characterization of `IsMismatchedAchievableMaxRate`. -/
theorem isMismatchedAchievableMaxRate_iff {W W_hat : DiscreteChannel X Y} {R : ℝ} :
    IsMismatchedAchievableMaxRate W W_hat R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
        (∀ n, IsMismatchedMLDecoder W_hat (C n)) ∧
          (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
            Filter.Tendsto (fun n ↦ maxBlockError W (C n)) Filter.atTop (nhds 0) := by rfl

/-- A rate `R ≥ 0` is achievable under mismatched ML decoding and average block error for
`(W, W_hat)`. -/
def IsMismatchedAchievableAvgRate (W W_hat : DiscreteChannel X Y) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
    (∀ n, IsMismatchedMLDecoder W_hat (C n)) ∧
      (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
        Filter.Tendsto (fun n ↦ avgBlockError W (C n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsMismatchedAchievableAvgRate`. -/
lemma isMismatchedAchievableAvgRate_def (W W_hat : DiscreteChannel X Y) (R : ℝ) :
    IsMismatchedAchievableAvgRate W W_hat R =
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
        (∀ n, IsMismatchedMLDecoder W_hat (C n)) ∧
          (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
            Filter.Tendsto (fun n ↦ avgBlockError W (C n)) Filter.atTop (nhds 0)) := by rfl

/-- Equivalence characterization of `IsMismatchedAchievableAvgRate`. -/
theorem isMismatchedAchievableAvgRate_iff {W W_hat : DiscreteChannel X Y} {R : ℝ} :
    IsMismatchedAchievableAvgRate W W_hat R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
        (∀ n, IsMismatchedMLDecoder W_hat (C n)) ∧
          (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
            Filter.Tendsto (fun n ↦ avgBlockError W (C n)) Filter.atTop (nhds 0) := by rfl

/-- Operational maximum-error mismatched channel capacity. -/
def operationalMismatchedMaxCapacity (W W_hat : DiscreteChannel X Y) : ℝ :=
  sSup {R : ℝ | IsMismatchedAchievableMaxRate W W_hat R}

/-- Definitional unfolding of `operationalMismatchedMaxCapacity`. -/
lemma operationalMismatchedMaxCapacity_def (W W_hat : DiscreteChannel X Y) :
    operationalMismatchedMaxCapacity W W_hat =
      sSup {R : ℝ | IsMismatchedAchievableMaxRate W W_hat R} := by rfl

/-- Operational average-error mismatched channel capacity. -/
def operationalMismatchedAvgCapacity (W W_hat : DiscreteChannel X Y) : ℝ :=
  sSup {R : ℝ | IsMismatchedAchievableAvgRate W W_hat R}

/-- Definitional unfolding of `operationalMismatchedAvgCapacity`. -/
lemma operationalMismatchedAvgCapacity_def (W W_hat : DiscreteChannel X Y) :
    operationalMismatchedAvgCapacity W W_hat =
      sSup {R : ℝ | IsMismatchedAchievableAvgRate W W_hat R} := by rfl

/-- Every rate achievable under mismatched ML maximum block error is achievable under unrestricted
maximum block error. -/
theorem IsMismatchedAchievableMaxRate.isAchievableMaxRate {W W_hat : DiscreteChannel X Y}
    {R : ℝ} (h : IsMismatchedAchievableMaxRate W W_hat R) : IsAchievableMaxRate W R := by
  obtain ⟨hR0, M, C, _, hM, herr⟩ := h; exact ⟨hR0, M, C, hM, herr⟩

/-- Every rate achievable under mismatched ML average block error is achievable under unrestricted
average block error. -/
theorem IsMismatchedAchievableAvgRate.isAchievableAvgRate {W W_hat : DiscreteChannel X Y}
    {R : ℝ} (h : IsMismatchedAchievableAvgRate W W_hat R) : IsAchievableAvgRate W R := by
  obtain ⟨hR0, M, C, _, hM, herr⟩ := h; exact ⟨hR0, M, C, hM, herr⟩

/-- Every rate achievable under mismatched ML maximum block error is achievable under mismatched
ML average block error. -/
theorem IsMismatchedAchievableMaxRate.isMismatchedAchievableAvgRate
    {W W_hat : DiscreteChannel X Y} {R : ℝ} (h : IsMismatchedAchievableMaxRate W W_hat R) :
    IsMismatchedAchievableAvgRate W W_hat R := by
  obtain ⟨hR0, M, C, hML, hM, herr⟩ := h
  refine ⟨hR0, M, C, hML, hM, squeeze_zero'
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ avgBlockError_nonneg W (C n) (hM n hn).1)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ avgBlockError_le_maxBlockError W (C n) (hM n hn).1)
    herr⟩

/-- Zero rate `R = 0` is achievable under mismatched ML maximum block error on a nonempty input
alphabet `X`. -/
theorem isMismatchedAchievableMaxRate_zero [Nonempty X] (W W_hat : DiscreteChannel X Y) :
    IsMismatchedAchievableMaxRate W W_hat 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let C : ∀ n, ChannelBlockCode X Y n 1 := fun n ↦ { encoder := fun _ _ ↦ x₀, decoder := fun _ ↦ 0 }
  refine ⟨le_rfl, fun _ ↦ 1, C, fun n _ m ↦ ?_, fun n _ ↦ ⟨le_rfl, by simp⟩, ?_⟩
  · rw [Subsingleton.elim (α := Fin 1) m 0]
  · have herr0 : ∀ n, maxBlockError W (C n) = 0 := fun n ↦ le_antisymm
      ((maxBlockError_le_iff W (C n) Nat.one_pos).mpr fun m ↦ by
        rw [codeWordError_def, Finset.sum_eq_zero fun y _ ↦ by
          simp [Subsingleton.elim (α := Fin 1) _ m]])
      (maxBlockError_nonneg W (C n) Nat.one_pos)
    simp_rw [herr0]; exact tendsto_const_nhds

/-- Zero rate `R = 0` is achievable under mismatched ML average block error on a nonempty input
alphabet `X`. -/
theorem isMismatchedAchievableAvgRate_zero [Nonempty X] (W W_hat : DiscreteChannel X Y) :
    IsMismatchedAchievableAvgRate W W_hat 0 :=
  (isMismatchedAchievableMaxRate_zero W W_hat).isMismatchedAchievableAvgRate

/-- `operationalMismatchedMaxCapacity W W_hat ≤ operationalMaxCapacity W` on a finite nonempty input
alphabet `X`. -/
theorem operationalMismatchedMaxCapacity_le_operationalMaxCapacity [Finite X] [Nonempty X]
    (W W_hat : DiscreteChannel X Y) :
    operationalMismatchedMaxCapacity W W_hat ≤ operationalMaxCapacity W :=
  csSup_le_csSup (bddAbove_isAchievableMaxRate W) ⟨0, isMismatchedAchievableMaxRate_zero W W_hat⟩
    fun _ hR ↦ hR.isAchievableMaxRate

/-- `0 ≤ operationalMismatchedMaxCapacity W W_hat` on a finite nonempty input alphabet `X`. -/
theorem operationalMismatchedMaxCapacity_nonneg [Finite X] [Nonempty X]
    (W W_hat : DiscreteChannel X Y) : 0 ≤ operationalMismatchedMaxCapacity W W_hat :=
  le_csSup ((bddAbove_isAchievableMaxRate W).mono fun _ h ↦ h.isAchievableMaxRate)
    (isMismatchedAchievableMaxRate_zero W W_hat)

/-- `0 ≤ operationalMismatchedAvgCapacity W W_hat` on a finite nonempty input alphabet `X`. -/
theorem operationalMismatchedAvgCapacity_nonneg [Finite X] [Nonempty X]
    (W W_hat : DiscreteChannel X Y) : 0 ≤ operationalMismatchedAvgCapacity W W_hat :=
  le_csSup ((bddAbove_isAchievableAvgRate W).mono fun _ h ↦ h.isAchievableAvgRate)
    (isMismatchedAchievableAvgRate_zero W W_hat)

/-- `operationalMismatchedMaxCapacity W W_hat ≤ operationalMismatchedAvgCapacity W W_hat`. -/
theorem operationalMismatchedMaxCapacity_le_operationalMismatchedAvgCapacity [Finite X] [Nonempty X]
    (W W_hat : DiscreteChannel X Y) :
    operationalMismatchedMaxCapacity W W_hat ≤ operationalMismatchedAvgCapacity W W_hat :=
  csSup_le_csSup ((bddAbove_isAchievableAvgRate W).mono fun _ h ↦ h.isAchievableAvgRate)
    ⟨0, isMismatchedAchievableMaxRate_zero W W_hat⟩ fun _ hR ↦ hR.isMismatchedAchievableAvgRate

/-- `operationalMismatchedAvgCapacity W W_hat ≤ operationalAvgCapacity W`. -/
theorem operationalMismatchedAvgCapacity_le_operationalAvgCapacity [Finite X] [Nonempty X]
    (W W_hat : DiscreteChannel X Y) :
    operationalMismatchedAvgCapacity W W_hat ≤ operationalAvgCapacity W :=
  csSup_le_csSup (bddAbove_isAchievableAvgRate W) ⟨0, isMismatchedAchievableAvgRate_zero W W_hat⟩
    fun _ hR ↦ hR.isAchievableAvgRate

end AchievableMismatchedRates
end MismatchedMLCodes

/-! ### Mismatched Chebyshev concentration, random coding, expurgation, and coding theorems -/

section MismatchedCodingTheorem

variable {X Y : Type*}

private def prodPiEquiv (n : ℕ) (A B : Type*) : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
  { toFun := fun z i ↦ (z.1 i, z.2 i), invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι) (a : α)
    (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
      invFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.val = rest k := by simp [eqv, k.property]
  change (μ (eqv (a, rest) k.val)).toReal = (μ (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) (g : α → ℝ) (i : Fin n) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, piSplit_toReal μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum, pmf_sum_toReal_eq_one (PMF.pi fun _ : {k : Fin n // k ≠ i} ↦ μ),
    mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {M : ℕ} (μ : PMF α) {m m' : Fin M}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  let j₀ : {j : Fin M // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin M // j ≠ m} → α),
      (PMF.pi (fun _ : Fin M ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m)
          (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal μ m a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : Fin M // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : Fin M // j ≠ m} → α,
      (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) (eqv2 (b, rest2))).toReal * G a (eqv2 (b, rest2) j₀) =
          ((μ b).toReal * G a b) * (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal μ j₀ b rest2]; ring
    simp_rw [hs2, ← Finset.mul_sum,
      pmf_sum_toReal_eq_one (PMF.pi fun _ : {k // k ≠ j₀} ↦ μ), mul_one]
  rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
  have hexp : ∀ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j)) :=
    fun w ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]
  have houter : ∀ i : Fin n,
      (∑ w : Fin n → α, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
        ∑ a : α, (μ a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
          if j = i then ∑ a : α, (μ a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, ← sq]; exact sum_pi_eval_mul n μ (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]; rw [sum_pi_pair_mul μ hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (μ a).toReal * (μ b).toReal * (g a * g b)) =
            ((μ a).toReal * g a) * ∑ b : α, (μ b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, zero_mul]
    simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma pos_of_prod_pos_fin {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

private lemma exists_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos := ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, pmf_sum_toReal_eq_one μ, one_mul] at hstrict; linarith

/-- Single-letter mismatched information-density variance under the true joint law `p ⋉ W`. -/
def mismatchedInfoVariance [Fintype X] [Fintype Y] (p : PMF X)
    (W W_hat : DiscreteChannel X Y) : ℝ :=
  ∑ z : X × Y, (channelJointPMF p W z).toReal *
    (channelInfoDensity p W_hat z - mismatchedMutualInfo p W W_hat) ^ 2

/-- Definitional unfolding of `mismatchedInfoVariance`. -/
lemma mismatchedInfoVariance_def [Fintype X] [Fintype Y] (p : PMF X)
    (W W_hat : DiscreteChannel X Y) :
    mismatchedInfoVariance p W W_hat = ∑ z : X × Y, (channelJointPMF p W z).toReal *
      (channelInfoDensity p W_hat z - mismatchedMutualInfo p W W_hat) ^ 2 := by rfl

/-- Nonnegativity of `mismatchedInfoVariance`. -/
theorem mismatchedInfoVariance_nonneg [Fintype X] [Fintype Y] (p : PMF X)
    (W W_hat : DiscreteChannel X Y) : 0 ≤ mismatchedInfoVariance p W W_hat :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Single-letter expectation of `channelInfoDensity p W_hat` under `p ⋉ W` equals
`mismatchedMutualInfo p W W_hat`. -/
theorem sum_channelJointPMF_mul_mismatchedInfoDensity [Fintype X] [Fintype Y] (p : PMF X)
    (W W_hat : DiscreteChannel X Y) :
    (∑ z : X × Y, (channelJointPMF p W z).toReal * channelInfoDensity p W_hat z) =
      mismatchedMutualInfo p W W_hat := by
  rw [Fintype.sum_prod_type, mismatchedMutualInfo_def]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [channelJointPMF_apply, ENNReal.toReal_mul, channelInfoDensity_def]

/-- Block expectation of `blockInfoDensity n p W_hat` under `(p^⊗n) ⋉ W^n`. -/
theorem sum_channelJointPMF_pi_mul_mismatchedBlockInfoDensity [Fintype X] [Fintype Y] (n : ℕ)
    (p : PMF X) (W W_hat : DiscreteChannel X Y) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal *
        blockInfoDensity n p W_hat z.1 z.2) =
      (n : ℝ) * mismatchedMutualInfo p W W_hat := by
  rw [← (prodPiEquiv n X Y).symm.sum_comp]
  have hcongr : ∀ w : Fin n → X × Y,
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W)
          ((prodPiEquiv n X Y).symm w)).toReal *
        blockInfoDensity n p W_hat ((prodPiEquiv n X Y).symm w).1
          ((prodPiEquiv n X Y).symm w).2 =
      ∑ i : Fin n, (PMF.pi (fun _ : Fin n ↦ channelJointPMF p W) w).toReal *
        channelInfoDensity p W_hat (w i) := fun w ↦ by
    dsimp only [prodPiEquiv]
    rw [channelJointPMF_pi_dmcExtend_apply, blockInfoDensity_def, Finset.mul_sum]; rfl
  simp_rw [hcongr]; rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦
    (sum_pi_eval_mul n (channelJointPMF p W) (channelInfoDensity p W_hat) i).trans
      (sum_channelJointPMF_mul_mismatchedInfoDensity p W W_hat)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Block variance of `blockInfoDensity n p W_hat` under `(p^⊗n) ⋉ W^n`. -/
theorem sum_channelJointPMF_pi_mul_mismatchedBlockInfoDensity_sub_sq [Fintype X] [Fintype Y]
    (n : ℕ) (p : PMF X) (W W_hat : DiscreteChannel X Y) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal *
        (blockInfoDensity n p W_hat z.1 z.2 - (n : ℝ) * mismatchedMutualInfo p W W_hat) ^ 2) =
      (n : ℝ) * mismatchedInfoVariance p W W_hat := by
  let g : X × Y → ℝ := fun z ↦ channelInfoDensity p W_hat z - mismatchedMutualInfo p W W_hat
  have hg_mean : ∑ z : X × Y, (channelJointPMF p W z).toReal * g z = 0 := by
    dsimp [g]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_channelJointPMF_mul_mismatchedInfoDensity, pmf_sum_toReal_eq_one (channelJointPMF p W),
      one_mul, sub_self]
  rw [← (prodPiEquiv n X Y).symm.sum_comp]
  have hcongr : ∀ w : Fin n → X × Y,
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W)
          ((prodPiEquiv n X Y).symm w)).toReal *
        (blockInfoDensity n p W_hat ((prodPiEquiv n X Y).symm w).1
          ((prodPiEquiv n X Y).symm w).2 - (n : ℝ) * mismatchedMutualInfo p W W_hat) ^ 2 =
      (PMF.pi (fun _ : Fin n ↦ channelJointPMF p W) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 :=
    fun w ↦ by
      dsimp only [prodPiEquiv, g]; rw [channelJointPMF_pi_dmcExtend_apply, blockInfoDensity_def]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; rfl
  simp_rw [hcongr]
  rw [sum_pi_centered_sq n (channelJointPMF p W) hg_mean, mismatchedInfoVariance_def]

/-- **Chebyshev tail bound on the mismatched threshold typical set**. -/
theorem mismatchedThresholdSet_compl_prob_le_chebyshev [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    (p : PMF X) (W W_hat : DiscreteChannel X Y) {δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n p W_hat ((n : ℝ) * (mismatchedMutualInfo p W W_hat - δ)))ᶜ.indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal) z) ≤
      mismatchedInfoVariance p W W_hat / ((n : ℝ) * δ ^ 2) := by
  set τ : ℝ := (n : ℝ) * (mismatchedMutualInfo p W W_hat - δ)
  set J : PMF ((Fin n → X) × (Fin n → Y)) :=
    channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ
  have hpoint : ∀ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n p W_hat τ)ᶜ.indicator (fun z ↦ (J z).toReal) z * ((n : ℝ) * δ) ^ 2 ≤
        (J z).toReal *
          (blockInfoDensity n p W_hat z.1 z.2 - (n : ℝ) * mismatchedMutualInfo p W W_hat) ^ 2 :=
    fun ⟨x, y⟩ ↦ by
      by_cases hmem : (x, y) ∈ (channelThresholdSet n p W_hat τ)ᶜ
      · rw [Set.indicator_of_mem hmem]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := J (x, y))) with hJ0 | hJ_pos
        · simp [← hJ0]
        · have hprod : 0 < (∏ j : Fin n, (p (x j)).toReal) *
              (∏ j : Fin n, (W (x j) (y j)).toReal) := by
            simpa [J, channelJointPMF_apply, PMF.pi_apply, dmcExtend_apply,
              ENNReal.toReal_mul, ENNReal.toReal_prod] using hJ_pos
          have hp_pos := pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_left hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hw_pos := pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_right hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hwh_pos : ∀ i : Fin n, 0 < (W_hat (x i) (y i)).toReal := fun i ↦
            ENNReal.toReal_pos
              (hsupp (x i) (y i) fun h0 ↦ (hw_pos i).ne' (by rw [h0]; simp))
              ((W_hat (x i)).apply_ne_top (y i))
          have hq_pos : ∀ i : Fin n, 0 < (channelOutputPMF p W_hat (y i)).toReal := fun i ↦
            outputPMF_toReal_pos_of_joint_ne_zero p W_hat
              (fun h0 ↦ (hp_pos i).ne' (by rw [h0]; simp))
              (fun h0 ↦ (hwh_pos i).ne' (by rw [h0]; simp))
          have hqn_pos : 0 < (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W_hat) y).toReal := by
            rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hq_pos i
          have hwhn_pos : 0 < (dmcExtend n W_hat x y).toReal := by
            rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
            exact Finset.prod_pos fun i _ ↦ hwh_pos i
          have hratio_le : (dmcExtend n W_hat x y).toReal /
              (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W_hat) y).toReal ≤ (2 : ℝ) ^ τ :=
            (div_le_iff₀ hqn_pos).mpr (by simpa [mem_channelThresholdSet_iff] using hmem)
          have hbid_eq : blockInfoDensity n p W_hat x y =
              Real.logb 2 ((dmcExtend n W_hat x y).toReal /
                (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W_hat) y).toReal) := by
            rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod,
              ENNReal.toReal_prod, ← Finset.prod_div_distrib, Real.logb,
              Real.log_prod fun i _ ↦ (div_pos (hwh_pos i) (hq_pos i)).ne', Finset.sum_div,
              blockInfoDensity_def]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [channelInfoDensity_def, Real.logb]
          have hbid_le : blockInfoDensity n p W_hat x y ≤ τ := by
            rw [hbid_eq, Real.logb]
            have hlog := Real.log_le_log (div_pos hwhn_pos hqn_pos) hratio_le
            rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
            exact (div_le_iff₀ log_two_pos).mpr (by linarith)
          have hdiff : (n : ℝ) * δ ≤
              -(blockInfoDensity n p W_hat x y - (n : ℝ) * mismatchedMutualInfo p W W_hat) := by
            dsimp [τ] at hbid_le; linarith
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hnδ_pos.le hdiff])
            hJ_pos.le
      · rw [Set.indicator_of_notMem hmem, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun z _ ↦ hpoint z).trans_eq
    (sum_channelJointPMF_pi_mul_mismatchedBlockInfoDensity_sub_sq n p W W_hat)
  rw [← Finset.sum_mul] at hsum; rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]; nlinarith

/-- **Change-of-measure false-alarm bound for mismatched ML decoding**. -/
theorem mismatchedThresholdSet_falseAlarm_prob_le [Fintype X] [Fintype Y] (n : ℕ) (p : PMF X)
    (W W_hat : DiscreteChannel X Y) (τ : ℝ) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n p W_hat τ).indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal *
          ∑ x' : Fin n → X,
            if (dmcExtend n W_hat z.1 z.2).toReal ≤ (dmcExtend n W_hat x' z.2).toReal
            then (PMF.pi (fun _ : Fin n ↦ p) x').toReal else 0) z) ≤
      (2 : ℝ) ^ (-τ) := by
  set pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ p
  set q_hatₙ : PMF (Fin n → Y) := PMF.pi fun _ : Fin n ↦ channelOutputPMF p W_hat
  set Jₙ : PMF ((Fin n → X) × (Fin n → Y)) := channelJointPMF pₙ (dmcExtend n W)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ τ := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) τ
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-τ) := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-τ)
  have hpoint : ∀ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n p W_hat τ).indicator
        (fun z ↦ (Jₙ z).toReal *
          ∑ x' : Fin n → X,
            if (dmcExtend n W_hat z.1 z.2).toReal ≤ (dmcExtend n W_hat x' z.2).toReal
            then (pₙ x').toReal else 0) z ≤
        (2 : ℝ) ^ (-τ) * (Jₙ z).toReal := fun ⟨x, y⟩ ↦ by
    by_cases hmem : (x, y) ∈ channelThresholdSet n p W_hat τ
    · rw [Set.indicator_of_mem hmem]
      have hlt : (2 : ℝ) ^ τ * (q_hatₙ y).toReal < (dmcExtend n W_hat x y).toReal :=
        (mem_channelThresholdSet_iff).mp hmem
      have hwh_pos : 0 < (dmcExtend n W_hat x y).toReal :=
        lt_of_le_of_lt (mul_nonneg h2_pos.le ENNReal.toReal_nonneg) hlt
      have hinner : (∑ x' : Fin n → X,
          if (dmcExtend n W_hat x y).toReal ≤ (dmcExtend n W_hat x' y).toReal
          then (pₙ x').toReal else 0) ≤ (2 : ℝ) ^ (-τ) := by
        calc (∑ x' : Fin n → X,
              if (dmcExtend n W_hat x y).toReal ≤ (dmcExtend n W_hat x' y).toReal
              then (pₙ x').toReal else 0)
            ≤ ∑ x' : Fin n → X,
                (pₙ x').toReal * ((dmcExtend n W_hat x' y).toReal /
                  (dmcExtend n W_hat x y).toReal) := by
              refine Finset.sum_le_sum fun x' _ ↦ ?_
              split_ifs with hle
              · exact le_mul_of_one_le_right ENNReal.toReal_nonneg ((one_le_div hwh_pos).mpr hle)
              · exact mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg hwh_pos.le)
          _ = (∑ x' : Fin n → X, (pₙ x').toReal * (dmcExtend n W_hat x' y).toReal) /
                (dmcExtend n W_hat x y).toReal := by
              simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
          _ = (q_hatₙ y).toReal / (dmcExtend n W_hat x y).toReal := by
              rw [← toReal_channelOutputPMF_apply, channelOutputPMF_pi_dmcExtend]
          _ ≤ (2 : ℝ) ^ (-τ) := by
              rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ hwh_pos,
                inv_mul_eq_div, le_div_iff₀' h2_pos]; linarith
      rw [mul_comm ((2 : ℝ) ^ (-τ)) (Jₙ (x, y)).toReal]
      exact mul_le_mul_of_nonneg_left hinner ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem hmem]; exact mul_nonneg h2nn ENNReal.toReal_nonneg
  calc ∑ z : (Fin n → X) × (Fin n → Y),
        (channelThresholdSet n p W_hat τ).indicator
          (fun z ↦ (Jₙ z).toReal *
            ∑ x' : Fin n → X,
              if (dmcExtend n W_hat z.1 z.2).toReal ≤ (dmcExtend n W_hat x' z.2).toReal
              then (pₙ x').toReal else 0) z
      ≤ ∑ z : (Fin n → X) × (Fin n → Y), (2 : ℝ) ^ (-τ) * (Jₙ z).toReal :=
        Finset.sum_le_sum fun z _ ↦ hpoint z
    _ = (2 : ℝ) ^ (-τ) := by rw [← Finset.mul_sum, pmf_sum_toReal_eq_one Jₙ, mul_one]

/-- **Non-asymptotic random-coding bound for mismatched maximum-likelihood decoding**. -/
theorem exists_mismatchedML_blockCode_avgBlockError_le [Fintype X] [Fintype Y] (n : ℕ) {M : ℕ}
    (hM : 1 ≤ M) (p : PMF X) (W W_hat : DiscreteChannel X Y) (τ : ℝ) :
    ∃ C : ChannelBlockCode X Y n M,
      IsMismatchedMLDecoder W_hat C ∧
        avgBlockError W C ≤
          (∑ z : (Fin n → X) × (Fin n → Y),
            (channelThresholdSet n p W_hat τ)ᶜ.indicator
              (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal) z) +
            (M : ℝ) * (2 : ℝ) ^ (-τ) := by
  classical
  have hM_pos : 0 < M := hM
  set pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ p
  set codePMF : PMF (Fin M → (Fin n → X)) := PMF.pi fun _ : Fin M ↦ pₙ
  set A := channelThresholdSet n p W_hat τ
  let miss : (Fin n → X) → (Fin n → Y) → ℝ := fun x y ↦ if (x, y) ∈ A then 0 else 1
  let hit : (Fin n → X) → (Fin n → X) → (Fin n → Y) → ℝ := fun x x' y ↦
    if (x, y) ∈ A ∧ (dmcExtend n W_hat x y).toReal ≤ (dmcExtend n W_hat x' y).toReal then 1 else 0
  set Pmiss : ℝ := ∑ z : (Fin n → X) × (Fin n → Y),
    Aᶜ.indicator (fun z ↦ (channelJointPMF pₙ (dmcExtend n W) z).toReal) z
  let C_c : (Fin M → (Fin n → X)) → ChannelBlockCode X Y n M := fun c ↦
    { encoder := c, decoder := mismatchedMLDecoder W_hat hM_pos c }
  have hmiss_nn : ∀ x y, 0 ≤ miss x y := fun x y ↦ by dsimp only [miss]; split_ifs <;> norm_num
  have hhit_nn : ∀ x x' y, 0 ≤ hit x x' y := fun x x' y ↦ by
    dsimp only [hit]; split_ifs <;> norm_num
  have hdec_union : ∀ c m y, (if (C_c c).decoder y ≠ m then (1 : ℝ) else 0) ≤
      miss (c m) y + ∑ m' ∈ Finset.univ.erase m, hit (c m) (c m') y := fun c m y ↦ by
    by_cases herr : (C_c c).decoder y = m
    · simp only [herr, ne_eq, not_true_eq_false, ↓reduceIte]
      exact add_nonneg (hmiss_nn _ _) (Finset.sum_nonneg fun _ _ ↦ hhit_nn _ _ _)
    · simp only [herr, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hmem : (c m, y) ∈ A
      · have hml : (dmcExtend n W_hat (c m) y).toReal ≤
            (dmcExtend n W_hat (c ((C_c c).decoder y)) y).toReal :=
          ENNReal.toReal_mono ((dmcExtend n W_hat (c ((C_c c).decoder y))).apply_ne_top y)
            (isMismatchedMLDecoder_mismatchedMLDecoder W_hat hM_pos c y m)
        have h1 : (1 : ℝ) = hit (c m) (c ((C_c c).decoder y)) y := by
          simp only [hit, hmem, hml, and_self, ↓reduceIte]
        have hsum1 : (1 : ℝ) ≤ ∑ m' ∈ Finset.univ.erase m, hit (c m) (c m') y := h1.trans_le
          (Finset.single_le_sum (fun m' _ ↦ hhit_nn (c m) (c m') y)
            (Finset.mem_erase.mpr ⟨herr, Finset.mem_univ _⟩))
        linarith [hmiss_nn (c m) y]
      · have h1 : miss (c m) y = 1 := by simp only [miss, hmem, ↓reduceIte]
        linarith [Finset.sum_nonneg (s := Finset.univ.erase m) fun m' _ ↦ hhit_nn (c m) (c m') y]
  have hcode_exp : ∀ m, (∑ c, (codePMF c).toReal * codeWordError W (C_c c) m) ≤
      Pmiss + (M : ℝ) * (2 : ℝ) ^ (-τ) := fun m ↦ by
    have hexp_le : (∑ c, (codePMF c).toReal * codeWordError W (C_c c) m) ≤
        (∑ c, (codePMF c).toReal * ∑ y, (dmcExtend n W (c m) y).toReal * miss (c m) y) +
        ∑ m' ∈ Finset.univ.erase m, ∑ c, (codePMF c).toReal *
          ∑ y, (dmcExtend n W (c m) y).toReal * hit (c m) (c m') y := by
      have hpt : ∀ c, codeWordError W (C_c c) m ≤
          (∑ y, (dmcExtend n W (c m) y).toReal * miss (c m) y) +
            ∑ m' ∈ Finset.univ.erase m,
              ∑ y, (dmcExtend n W (c m) y).toReal * hit (c m) (c m') y := fun c ↦ by
        rw [codeWordError_def]
        calc (∑ y, if (C_c c).decoder y ≠ m then (dmcExtend n W (c m) y).toReal else 0)
            ≤ ∑ y, (dmcExtend n W (c m) y).toReal *
                (miss (c m) y + ∑ m' ∈ Finset.univ.erase m, hit (c m) (c m') y) :=
              Finset.sum_le_sum fun y _ ↦ by
                have hmul := mul_le_mul_of_nonneg_left (hdec_union c m y)
                  (ENNReal.toReal_nonneg (a := dmcExtend n W (c m) y))
                split_ifs at hmul ⊢ <;> linarith
          _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
      exact (Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hpt c) ENNReal.toReal_nonneg).trans_eq
        (by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1; rw [Finset.sum_comm])
    have hterm1 : (∑ c, (codePMF c).toReal *
        ∑ y, (dmcExtend n W (c m) y).toReal * miss (c m) y) = Pmiss := by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pₙ) from rfl, sum_pi_eval_mul M pₙ
        (fun x ↦ ∑ y, (dmcExtend n W x y).toReal * miss x y) m]
      dsimp [Pmiss, miss]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h : (x, y) ∈ A <;> simp [h, channelJointPMF_apply, ENNReal.toReal_mul]
    have hsum2 : (∑ m' ∈ Finset.univ.erase m, ∑ c, (codePMF c).toReal *
        ∑ y, (dmcExtend n W (c m) y).toReal * hit (c m) (c m') y) ≤
        (M : ℝ) * (2 : ℝ) ^ (-τ) := by
      have hterm2 : ∀ m' ∈ Finset.univ.erase m, (∑ c, (codePMF c).toReal *
          ∑ y, (dmcExtend n W (c m) y).toReal * hit (c m) (c m') y) ≤ (2 : ℝ) ^ (-τ) :=
        fun m' hm' ↦ by
          rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pₙ) from rfl,
            sum_pi_pair_mul pₙ (Finset.mem_erase.mp hm').1 (fun xm xm' ↦
              ∑ y, (dmcExtend n W xm y).toReal * hit xm xm' y)]
          have hpair_eq : (∑ xm, ∑ xm', (pₙ xm).toReal * (pₙ xm').toReal *
                ∑ y, (dmcExtend n W xm y).toReal * hit xm xm' y) =
              ∑ z, A.indicator (fun z ↦ (channelJointPMF pₙ (dmcExtend n W) z).toReal *
                ∑ x' : Fin n → X,
                  if (dmcExtend n W_hat z.1 z.2).toReal ≤ (dmcExtend n W_hat x' z.2).toReal
                  then (pₙ x').toReal else 0) z := by
            rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun xm _ ↦ ?_
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hA : (xm, y) ∈ A
            · simp only [hA, Set.indicator_of_mem, channelJointPMF_apply, ENNReal.toReal_mul]
              refine Finset.sum_congr rfl fun xm' _ ↦ ?_
              by_cases hle : (dmcExtend n W_hat xm y).toReal ≤ (dmcExtend n W_hat xm' y).toReal
              · simp only [hit, hA, hle, and_self, ↓reduceIte]; ring
              · simp only [hit, hA, hle, and_false, ↓reduceIte, mul_zero]
            · simp only [hit, hA, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero,
                Set.indicator_of_notMem, not_false_eq_true]
          rw [hpair_eq]; exact mismatchedThresholdSet_falseAlarm_prob_le n p W W_hat τ
      exact (Finset.sum_le_sum fun m' hm' ↦ hterm2 m' hm').trans <|
        (by simp : _ ≤ ((Finset.univ.erase m).card : ℝ) * (2 : ℝ) ^ (-τ)).trans <|
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast
              (Finset.card_le_univ (Finset.univ.erase m)).trans_eq (Fintype.card_fin M))
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-τ))
    linarith
  have havg_exp : (∑ c, (codePMF c).toReal * avgBlockError W (C_c c)) ≤
      Pmiss + (M : ℝ) * (2 : ℝ) ^ (-τ) := by
    have hc : ∀ c, (codePMF c).toReal * avgBlockError W (C_c c) =
        (∑ m, (codePMF c).toReal * codeWordError W (C_c c) m) / (M : ℝ) := fun c ↦ by
      rw [avgBlockError_def, ← mul_div_assoc, Finset.mul_sum]
    simp_rw [hc, ← Finset.sum_div]; rw [Finset.sum_comm, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
    refine (Finset.sum_le_sum fun m _ ↦ hcode_exp m).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨c₀, hc₀⟩ := exists_le_of_pmf_expectation_le codePMF havg_exp
  exact ⟨C_c c₀, isMismatchedMLDecoder_mismatchedMLDecoder W_hat hM_pos c₀, hc₀⟩

/-- **Markov half-codebook expurgation preserving mismatched ML decoding**. -/
theorem exists_expurgated_mismatchedML_code_maxBlockError_le [Fintype Y]
    (W W_hat : DiscreteChannel X Y) (n : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (C : ChannelBlockCode X Y n (2 * M)) (hML : IsMismatchedMLDecoder W_hat C) :
    ∃ C' : ChannelBlockCode X Y n M,
      IsMismatchedMLDecoder W_hat C' ∧ maxBlockError W C' ≤ 2 * avgBlockError W C := by
  classical
  have hM_pos : 0 < M := hM; have h2M_pos : 0 < 2 * M := by omega
  let G : Finset (Fin (2 * M)) :=
    Finset.univ.filter fun m ↦ codeWordError W C m ≤ 2 * avgBlockError W C
  have hG_card : M ≤ G.card := by
    by_contra hlt; push Not at hlt
    let B : Finset (Fin (2 * M)) :=
      Finset.univ.filter fun m ↦ ¬ codeWordError W C m ≤ 2 * avgBlockError W C
    have hpart : G.card + B.card = 2 * M := by
      simpa [G, B, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
        (p := fun m : Fin (2 * M) ↦ codeWordError W C m ≤ 2 * avgBlockError W C) (s := Finset.univ)
    have hB_gt : M < B.card := by omega
    have hsum_gt : (B.card : ℝ) * (2 * avgBlockError W C) < ∑ m ∈ B, codeWordError W C m := by
      rw [show (B.card : ℝ) * (2 * avgBlockError W C) = ∑ _m ∈ B, 2 * avgBlockError W C by simp]
      exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun m hm ↦
        not_le.mp (Finset.mem_filter.mp hm).2
    have hsum_le : (∑ m ∈ B, codeWordError W C m) ≤ (2 * M : ℝ) * avgBlockError W C :=
      (Finset.sum_le_univ_sum_of_nonneg fun m ↦ codeWordError_nonneg W C m).trans_eq <| by
        rw [avgBlockError_def, Nat.cast_mul, Nat.cast_ofNat,
          mul_div_cancel₀ _ (by positivity : (2 * (M : ℝ)) ≠ 0)]
    nlinarith [avgBlockError_nonneg W C h2M_pos, (show (M : ℝ) ≤ B.card by exact_mod_cast hB_gt.le)]
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hG_card
  let ι : Fin M ↪o Fin (2 * M) := S.orderEmbOfFin hScard
  let enc' : Fin M → (Fin n → X) := fun k ↦ C.encoder (ι k)
  let C' : ChannelBlockCode X Y n M :=
    { encoder := enc'
      decoder := fun y ↦
        if h : ∃ k : Fin M, ι k = C.decoder y then h.choose
        else mismatchedMLDecoder W_hat hM_pos enc' y }
  have hML' : IsMismatchedMLDecoder W_hat C' := fun y k' ↦ by
    dsimp only [C']
    split_ifs with h
    · rw [show enc' h.choose = C.encoder (C.decoder y) from congrArg C.encoder h.choose_spec]
      exact hML y (ι k')
    · exact isMismatchedMLDecoder_mismatchedMLDecoder W_hat hM_pos enc' y k'
  refine ⟨C', hML', (maxBlockError_le_iff W C' hM_pos).mpr fun k ↦ ?_⟩
  refine (?_ : codeWordError W C' k ≤ codeWordError W C (ι k)).trans
    ((Finset.mem_filter.mp (hSG (S.orderEmbOfFin_mem hScard k))).2)
  rw [codeWordError_def, codeWordError_def]; refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with h1 h2
  · rfl
  · exfalso; have hex : ∃ k' : Fin M, ι k' = C.decoder y := ⟨k, (not_not.mp h2).symm⟩
    exact h1 ((dite_eq_left hex).trans (ι.injective (hex.choose_spec.trans (not_not.mp h2))))
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- **Mismatched channel coding theorem (general input law)**: for any input distribution
`p : PMF X` and channels `W, W_hat : DiscreteChannel X Y` with `∀ x y, W x y ≠ 0 → W_hat x y ≠ 0`,
every rate `0 ≤ R < mismatchedMutualInfo p W W_hat` is achievable under mismatched
maximum-likelihood decoding and maximum block error. -/
theorem isMismatchedAchievableMaxRate_of_lt_mismatchedMutualInfo_pmf [Fintype X] [Fintype Y]
    (p : PMF X) {W W_hat : DiscreteChannel X Y} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < mismatchedMutualInfo p W W_hat) (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    IsMismatchedAchievableMaxRate W W_hat R := by
  obtain ⟨x₀, _⟩ := p.support_nonempty
  set δ : ℝ := (mismatchedMutualInfo p W W_hat - R) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set γ : ℝ := mismatchedMutualInfo p W W_hat - δ
  have hγ_eq : γ = R + δ := by dsimp [γ, δ]; ring
  let M : ℕ → ℕ := fun n ↦ max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊
  have hM_ge1 : ∀ n, 1 ≤ M n := fun n ↦ le_max_left 1 _
  have hM_rate : ∀ n, 1 ≤ n → R ≤ Real.logb 2 (M n) / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow_le : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
    have hlogb_le : (n : ℝ) * R ≤ Real.logb 2 (M n) := by
      rw [Real.logb]; exact (le_div_iff₀ log_two_pos).mpr hlog_le
    exact (le_div_iff₀ hn_pos).mpr (by linarith)
  have hM_upper : ∀ n, (2 * M n : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * R) := fun n ↦ by
    have hpow_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR0)
    have hceil_lt : (⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hMn_le : (M n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
      dsimp [M]; rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
    linarith
  have hex_code : ∀ n : ℕ, ∃ C' : ChannelBlockCode X Y n (M n),
      IsMismatchedMLDecoder W_hat C' ∧
        (1 ≤ n → maxBlockError W C' ≤
          2 * (mismatchedInfoVariance p W W_hat / ((n : ℝ) * δ ^ 2) +
            4 * ((2 : ℝ) ^ (-δ)) ^ n)) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | _
    · have hM0 : M 0 = 1 := by simp [M]
      refine ⟨{ encoder := fun _ _ ↦ x₀, decoder := fun _ ↦ ⟨0, hM_ge1 0⟩ },
        fun _ m ↦ ?_, fun h ↦ by omega⟩
      have hsub : Subsingleton (Fin (M 0)) := hM0 ▸ inferInstance
      rw [Subsingleton.elim m ⟨0, hM_ge1 0⟩]
    · obtain ⟨C₀, hML₀, hC₀⟩ := exists_mismatchedML_blockCode_avgBlockError_le n
        (by linarith [hM_ge1 n] : 1 ≤ 2 * M n) p W W_hat ((n : ℝ) * γ)
      obtain ⟨C', hML', hC'⟩ :=
        exists_expurgated_mismatchedML_code_maxBlockError_le W W_hat n (hM_ge1 n) C₀ hML₀
      refine ⟨C', hML', fun hn1 ↦ ?_⟩
      have hcheb := mismatchedThresholdSet_compl_prob_le_chebyshev hn1 p W W_hat hδ hsupp
      have hexp_term : ((2 * M n : ℕ) : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * γ)) ≤
          4 * ((2 : ℝ) ^ (-δ)) ^ n := by
        have h1 : ((2 * M n : ℕ) : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * γ)) ≤
            (4 * (2 : ℝ) ^ ((n : ℝ) * R)) * (2 : ℝ) ^ (-((n : ℝ) * γ)) := by
          push_cast
          exact mul_le_mul_of_nonneg_right (hM_upper n)
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((n : ℝ) * γ)))
        refine h1.trans_eq ?_
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hγ_eq,
          show (n : ℝ) * R + -((n : ℝ) * (R + δ)) = (-δ) * (n : ℝ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      dsimp [γ] at hC₀; linarith
  choose C hML hC using hex_code
  refine ⟨hR0, M, C, hML, fun n hn ↦ ⟨hM_ge1 n, hM_rate n hn⟩, ?_⟩
  have hpow_lt1 : (2 : ℝ) ^ (-δ) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hδ)
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ mismatchedInfoVariance p W W_hat / ((n : ℝ) * δ ^ 2))
      Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (mismatchedInfoVariance p W W_hat / δ ^ 2) * (1 / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [one_div] using (tendsto_const_nhds
        (x := mismatchedInfoVariance p W W_hat / δ ^ 2)).mul tendsto_one_div_atTop_nhds_zero_nat
    exact hlim.congr fun n ↦ by rw [div_mul_div_comm, mul_one, mul_comm (δ ^ 2)]
  have ht2 : Filter.Tendsto (fun n : ℕ ↦ 4 * ((2 : ℝ) ^ (-δ)) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-δ)) hpow_lt1)
  refine squeeze_zero'
    (eventually_ge_atTop 1 |>.mono fun n _ ↦ maxBlockError_nonneg W (C n) (hM_ge1 n))
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ hC n hn)
    (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (ht1.add ht2))

/-- **Mismatched channel coding theorem (uniform input distribution)**. -/
theorem isMismatchedAchievableMaxRate_of_lt_mismatchedMutualInfo [Fintype X] [Nonempty X]
    [Fintype Y] {W W_hat : DiscreteChannel X Y} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < mismatchedMutualInfo (PMF.uniformFintype X) W W_hat)
    (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    IsMismatchedAchievableMaxRate W W_hat R :=
  isMismatchedAchievableMaxRate_of_lt_mismatchedMutualInfo_pmf
    (PMF.uniformFintype X) hR0 hR hsupp

/-- **Mismatched channel coding theorem (general input law, average error)**. -/
theorem isMismatchedAchievableAvgRate_of_lt_mismatchedMutualInfo_pmf [Fintype X] [Fintype Y]
    (p : PMF X) {W W_hat : DiscreteChannel X Y} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < mismatchedMutualInfo p W W_hat) (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    IsMismatchedAchievableAvgRate W W_hat R :=
  (isMismatchedAchievableMaxRate_of_lt_mismatchedMutualInfo_pmf p hR0 hR
    hsupp).isMismatchedAchievableAvgRate

/-- **Mismatched channel coding theorem (uniform input distribution, average error)**. -/
theorem isMismatchedAchievableAvgRate_of_lt_mismatchedMutualInfo [Fintype X] [Nonempty X]
    [Fintype Y] {W W_hat : DiscreteChannel X Y} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < mismatchedMutualInfo (PMF.uniformFintype X) W W_hat)
    (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    IsMismatchedAchievableAvgRate W W_hat R :=
  isMismatchedAchievableAvgRate_of_lt_mismatchedMutualInfo_pmf
    (PMF.uniformFintype X) hR0 hR hsupp

/-- Lower bound on operational maximum-error mismatched capacity via `mismatchedMutualInfo`. -/
theorem mismatchedMutualInfo_le_operationalMismatchedMaxCapacity [Fintype X] [Nonempty X]
    [Fintype Y] (p : PMF X) {W W_hat : DiscreteChannel X Y}
    (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    mismatchedMutualInfo p W W_hat ≤ operationalMismatchedMaxCapacity W W_hat := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases lt_or_ge r 0 with hr_neg | hr0
  · exact hr_neg.le.trans (operationalMismatchedMaxCapacity_nonneg W W_hat)
  · rw [operationalMismatchedMaxCapacity_def]
    exact le_csSup
      ((bddAbove_isAchievableMaxRate W).mono fun _ h ↦ h.isAchievableMaxRate)
      (isMismatchedAchievableMaxRate_of_lt_mismatchedMutualInfo_pmf p hr0 hr hsupp)

/-- Lower bound on operational average-error mismatched capacity via `mismatchedMutualInfo`. -/
theorem mismatchedMutualInfo_le_operationalMismatchedAvgCapacity [Fintype X] [Nonempty X]
    [Fintype Y] (p : PMF X) {W W_hat : DiscreteChannel X Y}
    (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    mismatchedMutualInfo p W W_hat ≤ operationalMismatchedAvgCapacity W W_hat :=
  (mismatchedMutualInfo_le_operationalMismatchedMaxCapacity p hsupp).trans
    (operationalMismatchedMaxCapacity_le_operationalMismatchedAvgCapacity W W_hat)

/-- Lower bound on operational maximum-error channel capacity via mismatched decoding. -/
theorem mismatchedMutualInfo_le_operationalMaxCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (p : PMF X) {W W_hat : DiscreteChannel X Y} (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    mismatchedMutualInfo p W W_hat ≤ operationalMaxCapacity W :=
  (mismatchedMutualInfo_le_operationalMismatchedMaxCapacity p hsupp).trans
    (operationalMismatchedMaxCapacity_le_operationalMaxCapacity W W_hat)

/-- Lower bound on operational average-error channel capacity via mismatched decoding. -/
theorem mismatchedMutualInfo_le_operationalAvgCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (p : PMF X) {W W_hat : DiscreteChannel X Y} (hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) :
    mismatchedMutualInfo p W W_hat ≤ operationalAvgCapacity W :=
  (mismatchedMutualInfo_le_operationalMismatchedAvgCapacity p hsupp).trans
    (operationalMismatchedAvgCapacity_le_operationalAvgCapacity W W_hat)

end MismatchedCodingTheorem

/-! ### Non-vacuity check on binary symmetric channels -/

section NonVacuity

example :
    ∃ (ε ε_hat : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hh0 : 0 ≤ ε_hat) (hh1 : ε_hat ≤ 1),
      let W := binarySymmetricChannel ε h0 h1
      let W_hat := binarySymmetricChannel ε_hat hh0 hh1
      (∀ x y, W x y ≠ 0 → W_hat x y ≠ 0) ∧
        0 < mismatchedMutualInfo (PMF.uniformFintype Bool) W W_hat ∧
        mismatchedMutualInfo (PMF.uniformFintype Bool) W W_hat < infoCapacity W ∧
        IsMismatchedAchievableMaxRate W W_hat (2 / 5) := by
  have h10_0 : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have h10_1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  have h5_0 : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have h5_1 : (1 / 5 : ℝ) ≤ 1 := by norm_num
  set W := binarySymmetricChannel (1 / 10) h10_0 h10_1
  set W_hat := binarySymmetricChannel (1 / 5) h5_0 h5_1
  have hsupp : ∀ x y, W x y ≠ 0 → W_hat x y ≠ 0 := fun x y _ hwh ↦ by
    have hto := congrArg ENNReal.toReal hwh
    rw [toReal_binarySymmetricChannel_apply] at hto
    simp only [ENNReal.toReal_zero] at hto
    split_ifs at hto <;> norm_num at hto
  have hq : ∀ y : Bool, (channelOutputPMF (PMF.uniformFintype Bool) W_hat y).toReal = 1 / 2 :=
    fun y ↦ by
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
      simp only [W_hat, toReal_binarySymmetricChannel_apply, PMF.uniformFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv]
      cases y <;> norm_num
  have hmis : mismatchedMutualInfo (PMF.uniformFintype Bool) W W_hat = 14 / 5 - Real.logb 2 5 := by
    rw [mismatchedMutualInfo_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [hq, W, W_hat, toReal_binarySymmetricChannel_apply, PMF.uniformFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv]
    have hl85 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_inv]; ring
    have hl25 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_inv]; ring
    norm_num [Real.logb, hl85, hl25]
    field_simp [log_two_pos.ne']; ring
  have hlogb5 : Real.logb 2 5 < 12 / 5 := by
    have hpow : Real.log ((5 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 12) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hpow
    rw [Real.logb, div_lt_iff₀ log_two_pos]; linarith
  refine ⟨1 / 10, 1 / 5, h10_0, h10_1, h5_0, h5_1, hsupp, ?_, ?_, ?_⟩
  · rw [hmis]; linarith
  · rw [hmis, infoCapacity_binarySymmetricChannel]
    have hpow : Real.log ((2 : ℝ) ^ 19) < Real.log ((3 : ℝ) ^ 12) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hpow
    have hq_ent : Real.qaryEntropyBase 2 (1 / 10) =
        1 + Real.logb 2 5 - (9 / 5 : ℝ) * Real.logb 2 3 := by
      rw [Real.qaryEntropyBase_eq_logb]
      simp only [Nat.cast_ofNat, Real.logb, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one,
        show 1 - (1 / 10 : ℝ) = 9 / 10 by norm_num]
      have hl10 : Real.log (1 / 10 : ℝ) = -(Real.log 2 + Real.log 5) := by
        rw [one_div, Real.log_inv, show (10 : ℝ) = 2 * 5 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
      have hl910 : Real.log (9 / 10 : ℝ) = 2 * Real.log 3 - (Real.log 2 + Real.log 5) := by
        rw [div_eq_mul_inv, Real.log_mul (by norm_num) (by norm_num),
          show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.log_inv,
          show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      rw [hl10, hl910]; field_simp [log_two_pos.ne']; ring
    have hlogb3 : 19 / 12 < Real.logb 2 3 := by
      rw [Real.logb, lt_div_iff₀ log_two_pos]; linarith
    rw [hq_ent]; linarith
  · exact isMismatchedAchievableMaxRate_of_lt_mismatchedMutualInfo (by norm_num)
      (by rw [hmis]; linarith) hsupp

end NonVacuity

end PaperLib.InformationTheory

end
