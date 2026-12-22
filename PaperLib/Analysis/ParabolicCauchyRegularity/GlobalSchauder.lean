/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate

import TauCeti.Analysis.PDE.Parabolic.Holder.Cutoff
import TauCeti.Analysis.PDE.Parabolic.Holder.Localization
import TauCeti.Analysis.PDE.Parabolic.Holder.Patching

/-!
# Horizon-Independent Unabsorbed Variable-Coefficient Parabolic Schauder Estimate

In `PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate`, freezing principal
coefficients and absorbing lower-order terms on bounded horizons `t₁ - t₀ ≤ T_max` yields a
constant `C` depending on `T_max` because the constant-coefficient Duhamel potential bound grows
linearly with slab duration. On arbitrary closed space-time slabs `ℝⁿ × [t₀, t₁]`
(`ℝⁿ = EuclideanSpace ℝ ι`), localizing around each center `(x₀, s₀)` by a parabolic cutoff of
radius `ρ = 1 / 3` and restricting to the length-`2` sub-slab
`[max t₀ (s₀ - 1), min t₁ (s₀ + 1)]` invokes the bounded-horizon Schauder estimate at fixed
`T_max = 2`; ball patching across `ℝⁿ × [t₀, t₁]` then absorbs the localization commutator and
eliminates `T_max` completely.

## Main declarations

* `exists_norm_le_euclideanParabolicOperatorL_add_norm_valueL_global` (in namespace
  `PaperLib.Analysis.ParabolicCauchyRegularity`) — horizon-independent unabsorbed
  variable-coefficient parabolic Schauder inequality on arbitrary nondegenerate closed slabs
  `[t₀, t₁]`.
-/

public section
noncomputable section

open Metric Set
open scoped BoundedContinuousFunction NNReal

namespace PaperLib.Analysis.ParabolicCauchyRegularity

open TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace

section SubSlabCutoffExtension

variable {α : ℝ≥0}

private lemma mem_sub_slab_of_time_sub_lt {E : Type*} {t₀ t₁ a₀ b₀ s₀ : ℝ}
    (hs_left : t₀ < a₀ → a₀ ≤ s₀ - 1) (hs_right : b₀ < t₁ → s₀ + 1 ≤ b₀)
    {p : slab (E := E) t₀ t₁} (hp : |(p : ParabolicSpaceTime E).time - s₀| < 1 / 4) :
    (p : ParabolicSpaceTime E) ∈ slab a₀ b₀ := by
  rw [mem_slab, mem_Icc]
  obtain ⟨hp_l, hp_u⟩ := mem_Icc.1 (mem_slab.1 p.property)
  obtain ⟨h_l, h_u⟩ := abs_lt.1 hp
  constructor
  · by_cases hlt : t₀ < a₀
    · linarith [hs_left hlt]
    · linarith
  · by_cases hlt : b₀ < t₁
    · linarith [hs_right hlt]
    · linarith

private lemma holderSpace_norm_le_of_eq_zero_off_sub_slab
    (hα : α ≤ 1) {E Y : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {t₀ t₁ a₀ b₀ s₀ : ℝ} (ha₀ : t₀ ≤ a₀) (hb₀ : b₀ ≤ t₁)
    (hs_left : t₀ < a₀ → a₀ ≤ s₀ - 1) (hs_right : b₀ < t₁ → s₀ + 1 ≤ b₀)
    (f : HolderSpace α (slab (E := E) t₀ t₁) Y)
    (hf_zero : ∀ p : slab (E := E) t₀ t₁,
      1 / 4 ≤ |(p : ParabolicSpaceTime E).time - s₀| → f p = 0) :
    ‖f‖ ≤ 5 * ‖HolderSpace.compLipschitzL _
        (LipschitzWith.inclusion (slab_subset_slab ha₀ hb₀)) f‖ := by
  let f_sub := HolderSpace.compLipschitzL _
    (LipschitzWith.inclusion (slab_subset_slab ha₀ hb₀)) f
  set M : ℝ := ‖f_sub.toBoundedContinuousFunction‖
  set K : ℝ≥0 := nnHolderNorm α (f_sub.toBoundedContinuousFunction : slab (E := E) a₀ b₀ → Y)
  have hM0 : 0 ≤ M := norm_nonneg _
  have hout_of_dist_lt : ∀ (p q : slab (E := E) t₀ t₁),
      (q : ParabolicSpaceTime E) ∉ slab a₀ b₀ → dist p q < 1 / 2 →
      1 / 4 ≤ |(p : ParabolicSpaceTime E).time - s₀| := by
    intro p q hq hd
    by_contra hlt
    obtain ⟨hp_l, hp_u⟩ := abs_lt.1 (not_le.1 hlt)
    obtain ⟨hq_l, hq_u⟩ := mem_Icc.1 (mem_slab.1 q.property)
    rw [mem_slab, mem_Icc, not_and_or] at hq
    have htdist : 1 / 4 ≤ |(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| := by
      rcases hq with hqa | hqb
      · have := hs_left (by linarith [not_le.1 hqa])
        exact le_abs.2 (Or.inl (by linarith))
      · have := hs_right (by linarith [not_le.1 hqb])
        exact le_abs.2 (Or.inr (by linarith))
    have hs : 1 / 2 ≤ √|(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| := by
      have hsq : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      exact hsq ▸ Real.sqrt_le_sqrt htdist
    have hd_ge : 1 / 2 ≤ dist p q := by
      rw [Subtype.dist_eq]
      exact hs.trans (sqrt_abs_time_sub_le_dist (p : ParabolicSpaceTime E) q)
    linarith
  have hsup_pt : ∀ p : slab (E := E) t₀ t₁, ‖f p‖ ≤ M := by
    intro p
    by_cases hp : |(p : ParabolicSpaceTime E).time - s₀| < 1 / 4
    · let p' : slab (E := E) a₀ b₀ := ⟨p.val, mem_sub_slab_of_time_sub_lt hs_left hs_right hp⟩
      have heq : f p = f_sub p' := by simp [f_sub, p']
      rw [heq, ← HolderSpace.toBoundedContinuousFunction_apply]
      exact f_sub.toBoundedContinuousFunction.norm_coe_le_norm p'
    · rw [hf_zero p (not_lt.1 hp), norm_zero]; exact hM0
  have hsup : ‖f.toBoundedContinuousFunction‖ ≤ M :=
    (BoundedContinuousFunction.norm_le hM0).2 fun p ↦ by simpa using hsup_pt p
  have hloc : ∀ p ∈ (univ : Set (slab (E := E) t₀ t₁)),
      ∀ q ∈ (univ : Set (slab (E := E) t₀ t₁)),
      dist p q < ((1 / 2 : ℝ≥0) : ℝ) → dist (f p) (f q) ≤ K * dist p q ^ (α : ℝ) := by
    intro p _ q _ hd
    have hd' : dist p q < 1 / 2 := by push_cast at hd; exact hd
    by_cases hp : (p : ParabolicSpaceTime E) ∈ slab a₀ b₀
    · by_cases hq : (q : ParabolicSpaceTime E) ∈ slab a₀ b₀
      · let p' : slab (E := E) a₀ b₀ := ⟨p.val, hp⟩
        let q' : slab (E := E) a₀ b₀ := ⟨q.val, hq⟩
        have hfp : f p = f_sub p' := by simp [f_sub, p']
        have hfq : f q = f_sub q' := by simp [f_sub, q']
        have hdist : dist p' q' = dist p q := rfl
        rw [hfp, hfq, ← hdist]
        simpa only [K, HolderSpace.coe_toBoundedContinuousFunction] using
          f_sub.holderWith.dist_le p' q'
      · have hq_out : 1 / 4 ≤ |(q : ParabolicSpaceTime E).time - s₀| := by
          by_contra hlt; exact hq (mem_sub_slab_of_time_sub_lt hs_left hs_right (not_le.1 hlt))
        rw [hf_zero p (hout_of_dist_lt p q hq hd'), hf_zero q hq_out, dist_self]
        positivity
    · have hp_out : 1 / 4 ≤ |(p : ParabolicSpaceTime E).time - s₀| := by
        by_contra hlt; exact hp (mem_sub_slab_of_time_sub_lt hs_left hs_right (not_le.1 hlt))
      have hq_out := hout_of_dist_lt q p hp (by rwa [dist_comm])
      rw [hf_zero p hp_out, hf_zero q hq_out, dist_self]
      positivity
  have hosc : ∀ p ∈ (univ : Set (slab (E := E) t₀ t₁)),
      ∀ q ∈ (univ : Set (slab (E := E) t₀ t₁)),
      dist (f p) (f q) ≤ ((2 * Real.toNNReal M : ℝ≥0) : ℝ) := by
    intro p _ q _
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hM0]
    exact (dist_le_norm_add_norm _ _).trans (by linarith [hsup_pt p, hsup_pt q])
  have hH := (holderOnWith_univ.1 (HolderOnWith.of_dist_lt_of_dist_le
    (by norm_num : (0 : ℝ≥0) < 1 / 2) hloc hosc)).nnholderNorm_le
  have hH' : (nnHolderNorm α (f.toBoundedContinuousFunction : slab (E := E) t₀ t₁ → Y) : ℝ) ≤
      (K : ℝ) + 2 * M * (1 / 2 : ℝ) ^ (-(α : ℝ)) := by
    rw [HolderSpace.coe_toBoundedContinuousFunction]
    have hH_coe := NNReal.coe_le_coe.2 hH
    simpa [Real.coe_toNNReal _ hM0, mul_assoc] using hH_coe
  have hpow : (1 / 2 : ℝ) ^ (-(α : ℝ)) ≤ 2 := by
    have hα' : -(1 : ℝ) ≤ -(α : ℝ) := neg_le_neg (by exact_mod_cast hα)
    calc (1 / 2 : ℝ) ^ (-(α : ℝ)) ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα'
      _ = 2 := by norm_num
  have hK0 : 0 ≤ (K : ℝ) := NNReal.coe_nonneg K
  have h2M : 2 * M * (1 / 2 : ℝ) ^ (-(α : ℝ)) ≤ 4 * M := by
    nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * M)]
  rw [HolderSpace.norm_def, HolderSpace.norm_def f_sub]
  change ‖f.toBoundedContinuousFunction‖ +
      (nnHolderNorm α (f.toBoundedContinuousFunction : slab (E := E) t₀ t₁ → Y) : ℝ) ≤
    5 * (M + (K : ℝ))
  linarith

private lemma parabolicC2_norm_le_five_mul_restrictL
    (hα : α ≤ 1) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t₀ t₁ a₀ b₀ s₀ : ℝ} {ht : t₀ < t₁} (ha₀ : t₀ ≤ a₀) (hb₀ : b₀ ≤ t₁) (hab₀ : a₀ < b₀)
    (hs_left : t₀ < a₀ → a₀ ≤ s₀ - 1) (hs_right : b₀ < t₁ → s₀ + 1 ≤ b₀)
    (w : ParabolicC2HolderSpace α E F ht)
    (hw_zero : ∀ p : slab (E := E) t₀ t₁,
      1 / 9 ≤ |(p : ParabolicSpaceTime E).time - s₀| → w p = 0) :
    ‖w‖ ≤ 5 * ‖restrictL ha₀ hb₀ hab₀ w‖ := by
  set w_sub := restrictL ha₀ hb₀ hab₀ w
  let U : Set (slab (E := E) t₀ t₁) :=
    {p | 1 / 9 < |(p : ParabolicSpaceTime E).time - s₀|}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (((continuous_time.comp continuous_subtypeVal).sub continuous_const).abs)
  have hU_eq0 : EqOn w (0 : ParabolicC2HolderSpace α E F ht) U := fun p hp ↦ by
    rw [hw_zero p (le_of_lt hp), ParabolicC2HolderSpace.zero_apply]
  have hmem_U : ∀ p : slab (E := E) t₀ t₁,
      1 / 4 ≤ |(p : ParabolicSpaceTime E).time - s₀| → p ∈ U := fun p hp ↦ by
    change 1 / 9 < |(p : ParabolicSpaceTime E).time - s₀|; linarith
  have hval : ‖valueL w‖ ≤ ‖valueL w_sub‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun p ↦ ?_
    by_cases hp : |(p : ParabolicSpaceTime E).time - s₀| < 1 / 4
    · let p' : slab (E := E) a₀ b₀ := ⟨p.val, mem_sub_slab_of_time_sub_lt hs_left hs_right hp⟩
      have heq : valueL w p = valueL w_sub p' := by simp [w_sub, p']
      rw [heq]; exact (valueL w_sub).norm_coe_le_norm p'
    · rw [valueL_apply, hw_zero p (by linarith [not_lt.1 hp]), norm_zero]
      exact norm_nonneg _
  have hgrad : ‖spatialFDerivL w‖ ≤ ‖spatialFDerivL w_sub‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg (spatialFDerivL w_sub))).2 fun p ↦ ?_
    by_cases hp : |(p : ParabolicSpaceTime E).time - s₀| < 1 / 4
    · let p' : slab (E := E) a₀ b₀ := ⟨p.val, mem_sub_slab_of_time_sub_lt hs_left hs_right hp⟩
      have heq : spatialFDerivL w p = spatialFDerivL w_sub p' := by simp [w_sub, p']
      rw [heq]; exact (spatialFDerivL w_sub).norm_coe_le_norm p'
    · rw [eqOn_spatialFDerivL_of_eqOn hU_open hU_eq0 (hmem_U p (not_lt.1 hp)),
        map_zero, FunLike.coe_zero, Pi.zero_apply, norm_zero]
      exact norm_nonneg (spatialFDerivL w_sub)
  have hxx_eq : HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab ha₀ hb₀)) (spatialSecondFDerivL w) =
      spatialSecondFDerivL w_sub := by
    ext p; simp [w_sub]
  have ht_eq : HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab ha₀ hb₀)) (timeDerivL w) =
      timeDerivL w_sub := by
    ext p; simp [w_sub]
  have hxx : ‖spatialSecondFDerivL w‖ ≤ 5 * ‖spatialSecondFDerivL w_sub‖ := by
    rw [← hxx_eq]
    refine holderSpace_norm_le_of_eq_zero_off_sub_slab hα ha₀ hb₀ hs_left hs_right _ fun p hp ↦ ?_
    rw [eqOn_spatialSecondFDerivL_of_eqOn hU_open hU_eq0 (hmem_U p hp),
      map_zero, HolderSpace.zero_apply]
  have htd : ‖timeDerivL w‖ ≤ 5 * ‖timeDerivL w_sub‖ := by
    rw [← ht_eq]
    refine holderSpace_norm_le_of_eq_zero_off_sub_slab hα ha₀ hb₀ hs_left hs_right _ fun p hp ↦ ?_
    rw [eqOn_timeDerivL_of_eqOn hU_open hU_eq0 (hmem_U p hp),
      map_zero, HolderSpace.zero_apply]
  rw [norm_eq w, norm_eq w_sub]
  linarith [norm_nonneg (valueL w_sub), norm_nonneg (spatialFDerivL w_sub)]

end SubSlabCutoffExtension

section GlobalUnabsorbedSchauder

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_euclideanParabolicOperatorL_cutoff_mul_le
    {t₀ t₁ C_cut C_loc η K : ℝ} {ht : t₀ < t₁} (hα₁ : α < 1) (hK : 0 ≤ K)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (haK : ∀ i j, ‖a i j‖ ≤ K) (hbK : ∀ i, ‖b i‖ ≤ K)
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (hχ_norm : ‖χ‖ ≤ C_cut)
    (hcomm :
      let n : ℝ := Fintype.card ι
      let KA : ℝ := (n ^ 2 + n + 1) * K
      ‖timeDerivL χ‖ + ‖euclideanSecondOrderCoeff a‖ * ‖spatialSecondFDerivL χ‖ +
          (‖euclideanFirstOrderCoeff b‖ + 2 * ‖euclideanSecondOrderCoeff a‖) *
            ‖spatialFDerivHolderL hα₁.le χ‖ ≤
        C_cut + KA * C_cut + (KA + 2 * KA) * (24 * C_cut) →
      ‖parabolicOperatorL hα₁.le (euclideanSecondOrderCoeff a)
          (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c)
          ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα₁.le χ u) -
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα₁.le χ)
          (parabolicOperatorL hα₁.le (euclideanSecondOrderCoeff a)
            (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c) u)‖ ≤
        η * ‖u‖ + C_loc * ‖valueL u‖) :
    ‖euclideanParabolicOperatorL hα₁.le a b c
        ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα₁.le χ u)‖ ≤
      24 * C_cut * ‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
        η * ‖u‖ + C_loc * ‖valueL u‖ := by
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let KA : ℝ := (n ^ 2 + n + 1) * K
  have hKA0 : 0 ≤ KA := by positivity
  have hA_le : ‖euclideanSecondOrderCoeff a‖ ≤ KA := by
    refine (norm_euclideanSecondOrderCoeff_le a).trans ?_
    calc ∑ i : ι, ∑ j : ι, ‖a i j‖ ≤ ∑ _ : ι, ∑ _ : ι, K :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ haK i j
      _ = n ^ 2 * K := by simp [n]; ring
      _ ≤ KA := by dsimp [KA]; nlinarith [mul_nonneg hn hK]
  have hB_le : ‖euclideanFirstOrderCoeff b‖ ≤ KA := by
    refine (norm_euclideanFirstOrderCoeff_le b).trans ?_
    calc ∑ i : ι, ‖b i‖ ≤ ∑ _ : ι, K := Finset.sum_le_sum fun i _ ↦ hbK i
      _ = n * K := by simp [n]
      _ ≤ KA := by dsimp [KA]; nlinarith [mul_nonneg (sq_nonneg n) hK]
  have hM_cut :
      ‖timeDerivL χ‖ + ‖euclideanSecondOrderCoeff a‖ * ‖spatialSecondFDerivL χ‖ +
          (‖euclideanFirstOrderCoeff b‖ + 2 * ‖euclideanSecondOrderCoeff a‖) *
            ‖spatialFDerivHolderL hα₁.le χ‖ ≤
        C_cut + KA * C_cut + (KA + 2 * KA) * (24 * C_cut) := by
    have ht_le : ‖timeDerivL χ‖ ≤ C_cut := (norm_timeDerivL_le χ).trans hχ_norm
    have hxx_le : ‖spatialSecondFDerivL χ‖ ≤ C_cut := (norm_spatialSecondFDerivL_le χ).trans hχ_norm
    have hx_le : ‖spatialFDerivHolderL hα₁.le χ‖ ≤ 24 * C_cut := by
      have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα₁.le χ
      linarith [norm_nonneg (valueHolderL hα₁.le χ)]
    have h1 := mul_le_mul hA_le hxx_le (norm_nonneg _) hKA0
    have h2 := mul_le_mul (by linarith : ‖euclideanFirstOrderCoeff b‖ +
      2 * ‖euclideanSecondOrderCoeff a‖ ≤ KA + 2 * KA) hx_le (norm_nonneg _) (by positivity)
    linarith
  have hdecomp :
      euclideanParabolicOperatorL hα₁.le a b c
        ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα₁.le χ u) =
      (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα₁.le χ)
        (euclideanParabolicOperatorL hα₁.le a b c u) +
      (parabolicOperatorL hα₁.le (euclideanSecondOrderCoeff a)
          (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c)
          ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα₁.le χ u) -
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα₁.le χ)
          (parabolicOperatorL hα₁.le (euclideanSecondOrderCoeff a)
            (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c) u)) := by
    rw [euclideanParabolicOperatorL_def]; abel
  have hterm1 : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα₁.le χ)
      (euclideanParabolicOperatorL hα₁.le a b c u)‖ ≤
      24 * C_cut * ‖euclideanParabolicOperatorL hα₁.le a b c u‖ := by
    have hχ_val : ‖valueHolderL hα₁.le χ‖ ≤ 24 * C_cut := by
      have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα₁.le χ
      linarith [norm_nonneg (spatialFDerivHolderL hα₁.le χ)]
    calc _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖valueHolderL hα₁.le χ‖ *
            ‖euclideanParabolicOperatorL hα₁.le a b c u‖ :=
          ContinuousLinearMap.norm_compHolder₂_apply_le _ _ _
      _ ≤ 1 * (24 * C_cut) * ‖euclideanParabolicOperatorL hα₁.le a b c u‖ := by
          gcongr; exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      _ = 24 * C_cut * ‖euclideanParabolicOperatorL hα₁.le a b c u‖ := by ring
  rw [hdecomp]
  linarith [norm_add_le
    ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα₁.le χ)
      (euclideanParabolicOperatorL hα₁.le a b c u))
    (parabolicOperatorL hα₁.le (euclideanSecondOrderCoeff a)
        (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c)
        ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα₁.le χ u) -
      (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα₁.le χ)
        (parabolicOperatorL hα₁.le (euclideanSecondOrderCoeff a)
          (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c) u)),
    hcomm hM_cut]

private lemma local_long_slab_piece_bound
    {t₀ t₁ lam Lam K C₂ C_cut C_loc D_glob η : ℝ} {ht : t₀ < t₁}
    (hα₁ : α < 1) (hK : 0 ≤ K) (hC₂_pos : 0 < C₂) (hC_loc : 0 ≤ C_loc)
    (hD_def : D_glob = 24 * C_cut + C_loc + 36 * C_cut + 1)
    (hC₂_est : ∀ {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀), b₀ - a₀ ≤ 2 →
      ∀ (a_sub : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) a₀ b₀) ℝ)
        (b_sub : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) a₀ b₀) ℝ)
        (c_sub : HolderSpace α (slab (E := EuclideanSpace ℝ ι) a₀ b₀) ℝ),
        IsUniformlyParabolic a_sub lam Lam →
        (∀ i j, ‖a_sub i j‖ ≤ K) →
        (∀ i, ‖b_sub i‖ ≤ K) →
        ‖c_sub‖ ≤ K →
        ∀ v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hab₀,
          ‖v‖ ≤ C₂ * (‖euclideanParabolicOperatorL hα₁.le a_sub b_sub c_sub v‖ +
            ‖spatialTraceL ⟨a₀, left_mem_Icc.2 hab₀.le⟩ v‖ + ‖valueL v‖))
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (ha : IsUniformlyParabolic a lam Lam)
    (haK : ∀ i j, ‖a i j‖ ≤ K) (hbK : ∀ i, ‖b i‖ ≤ K) (hcK : ‖c‖ ≤ K)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (p₀ : slab (E := EuclideanSpace ℝ ι) t₀ t₁)
    (χ : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (hχ_norm : ‖χ‖ ≤ C_cut) (hχ_Icc : ∀ q, χ q ∈ Icc 0 1)
    (hχ_one : ∀ q : slab (E := EuclideanSpace ℝ ι) t₀ t₁,
      dist (q : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space
        (p₀ : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space ≤ (1 / 3 : ℝ) / 2 →
      |(q : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time -
        (p₀ : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time| ≤ (1 / 3 : ℝ) ^ 2 / 4 → χ q = 1)
    (hχ_zero : ∀ q : slab (E := EuclideanSpace ℝ ι) t₀ t₁,
      (1 / 3 : ℝ) ≤ dist (q : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space
        (p₀ : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space ∨
      (1 / 3 : ℝ) ^ 2 ≤ |(q : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time -
        (p₀ : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time| → χ q = 0)
    (hcomm :
      let n : ℝ := Fintype.card ι
      let KA : ℝ := (n ^ 2 + n + 1) * K
      ‖timeDerivL χ‖ + ‖euclideanSecondOrderCoeff a‖ * ‖spatialSecondFDerivL χ‖ +
          (‖euclideanFirstOrderCoeff b‖ + 2 * ‖euclideanSecondOrderCoeff a‖) *
            ‖spatialFDerivHolderL hα₁.le χ‖ ≤
        C_cut + KA * C_cut + (KA + 2 * KA) * (24 * C_cut) →
      ‖parabolicOperatorL hα₁.le (euclideanSecondOrderCoeff a)
          (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c)
          ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα₁.le χ u) -
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα₁.le χ)
          (parabolicOperatorL hα₁.le (euclideanSecondOrderCoeff a)
            (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c) u)‖ ≤
        η * ‖u‖ + C_loc * ‖valueL u‖) :
    ∃ g : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
      ‖g‖ ≤ 5 * C₂ * (D_glob * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
        ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ + ‖valueL u‖) + η * ‖u‖) ∧
      EqOn u g (ball p₀ ((1 / 3 : ℝ) ^ 2 / 4)) := by
  set F_n := ‖euclideanParabolicOperatorL hα₁.le a b c u‖
  set G_n := ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖
  set V_n := ‖valueL u‖
  have hF0 : 0 ≤ F_n := norm_nonneg _
  have hG0 : 0 ≤ G_n := norm_nonneg _
  have hV0 : 0 ≤ V_n := norm_nonneg _
  have hC_cut0 : 0 ≤ C_cut := (norm_nonneg χ).trans hχ_norm
  set x₀ := (p₀ : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space
  set s₀ := (p₀ : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time
  obtain ⟨hs₀_l, hs₀_u⟩ := mem_Icc.1 (mem_slab.1 p₀.property)
  set w := (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα₁.le χ u
  set a₀ := max t₀ (s₀ - 1)
  set b₀ := min t₁ (s₀ + 1)
  have ha₀ : t₀ ≤ a₀ := le_max_left _ _
  have hb₀ : b₀ ≤ t₁ := min_le_left _ _
  have hab₀ : a₀ < b₀ := by
    dsimp [a₀, b₀]
    rw [lt_min_iff]
    constructor <;> rw [max_lt_iff] <;> constructor <;> linarith
  have hab₀_len : b₀ - a₀ ≤ 2 := by
    have h1 : a₀ ≥ s₀ - 1 := le_max_right _ _
    have h2 : b₀ ≤ s₀ + 1 := min_le_right _ _
    linarith
  have hs_left : t₀ < a₀ → a₀ ≤ s₀ - 1 := fun hlt ↦ by
    dsimp [a₀] at hlt ⊢
    rcases le_or_gt (s₀ - 1) t₀ with h | h
    · rw [max_eq_left h] at hlt; exact (lt_irrefl _ hlt).elim
    · rw [max_eq_right h.le]
  have hs_right : b₀ < t₁ → s₀ + 1 ≤ b₀ := fun hlt ↦ by
    dsimp [b₀] at hlt ⊢
    rcases le_or_gt t₁ (s₀ + 1) with h | h
    · rw [min_eq_left h] at hlt; exact (lt_irrefl _ hlt).elim
    · rw [min_eq_right h.le]
  have hw_zero : ∀ q : slab (E := EuclideanSpace ℝ ι) t₀ t₁,
      1 / 9 ≤ |(q : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time - s₀| → w q = 0 := by
    intro q hq
    have hρ2 : (1 / 3 : ℝ) ^ 2 ≤ |(q : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time - s₀| := by
      linarith
    simp [w, hχ_zero q (Or.inr hρ2)]
  have hw_five : ‖w‖ ≤ 5 * ‖restrictL ha₀ hb₀ hab₀ w‖ :=
    parabolicC2_norm_le_five_mul_restrictL hα₁.le ha₀ hb₀ hab₀ hs_left hs_right w hw_zero
  let inc := LipschitzWith.inclusion (slab_subset_slab (E := EuclideanSpace ℝ ι) ha₀ hb₀)
  let a_sub : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) a₀ b₀) ℝ :=
    fun i j ↦ HolderSpace.compLipschitzL _ inc (a i j)
  let b_sub : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) a₀ b₀) ℝ :=
    fun i ↦ HolderSpace.compLipschitzL _ inc (b i)
  let c_sub : HolderSpace α (slab (E := EuclideanSpace ℝ ι) a₀ b₀) ℝ :=
    HolderSpace.compLipschitzL _ inc c
  have ha_sub_par : IsUniformlyParabolic a_sub lam Lam := ha.compLipschitz_slab ha₀ hb₀
  have hinc_le :
      (∀ i j, ‖a_sub i j‖ ≤ ‖a i j‖) ∧ (∀ i, ‖b_sub i‖ ≤ ‖b i‖) ∧ ‖c_sub‖ ≤ ‖c‖ := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
    · simpa [a_sub] using (HolderSpace.compLipschitzL _ inc).le_of_opNorm_le
        (HolderSpace.norm_compLipschitzL_le_one inc) (a i j)
    · simpa [b_sub] using (HolderSpace.compLipschitzL _ inc).le_of_opNorm_le
        (HolderSpace.norm_compLipschitzL_le_one inc) (b i)
    · simpa [c_sub] using (HolderSpace.compLipschitzL _ inc).le_of_opNorm_le
        (HolderSpace.norm_compLipschitzL_le_one inc) c
  have hw_sub_est := hC₂_est hab₀ hab₀_len a_sub b_sub c_sub ha_sub_par
    (fun i j ↦ (hinc_le.1 i j).trans (haK i j))
    (fun i ↦ (hinc_le.2.1 i).trans (hbK i))
    (hinc_le.2.2.trans hcK)
    (restrictL ha₀ hb₀ hab₀ w)
  have hop_eq : euclideanParabolicOperatorL hα₁.le a_sub b_sub c_sub (restrictL ha₀ hb₀ hab₀ w) =
      HolderSpace.compLipschitzL _ inc (euclideanParabolicOperatorL hα₁.le a b c w) :=
    euclideanParabolicOperatorL_restrictL hα₁.le ha₀ hb₀ hab₀ w
  have hop_le :
      ‖euclideanParabolicOperatorL hα₁.le a_sub b_sub c_sub (restrictL ha₀ hb₀ hab₀ w)‖ ≤
        ‖euclideanParabolicOperatorL hα₁.le a b c w‖ := by
    rw [hop_eq]
    simpa using (HolderSpace.compLipschitzL _ inc).le_of_opNorm_le
      (HolderSpace.norm_compLipschitzL_le_one inc)
      (euclideanParabolicOperatorL hα₁.le a b c w)
  have hop_w_le : ‖euclideanParabolicOperatorL hα₁.le a b c w‖ ≤
      24 * C_cut * F_n + η * ‖u‖ + C_loc * V_n :=
    norm_euclideanParabolicOperatorL_cutoff_mul_le hα₁ hK a b c haK hbK χ u hχ_norm hcomm
  have hval_sub_le : ‖valueL (restrictL ha₀ hb₀ hab₀ w)‖ ≤ V_n :=
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun q ↦ by
      simpa using (valueL w).norm_coe_le_norm (inclusion (slab_subset_slab ha₀ hb₀) q)).trans
      (norm_valueL_compParabolicC2Holder₂_mul_le_of_mem_Icc hα₁.le hχ_Icc u)
  have htrace_sub_le :
      ‖spatialTraceL ⟨a₀, left_mem_Icc.2 hab₀.le⟩ (restrictL ha₀ hb₀ hab₀ w)‖ ≤
        36 * C_cut * G_n := by
    by_cases h_eq : a₀ = t₀
    · have htr_eq : spatialTraceL ⟨a₀, left_mem_Icc.2 hab₀.le⟩ (restrictL ha₀ hb₀ hab₀ w) =
          spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ w := by
        ext x; simp [h_eq]
      rw [htr_eq]
      exact (norm_spatialTrace_compParabolicC2Holder₂_mul_le hα₁.le χ u _).trans (by gcongr)
    · have ha₀_le := hs_left (lt_of_le_of_ne ha₀ (Ne.symm h_eq))
      have htr_zero :
          spatialTraceL ⟨a₀, left_mem_Icc.2 hab₀.le⟩ (restrictL ha₀ hb₀ hab₀ w) = 0 := by
        ext x
        rw [spatialTraceL_apply, restrictL_apply, CkHolderSpace.coe_zero, Pi.zero_apply]
        apply hw_zero
        rw [inclusion_slabMk, time_slabMk]
        exact le_abs.2 (Or.inr (by linarith))
      rw [htr_zero, norm_zero]
      positivity
  have hw_bound : ‖w‖ ≤ 5 * C₂ * (D_glob * (F_n + G_n + V_n) + η * ‖u‖) := by
    have h1 : 24 * C_cut * F_n ≤ D_glob * F_n :=
      mul_le_mul_of_nonneg_right (by rw [hD_def]; linarith) hF0
    have h2 : 36 * C_cut * G_n ≤ D_glob * G_n :=
      mul_le_mul_of_nonneg_right (by rw [hD_def]; linarith) hG0
    have h3 : (C_loc + 1) * V_n ≤ D_glob * V_n :=
      mul_le_mul_of_nonneg_right (by rw [hD_def]; linarith) hV0
    have hsum_sub :
        ‖euclideanParabolicOperatorL hα₁.le a_sub b_sub c_sub (restrictL ha₀ hb₀ hab₀ w)‖ +
          ‖spatialTraceL ⟨a₀, left_mem_Icc.2 hab₀.le⟩ (restrictL ha₀ hb₀ hab₀ w)‖ +
          ‖valueL (restrictL ha₀ hb₀ hab₀ w)‖ ≤
          D_glob * (F_n + G_n + V_n) + η * ‖u‖ := by
      have hop' := hop_le.trans hop_w_le
      linarith
    have h_sub_C₂ : ‖restrictL ha₀ hb₀ hab₀ w‖ ≤
        C₂ * (D_glob * (F_n + G_n + V_n) + η * ‖u‖) :=
      hw_sub_est.trans (mul_le_mul_of_nonneg_left hsum_sub hC₂_pos.le)
    linarith [hw_five]
  refine ⟨w, hw_bound, fun q hq ↦ ?_⟩
  have hq_dist : dist (q : ParabolicSpaceTime (EuclideanSpace ℝ ι)) p₀ < (1 / 3 : ℝ) ^ 2 / 4 := by
    simpa [Subtype.dist_eq] using mem_ball.1 hq
  have hx_le : dist (q : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space x₀ ≤ (1 / 3 : ℝ) / 2 := by
    have hd_sp := (dist_space_le (q : ParabolicSpaceTime (EuclideanSpace ℝ ι)) p₀).trans
      hq_dist.le
    dsimp [x₀] at hd_sp ⊢; linarith
  have ht_le : |(q : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time - s₀| ≤ (1 / 3 : ℝ) ^ 2 / 4 := by
    have hs := (sqrt_abs_time_sub_le_dist
      (q : ParabolicSpaceTime (EuclideanSpace ℝ ι)) p₀).trans hq_dist.le
    have hsq := Real.sq_sqrt (abs_nonneg
      ((q : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time - s₀))
    dsimp [s₀] at hs ⊢
    nlinarith [Real.sqrt_nonneg |(q : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time - s₀|]
  rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, hχ_one q hx_le ht_le,
    ContinuousLinearMap.mul_apply', one_mul]

/-- **Horizon-independent unabsorbed variable-coefficient parabolic Schauder inequality.** For
`0 < α < 1`, `0 < lam`, `Lam`, and `K ≥ 0`, there exists `C > 0` depending only on
`(ι, α, lam, Lam, K)` (with no upper bound `T_max` on `t₁ - t₀`) such that on every nondegenerate
slab `[t₀, t₁]`, for all uniformly parabolic principal coefficients `a` with bounds `(lam, Lam)`,
all coefficient Hölder bounds `‖a i j‖ ≤ K`, `‖b i‖ ≤ K`, `‖c‖ ≤ K`, and every
`u ∈ ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht`,
`‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
  ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ + ‖valueL u‖)`. -/
theorem exists_norm_le_euclideanParabolicOperatorL_add_norm_valueL_global
    (hα₀ : 0 < α) (hα₁ : α < 1) {lam Lam K : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁)
      (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
      (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
      (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
      IsUniformlyParabolic a lam Lam →
      (∀ i j, ‖a i j‖ ≤ K) →
      (∀ i, ‖b i‖ ≤ K) →
      ‖c‖ ≤ K →
      ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
        ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
          ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ + ‖valueL u‖) := by
  obtain ⟨C₂, hC₂_pos, hC₂_est⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_add_norm_valueL
      (ι := ι) hα₀ hα₁ (Lam := Lam) hlam hK (T_max := 2) zero_le_two
  have hρ_pos : (0 : ℝ) < 1 / 3 := by norm_num
  have hr_patch : (0 : ℝ) < (1 / 3 : ℝ) ^ 2 / 4 := by norm_num
  obtain ⟨P_fac, hP_def⟩ : ∃ P_fac : ℝ, P_fac = 6 + 4 * ((1 / 3 : ℝ) ^ 2 / 4) ^ (-(α : ℝ)) :=
    ⟨_, rfl⟩
  have hP_fac_pos : 0 < P_fac := by rw [hP_def]; positivity
  obtain ⟨C_cut, hC_cut, hcut⟩ := exists_cutoff (E := EuclideanSpace ℝ ι) hα₁.le hρ_pos
  obtain ⟨M_cut, hM_def⟩ : ∃ M_cut : ℝ,
      let n : ℝ := Fintype.card ι
      let KA : ℝ := (n ^ 2 + n + 1) * K
      M_cut = C_cut + KA * C_cut + (KA + 2 * KA) * (24 * C_cut) := ⟨_, rfl⟩
  have hM_cut : 0 ≤ M_cut := by rw [hM_def]; positivity
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = 1 / (10 * P_fac * C₂) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_def]; positivity
  obtain ⟨C_loc, hC_loc, hloc⟩ :=
    exists_norm_parabolicOperatorL_mul_sub_mul_parabolicOperatorL_le
      (E := EuclideanSpace ℝ ι) hα₁ hM_cut hη_pos
  obtain ⟨D_glob, hD_def⟩ : ∃ D_glob : ℝ, D_glob = 24 * C_cut + C_loc + 36 * C_cut + 1 :=
    ⟨_, rfl⟩
  have hD_pos : 0 < D_glob := by rw [hD_def]; positivity
  refine ⟨10 * P_fac * C₂ * D_glob, by positivity,
    fun {t₀ t₁} ht a b c ha haK hbK hcK u ↦ ?_⟩
  rcases le_or_gt (t₁ - t₀) 2 with hshort | _
  · have hu := hC₂_est ht hshort a b c ha haK hbK hcK u
    have hC₂_le : C₂ ≤ 10 * P_fac * C₂ * D_glob := by
      have h1 : 1 ≤ 10 * P_fac := by
        rw [hP_def]; linarith [show (0 : ℝ) ≤ ((1 / 3 : ℝ) ^ 2 / 4) ^ (-(α : ℝ)) by positivity]
      have h2 : 1 ≤ D_glob := by rw [hD_def]; linarith
      nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]
    exact hu.trans (mul_le_mul_of_nonneg_right hC₂_le (by positivity))
  · set RHS := ‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
      ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ + ‖valueL u‖
    have hpatch : ‖u‖ ≤ P_fac * (5 * C₂ * (D_glob * RHS + η * ‖u‖)) := by
      rw [hP_def]
      refine norm_le_of_forall_eqOn_ball hr_patch fun p₀ ↦ ?_
      obtain ⟨χ, hχ_norm, hχ_Icc, hχ_one, hχ_zero, -⟩ :=
        hcut (p₀ : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space
          (p₀ : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time t₀ t₁ ht
      exact local_long_slab_piece_bound hα₁ hK hC₂_pos hC_loc hD_def
        hC₂_est a b c ha haK hbK hcK u p₀ χ hχ_norm hχ_Icc hχ_one hχ_zero
        fun hM ↦ hloc _ _ _ χ (hM_def ▸ hM) u
    have hexp : P_fac * (5 * C₂ * (D_glob * RHS + η * ‖u‖)) =
        (P_fac * (5 * C₂ * η)) * ‖u‖ + 5 * P_fac * C₂ * D_glob * RHS := by ring
    have hη_abs : P_fac * (5 * C₂ * η) = 1 / 2 := by
      have hP_ne : P_fac ≠ 0 := hP_fac_pos.ne'
      have hC₂_ne : C₂ ≠ 0 := hC₂_pos.ne'
      rw [hη_def]; field_simp; ring
    rw [hexp, hη_abs] at hpatch
    linarith

/-! Non-vacuity witness on nontrivial Euclidean space `EuclideanSpace ℝ ι` (`[Nontrivial ι]`): a
single horizon-independent constant `C > 0` controls nonzero solutions across distinct spatial
directions `x ≠ y` in `EuclideanSpace ℝ ι` on arbitrarily long slabs `ℝⁿ × [0, T]` (`0 < T`). -/
example [Nontrivial ι] (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ (x y : EuclideanSpace ℝ ι) (C : ℝ), x ≠ y ∧ 0 < C ∧ ∀ {T : ℝ} (hT : 0 < T),
      ∃ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT),
        IsUniformlyParabolic a 1 1 ∧
        u (slabMk x ⟨0, left_mem_Icc.2 hT.le⟩) = 1 ∧
        u (slabMk y ⟨T, right_mem_Icc.2 hT.le⟩) = 1 ∧
        ‖u‖ ≤ C * (‖spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u‖ + ‖valueL u‖) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hxy : (EuclideanSpace.single i (1 : ℝ)) ≠ EuclideanSpace.single j (1 : ℝ) := by
    intro heq
    have h1 : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι) i =
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ ι) i := congrArg (fun v ↦ v i) heq
    simp [hij] at h1
  obtain ⟨C, hC_pos, hest⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_add_norm_valueL_global
      (ι := ι) hα₀ hα₁ (lam := 1) (Lam := 1) (K := 1) one_pos zero_le_one
  refine ⟨EuclideanSpace.single i 1, EuclideanSpace.single j 1, C, hxy, hC_pos, fun {T} hT ↦ ?_⟩
  let a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ :=
    fun i' j' ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i' j')
  let u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT := const 1
  have ha_par : IsUniformlyParabolic a 1 1 := isUniformlyParabolic_one
  have ha_norm : ∀ i' j', ‖a i' j'‖ ≤ 1 := fun i' j' ↦ by
    refine (HolderSpace.norm_const_le _).trans ?_
    by_cases hij' : i' = j' <;> simp [Matrix.one_apply, hij']
  have hop_zero : euclideanParabolicOperatorL hα₁.le a 0 0 u = 0 := by ext p; simp [u]
  have hbound := hest hT a 0 0 ha_par ha_norm (fun _ ↦ by simp) (by simp) u
  rw [hop_zero, norm_zero, zero_add] at hbound
  exact ⟨a, u, ha_par, const_apply 1 _, const_apply 1 _, hbound⟩

end GlobalUnabsorbedSchauder

end PaperLib.Analysis.ParabolicCauchyRegularity
