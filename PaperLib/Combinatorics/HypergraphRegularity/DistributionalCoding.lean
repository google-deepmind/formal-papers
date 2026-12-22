module

public import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Distributional Transform

This module proves the **Conditional Distributional Transform** (`exists_distributional_transform`):
given a `[0, 1]`-valued `ℒ`-measurable random variable `Y`, an independent uniform variable `W`
(independent of `ℬ ⊔ comap Y`), and an `ℳ`-measurable version of the conditional CDF
`μ[1_{Y ≤ q} | ℬ]` for every `q : ℚ` (with `ℳ ≤ ℬ ≤ ℒ`), there exist an `ℒ`-measurable uniform
variable `U` independent of `ℬ` and an `ℳ ⊗ borel ℝ`-measurable quantile map `Q : Ω → ℝ → ℝ`
recovering `Y =ᵐ[μ] fun x ↦ Q x (U x)`.

## Main results

* `exists_distributional_transform`: constructs the randomized probability integral transform
  `U = F(Y-) + W * (F(Y) - F(Y-))` and generalized inverse quantile map `Q` recovering `Y` a.e.

## Implementation notes

The rational conditional CDF family is first regularized a.e. into a pointwise monotone,
`[0, 1]`-valued family `F₁ : ℚ → Ω → ℝ` (`exists_clean_condCDF`). From `F₁`, the right-continuous
CDF `cdfRight`, left-limit `cdfLeft`, and generalized inverse `cdfQuantile` are constructed via
dyadic rational approximations (`qPlus`, `qMinus`) so that joint measurability in `(x, y)` is
immediate.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set ProbabilityTheory
open scoped Topology ENNReal

namespace TauCeti.UniformHypergraph

/-! ### Conditional distributional transform -/

private lemma measure_real_inter_lt_of_indep {Ω : Type*}
    {ℳ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hℳ : ℳ ≤ mΩ)
    {W p : Ω → ℝ} (hW_meas : Measurable W) (hW_dist : μ.map W = unitIntervalMeasure)
    (hW_indep : Indep (MeasurableSpace.comap W inferInstance) ℳ μ)
    (hp_meas : Measurable[ℳ] p) (hp_bdd : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    {E : Set Ω} (hE : MeasurableSet[ℳ] E) :
    μ.real (E ∩ {x | W x < p x}) = ∫ x in E, p x ∂μ := by
  have hp_amb : Measurable p := hp_meas.mono hℳ le_rfl
  have hE_amb : MeasurableSet E := hℳ E hE
  have hInt_p : Integrable p μ :=
    Integrable.of_bound hp_amb.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp_bdd x).1]; exact (hp_bdd x).2)
  have hlt_meas : MeasurableSet {x | W x < p x} := measurableSet_lt hW_meas hp_amb
  have hW_Iio : ∀ t : ℝ, t ≤ 1 → μ (W ⁻¹' Set.Iio t) = ENNReal.ofReal t := fun t ht ↦ by
    rw [← Measure.map_apply hW_meas measurableSet_Iio, hW_dist, unitIntervalMeasure_Iio ht]
  have hW_real_Iio : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → μ.real (W ⁻¹' Set.Iio t) = t := fun t h0 h1 ↦ by
    rw [Measure.real_def, hW_Iio t h1, ENNReal.toReal_ofReal h0]
  have happrox : ∀ N : ℕ, 0 < N →
      |μ.real (E ∩ {x | W x < p x}) - ∫ x in E, p x ∂μ| ≤ 1 / (N : ℝ) := fun N hN ↦ by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let piece : Fin N → Set Ω := fun j ↦
      if j.val + 1 = N then E ∩ p ⁻¹' Set.Icc ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ))
      else E ∩ p ⁻¹' Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ))
    have hpiece_meas : ∀ j : Fin N, MeasurableSet[ℳ] (piece j) := fun j ↦ by
      by_cases hj : j.val + 1 = N
      · simp only [piece, hj, ↓reduceIte]; exact hE.inter (hp_meas measurableSet_Icc)
      · simp only [piece, hj, ↓reduceIte]; exact hE.inter (hp_meas measurableSet_Ico)
    have hpiece_amb : ∀ j : Fin N, MeasurableSet (piece j) := fun j ↦ hℳ _ (hpiece_meas j)
    have hpiece_disj : Pairwise (Function.onFun Disjoint piece) := by
      intro j₁ j₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      have hord : ∀ j : Fin N, x ∈ piece j →
          (j.val : ℝ) / (N : ℝ) ≤ p x ∧ (j.val + 1 ≠ N → p x < ((j.val : ℝ) + 1) / (N : ℝ)) := by
        intro j hx
        by_cases hj : j.val + 1 = N
        · simp only [piece, hj, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_Icc] at hx
          exact ⟨hx.2.1, fun h ↦ (h hj).elim⟩
        · simp only [piece, hj, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_Ico] at hx
          exact ⟨hx.2.1, fun _ ↦ hx.2.2⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 := (hord j₁ hx1).2 (by omega)
        have h2 := (hord j₂ hx2).1
        have h3 : ((j₁.val : ℝ) + 1) / (N : ℝ) ≤ (j₂.val : ℝ) / (N : ℝ) := by
          gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have h1 := (hord j₂ hx2).2 (by omega)
        have h2 := (hord j₁ hx1).1
        have h3 : ((j₂.val : ℝ) + 1) / (N : ℝ) ≤ (j₁.val : ℝ) / (N : ℝ) := by
          gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
    have hpiece_union : E = ⋃ j : Fin N, piece j := by
      ext x
      constructor
      · intro hxE
        let idx : ℕ := min (N - 1) ⌊p x * (N : ℝ)⌋₊
        have hidx : idx < N := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN Nat.zero_lt_one)
        refine Set.mem_iUnion.mpr ⟨⟨idx, hidx⟩, ?_⟩
        have hnn : 0 ≤ p x * (N : ℝ) := mul_nonneg (hp_bdd x).1 hNpos.le
        by_cases htop : N - 1 ≤ ⌊p x * (N : ℝ)⌋₊
        · have heq : idx = N - 1 := Nat.min_eq_left htop
          have hlast : idx + 1 = N := by omega
          simp only [piece, hlast, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
          refine ⟨hxE, ?_, ?_⟩
          · rw [heq, div_le_iff₀ hNpos]
            exact (Nat.cast_le.mpr htop).trans (Nat.floor_le hnn)
          · rw [heq]
            have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              rw [Nat.cast_sub hN, Nat.cast_one]; ring
            rw [hcast, div_self hNpos.ne']
            exact (hp_bdd x).2
        · have heq : idx = ⌊p x * (N : ℝ)⌋₊ := Nat.min_eq_right (le_of_not_ge htop)
          have hnotlast : idx + 1 ≠ N := by omega
          simp only [piece, hnotlast, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
          refine ⟨hxE, ?_, ?_⟩
          · rw [heq, div_le_iff₀ hNpos]; exact Nat.floor_le hnn
          · rw [heq, lt_div_iff₀ hNpos]; exact Nat.lt_floor_add_one _
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
        by_cases hj : j.val + 1 = N
        · simp only [piece, hj, ↓reduceIte, Set.mem_inter_iff] at hxj; exact hxj.1
        · simp only [piece, hj, ↓reduceIte, Set.mem_inter_iff] at hxj; exact hxj.1
    have hpiece_lo : ∀ j : Fin N, ∀ x ∈ piece j, (j.val : ℝ) / (N : ℝ) ≤ p x := fun j x hx ↦ by
      by_cases hj : j.val + 1 = N
      · simp only [piece, hj, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc] at hx
        exact hx.2.1
      · simp only [piece, hj, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico] at hx
        exact hx.2.1
    have hpiece_hi : ∀ j : Fin N, ∀ x ∈ piece j, p x ≤ ((j.val : ℝ) + 1) / (N : ℝ) :=
      fun j x hx ↦ by
        by_cases hj : j.val + 1 = N
        · simp only [piece, hj, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc] at hx
          exact hx.2.2
        · simp only [piece, hj, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico] at hx
          exact hx.2.2.le
    have hlo_j : ∀ j : Fin N, ((j.val : ℝ) / (N : ℝ)) * μ.real (piece j) ≤
        μ.real (piece j ∩ {x | W x < p x}) ∧
        μ.real (piece j ∩ {x | W x < p x}) ≤
          (((j.val : ℝ) + 1) / (N : ℝ)) * μ.real (piece j) := fun j ↦ by
      have hsub1 : piece j ∩ (W ⁻¹' Set.Iio ((j.val : ℝ) / (N : ℝ))) ⊆
          piece j ∩ {x | W x < p x} := by
        intro x ⟨hx, hW⟩
        exact ⟨hx, lt_of_lt_of_le hW (hpiece_lo j x hx)⟩
      have hsub2 : piece j ∩ {x | W x < p x} ⊆
          piece j ∩ (W ⁻¹' Set.Iio (((j.val : ℝ) + 1) / (N : ℝ))) := by
        intro x ⟨hx, hW⟩
        exact ⟨hx, lt_of_lt_of_le hW (hpiece_hi j x hx)⟩
      have hInd := (Indep_iff _ _ μ).mp hW_indep
      have h1 : μ.real (piece j ∩ (W ⁻¹' Set.Iio ((j.val : ℝ) / (N : ℝ)))) =
          ((j.val : ℝ) / (N : ℝ)) * μ.real (piece j) := by
        rw [Set.inter_comm, Measure.real_def,
          hInd _ _ ⟨Set.Iio _, measurableSet_Iio, rfl⟩ (hpiece_meas j),
          ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
          hW_real_Iio _ (by positivity) ((div_le_one hNpos).mpr (by exact_mod_cast j.isLt.le))]
      have h2 : μ.real (piece j ∩ (W ⁻¹' Set.Iio (((j.val : ℝ) + 1) / (N : ℝ)))) =
          (((j.val : ℝ) + 1) / (N : ℝ)) * μ.real (piece j) := by
        rw [Set.inter_comm, Measure.real_def,
          hInd _ _ ⟨Set.Iio _, measurableSet_Iio, rfl⟩ (hpiece_meas j),
          ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
          hW_real_Iio _ (by positivity)
            ((div_le_one hNpos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))]
      exact ⟨h1 ▸ measureReal_mono hsub1, (measureReal_mono hsub2).trans_eq h2⟩
    have hint_j : ∀ j : Fin N, ((j.val : ℝ) / (N : ℝ)) * μ.real (piece j) ≤
        ∫ x in piece j, p x ∂μ ∧
        ∫ x in piece j, p x ∂μ ≤ (((j.val : ℝ) + 1) / (N : ℝ)) * μ.real (piece j) := fun j ↦ by
      constructor
      · calc ((j.val : ℝ) / (N : ℝ)) * μ.real (piece j)
            = ∫ _x in piece j, ((j.val : ℝ) / (N : ℝ)) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in piece j, p x ∂μ :=
              setIntegral_mono_on integrableOn_const hInt_p.integrableOn (hpiece_amb j)
                (hpiece_lo j)
      · calc ∫ x in piece j, p x ∂μ
            ≤ ∫ _x in piece j, (((j.val : ℝ) + 1) / (N : ℝ)) ∂μ :=
              setIntegral_mono_on hInt_p.integrableOn integrableOn_const (hpiece_amb j)
                (hpiece_hi j)
          _ = (((j.val : ℝ) + 1) / (N : ℝ)) * μ.real (piece j) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hsum_lhs : μ.real (E ∩ {x | W x < p x}) =
        ∑ j : Fin N, μ.real (piece j ∩ {x | W x < p x}) := by
      have heq : E ∩ {x | W x < p x} = ⋃ j : Fin N, (piece j ∩ {x | W x < p x}) := by
        rw [hpiece_union, Set.iUnion_inter]
      rw [heq, Measure.real_def, measure_iUnion (fun i j hij ↦
        (hpiece_disj hij).mono Set.inter_subset_left Set.inter_subset_left)
        (fun j ↦ (hpiece_amb j).inter hlt_meas),
        tsum_fintype, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _)]
      rfl
    have hsum_rhs : ∫ x in E, p x ∂μ = ∑ j : Fin N, ∫ x in piece j, p x ∂μ := by
      rw [hpiece_union, integral_iUnion hpiece_amb hpiece_disj hInt_p.integrableOn, tsum_fintype]
    have hsum_E : ∑ j : Fin N, μ.real (piece j) = μ.real E := by
      rw [hpiece_union, Measure.real_def, measure_iUnion hpiece_disj hpiece_amb,
        tsum_fintype, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _)]
      rfl
    rw [hsum_lhs, hsum_rhs, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin N, (μ.real (piece j ∩ {x | W x < p x}) - ∫ x in piece j, p x ∂μ)|
        ≤ ∑ j : Fin N, |μ.real (piece j ∩ {x | W x < p x}) - ∫ x in piece j, p x ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, (1 / (N : ℝ)) * μ.real (piece j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hgap : (((j.val : ℝ) + 1) / (N : ℝ)) * μ.real (piece j) -
              ((j.val : ℝ) / (N : ℝ)) * μ.real (piece j) = (1 / (N : ℝ)) * μ.real (piece j) := by
            ring
          rw [abs_le]
          exact ⟨by linarith [(hlo_j j).1, (hint_j j).2],
            by linarith [(hlo_j j).2, (hint_j j).1]⟩
      _ = (1 / (N : ℝ)) * μ.real E := by rw [← Finset.mul_sum, hsum_E]
      _ ≤ (1 / (N : ℝ)) * 1 := by
          gcongr
          rw [Measure.real_def]
          have hle : μ E ≤ 1 := (measure_mono (Set.subset_univ E)).trans_eq measure_univ
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
      _ = 1 / (N : ℝ) := mul_one _
  refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have h1 := happrox (N + 1) (Nat.succ_pos N)
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h1
  linarith

private lemma measure_eq_zero_of_indep_uniform {Ω : Type*}
    {ℬ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hℬ : ℬ ≤ mΩ)
    {U Z : Ω → ℝ} (hU_meas : Measurable U) (hU_dist : μ.map U = unitIntervalMeasure)
    (hU_indep : Indep (MeasurableSpace.comap U inferInstance) ℬ μ)
    (hZ_meas : Measurable[ℬ] Z) :
    μ {x | U x = Z x} = 0 := by
  have hZ_amb : Measurable Z := hZ_meas.mono hℬ le_rfl
  have hU_Ico : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → μ (U ⁻¹' Set.Ico a b) = ENNReal.ofReal (b - a) :=
    fun a b h0 h1 ↦ by
      rw [← Measure.map_apply hU_meas measurableSet_Ico, hU_dist, unitIntervalMeasure_Ico h0 h1]
  have hU_compl : μ (U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ) = 0 := by
    rw [← Measure.map_apply hU_meas measurableSet_Ico.compl, hU_dist, unitIntervalMeasure_Ico_compl]
  have hle : ∀ N : ℕ, 0 < N → μ {x | U x = Z x} ≤ ENNReal.ofReal (1 / (N : ℝ)) := fun N hN ↦ by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let piece : Fin N → Set Ω := fun j ↦
      U ⁻¹' Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ)) ∩
        Z ⁻¹' Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ))
    have hsub : {x | U x = Z x} ⊆ U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ ∪ ⋃ j : Fin N, piece j := by
      intro x hx
      by_cases h01 : U x ∈ Set.Ico (0 : ℝ) 1
      · refine Or.inr ?_
        let idx : ℕ := ⌊U x * (N : ℝ)⌋₊
        have hidx : idx < N := by
          rw [Nat.floor_lt (mul_nonneg h01.1 hNpos.le)]
          calc U x * (N : ℝ) < 1 * (N : ℝ) := mul_lt_mul_of_pos_right h01.2 hNpos
            _ = (N : ℝ) := one_mul _
        refine Set.mem_iUnion.mpr ⟨⟨idx, hidx⟩, ?_⟩
        have hmem : U x ∈ Set.Ico ((idx : ℝ) / (N : ℝ)) (((idx : ℝ) + 1) / (N : ℝ)) := by
          refine ⟨(div_le_iff₀ hNpos).mpr (Nat.floor_le (mul_nonneg h01.1 hNpos.le)),
            (lt_div_iff₀ hNpos).mpr (Nat.lt_floor_add_one _)⟩
        refine ⟨hmem, ?_⟩
        change Z x ∈ Set.Ico ((idx : ℝ) / (N : ℝ)) (((idx : ℝ) + 1) / (N : ℝ))
        have hEq : U x = Z x := hx
        rwa [← hEq]
      · exact Or.inl h01
    have hInd := (Indep_iff _ _ μ).mp hU_indep
    calc μ {x | U x = Z x}
        ≤ μ (U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ ∪ ⋃ j : Fin N, piece j) := measure_mono hsub
      _ ≤ μ (U ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ) + μ (⋃ j : Fin N, piece j) := measure_union_le _ _
      _ = μ (⋃ j : Fin N, piece j) := by rw [hU_compl, zero_add]
      _ ≤ ∑ j : Fin N, μ (piece j) := measure_iUnion_fintype_le μ piece
      _ = ∑ j : Fin N, ENNReal.ofReal (1 / (N : ℝ)) *
            μ (Z ⁻¹' Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hInd _ _ ⟨_, measurableSet_Ico, rfl⟩ (hZ_meas measurableSet_Ico),
            hU_Ico _ _ (by positivity)
              ((div_le_one hNpos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))]
          congr 2; ring
      _ = ENNReal.ofReal (1 / (N : ℝ)) *
            ∑ j : Fin N,
              μ (Z ⁻¹' Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (1 / (N : ℝ)) * 1 := by
          gcongr
          have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin N ↦
              Z ⁻¹' Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ))) := by
            intro j₁ j₂ hne
            rw [Function.onFun, Set.disjoint_left]
            intro x h1 h2
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have h3 : ((j₁.val : ℝ) + 1) / (N : ℝ) ≤ (j₂.val : ℝ) / (N : ℝ) := by
                gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
              linarith [h1.2, h2.1]
            · have h3 : ((j₂.val : ℝ) + 1) / (N : ℝ) ≤ (j₁.val : ℝ) / (N : ℝ) := by
                gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
              linarith [h2.2, h1.1]
          have hU := measure_iUnion (μ := μ) hdisj (fun j ↦ hZ_amb measurableSet_Ico)
          rw [tsum_fintype] at hU
          rw [← hU]
          exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      _ = ENNReal.ofReal (1 / (N : ℝ)) := mul_one _
  have hreal_le : (μ {x | U x = Z x}).toReal ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle (N + 1) (Nat.succ_pos N))
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h1
    linarith
  have htoReal0 : (μ {x | U x = Z x}).toReal = 0 :=
    le_antisymm hreal_le ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top _ _)

/-! ### Clean rational conditional CDF and quantile helpers -/

private lemma exists_clean_condCDF {Ω : Type*}
    {ℳ ℬ ℒ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hℬℒ : ℬ ≤ ℒ) (hℒ : ℒ ≤ mΩ)
    {Y : Ω → ℝ} (hY_meas : Measurable[ℒ] Y) (hY_bdd : ∀ x, Y x ∈ Set.Icc (0 : ℝ) 1)
    (hCDF : ∀ q : ℚ, ∃ F₀ : Ω → ℝ, Measurable[ℳ] F₀ ∧
      F₀ =ᵐ[μ] μ[(Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) | ℬ]) :
    ∃ F₁ : ℚ → Ω → ℝ,
      (∀ q : ℚ, Measurable[ℳ] (F₁ q)) ∧
      (∀ q : ℚ, F₁ q =ᵐ[μ] μ[(Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) | ℬ]) ∧
      (∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x) ∧
      (∀ x (q : ℚ), q < 0 → F₁ q x = 0) ∧
      (∀ x, F₁ 1 x = 1) := by
  classical
  have hℬ : ℬ ≤ mΩ := hℬℒ.trans hℒ
  have hY_amb : Measurable Y := hY_meas.mono hℒ le_rfl
  choose F₀ hF₀_meas hF₀_ae using hCDF
  have hP1 : ∀ q : ℚ, ∀ᵐ x ∂μ, 0 ≤ F₀ q x ∧ F₀ q x ≤ 1 := fun q ↦ by
    have hInt : Integrable ((Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (hY_amb measurableSet_Iic)
    have h0 : 0 ≤ᵐ[μ] μ[(Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) | ℬ] :=
      condExp_nonneg (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Y ⁻¹' Set.Iic (q : ℝ) <;> simp [hx])
    have h1 : μ[(Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) | ℬ] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      have hle : (Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) ≤ᵐ[μ] fun _ ↦ (1 : ℝ) :=
        Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Y ⁻¹' Set.Iic (q : ℝ) <;> simp [hx]
      have hmono := condExp_mono hInt (integrable_const (1 : ℝ)) hle (m := ℬ)
      rwa [condExp_const hℬ (1 : ℝ)] at hmono
    filter_upwards [hF₀_ae q, h0, h1] with x hxeq hx0 hx1
    exact ⟨hxeq.symm ▸ hx0, hxeq.symm ▸ hx1⟩
  have hP2 : ∀ p : ℚ × ℚ, ∀ᵐ x ∂μ, p.1 ≤ p.2 → F₀ p.1 x ≤ F₀ p.2 x := fun ⟨q₁, q₂⟩ ↦ by
    by_cases hle : q₁ ≤ q₂
    · have hInt1 : Integrable ((Y ⁻¹' Set.Iic (q₁ : ℝ)).indicator (1 : Ω → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator (hY_amb measurableSet_Iic)
      have hInt2 : Integrable ((Y ⁻¹' Set.Iic (q₂ : ℝ)).indicator (1 : Ω → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator (hY_amb measurableSet_Iic)
      have hmono := condExp_mono hInt1 hInt2 (Eventually.of_forall fun x ↦ by
        by_cases h1 : Y x ≤ (q₁ : ℝ)
        · have h2 : Y x ≤ (q₂ : ℝ) := h1.trans (by exact_mod_cast hle)
          simp [h1, h2]
        · by_cases h2 : Y x ≤ (q₂ : ℝ) <;> simp [h1, h2]) (m := ℬ)
      filter_upwards [hF₀_ae q₁, hF₀_ae q₂, hmono] with x h1 h2 hm _
      rw [h1, h2]; exact hm
    · exact Eventually.of_forall fun _ h ↦ (hle h).elim
  have hP3_neg : ∀ q : ℚ, ∀ᵐ x ∂μ, q < 0 → F₀ q x = 0 := fun q ↦ by
    by_cases hq : q < 0
    · have hempty : (Y ⁻¹' Set.Iic (q : ℝ)) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        have hqr : (q : ℝ) < 0 := by exact_mod_cast hq
        linarith [(hY_bdd x).1]
      filter_upwards [hF₀_ae q] with x hx _
      rw [hx, hempty, Set.indicator_empty]
      have hc : μ[(fun _ : Ω ↦ (0 : ℝ)) | ℬ] = fun _ ↦ (0 : ℝ) := condExp_const hℬ (0 : ℝ)
      exact congrFun hc x
    · exact Eventually.of_forall fun _ h ↦ (hq h).elim
  have hP3_one : ∀ᵐ x ∂μ, F₀ 1 x = 1 := by
    have huniv : (Y ⁻¹' Set.Iic ((1 : ℚ) : ℝ)) = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      have := (hY_bdd x).2; push_cast; linarith
    filter_upwards [hF₀_ae 1] with x hx
    rw [hx, huniv, Set.indicator_univ]
    have hc : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℬ] = fun _ ↦ (1 : ℝ) := condExp_const hℬ (1 : ℝ)
    exact congrFun hc x
  let Ggood : Set Ω :=
    (⋂ q : ℚ, {x | 0 ≤ F₀ q x ∧ F₀ q x ≤ 1}) ∩
    (⋂ p : ℚ × ℚ, {x | p.1 ≤ p.2 → F₀ p.1 x ≤ F₀ p.2 x}) ∩
    ((⋂ q : ℚ, {x | q < 0 → F₀ q x = 0}) ∩ {x | F₀ 1 x = 1})
  have hGgood_meas : MeasurableSet[ℳ] Ggood := by
    refine ((MeasurableSet.iInter fun q ↦
        (measurableSet_le measurable_const (hF₀_meas q)).inter
          (measurableSet_le (hF₀_meas q) measurable_const)).inter
      (MeasurableSet.iInter fun p ↦ by
        by_cases hle : p.1 ≤ p.2
        · simpa only [hle, true_implies] using measurableSet_le (hF₀_meas p.1) (hF₀_meas p.2)
        · simpa only [hle, false_implies, Set.ofPred_true] using
            (MeasurableSet.univ : MeasurableSet[ℳ] Set.univ))).inter
      ((MeasurableSet.iInter fun q ↦ by
        by_cases hq : q < 0
        · simpa only [hq, true_implies] using
            measurableSet_eq_fun (hF₀_meas q) measurable_const
        · simpa only [hq, false_implies, Set.ofPred_true] using
            (MeasurableSet.univ : MeasurableSet[ℳ] Set.univ)).inter
        (measurableSet_eq_fun (hF₀_meas 1) measurable_const))
  have hGgood_ae : ∀ᵐ x ∂μ, x ∈ Ggood := by
    have h1 : ∀ᵐ x ∂μ, x ∈ ⋂ q : ℚ, {x | 0 ≤ F₀ q x ∧ F₀ q x ≤ 1} := by
      filter_upwards [ae_all_iff.mpr hP1] with x hx; exact Set.mem_iInter.mpr hx
    have h2 : ∀ᵐ x ∂μ, x ∈ ⋂ p : ℚ × ℚ, {x | p.1 ≤ p.2 → F₀ p.1 x ≤ F₀ p.2 x} := by
      filter_upwards [ae_all_iff.mpr hP2] with x hx; exact Set.mem_iInter.mpr hx
    have h3 : ∀ᵐ x ∂μ, x ∈ ⋂ q : ℚ, {x | q < 0 → F₀ q x = 0} := by
      filter_upwards [ae_all_iff.mpr hP3_neg] with x hx; exact Set.mem_iInter.mpr hx
    filter_upwards [h1, h2, h3, hP3_one] with x hx1 hx2 hx3 hx3'
    exact ⟨⟨hx1, hx2⟩, ⟨hx3, hx3'⟩⟩
  refine ⟨fun q x ↦ if x ∈ Ggood then F₀ q x else if (0 : ℚ) ≤ q then 1 else 0,
    fun q ↦ Measurable.ite hGgood_meas (hF₀_meas q) measurable_const,
    fun q ↦ by filter_upwards [hGgood_ae, hF₀_ae q] with x hxg hxq; simp [hxg, hxq],
    fun q x ↦ by
      by_cases hx : x ∈ Ggood
      · simp only [hx, ↓reduceIte]; exact Set.mem_iInter.mp hx.1.1 q
      · simp only [hx, ↓reduceIte]; by_cases hq : (0 : ℚ) ≤ q <;> simp [hq],
    fun x {q₁ q₂} hle ↦ by
      by_cases hx : x ∈ Ggood
      · simp only [hx, ↓reduceIte]; exact Set.mem_iInter.mp hx.1.2 (q₁, q₂) hle
      · simp only [hx, ↓reduceIte]
        by_cases h1 : (0 : ℚ) ≤ q₁
        · have h2 : (0 : ℚ) ≤ q₂ := h1.trans hle; simp [h1, h2]
        · by_cases h2 : (0 : ℚ) ≤ q₂ <;> simp [h1, h2],
    fun x q hq ↦ by
      by_cases hx : x ∈ Ggood
      · simp only [hx, ↓reduceIte]; exact Set.mem_iInter.mp hx.2.1 q hq
      · have hnot : ¬ (0 : ℚ) ≤ q := not_le.mpr hq; simp [hx, hnot],
    fun x ↦ by
      by_cases hx : x ∈ Ggood
      · simp only [hx, ↓reduceIte]; exact hx.2.2
      · simp [hx]⟩

/-- Upper dyadic rational approximation `qPlus n y ∈ (y, y + 2⁻ⁿ]`. -/
private def qPlus (n : ℕ) (y : ℝ) : ℚ :=
  ((⌊(2 : ℝ) ^ n * y⌋ + 1 : ℤ) : ℚ) / (2 : ℚ) ^ n

/-- Lower dyadic rational approximation `qMinus n y ∈ [y - 2⁻ⁿ, y)`. -/
private def qMinus (n : ℕ) (y : ℝ) : ℚ :=
  ((⌈(2 : ℝ) ^ n * y⌉ - 1 : ℤ) : ℚ) / (2 : ℚ) ^ n

private lemma qPlus_gt (n : ℕ) (y : ℝ) : y < (qPlus n y : ℝ) := by
  dsimp only [qPlus]; push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [lt_div_iff₀' hpos]
  exact Int.lt_floor_add_one _

private lemma qPlus_le (n : ℕ) (y : ℝ) : (qPlus n y : ℝ) ≤ y + ((2 : ℝ) ^ n)⁻¹ := by
  dsimp only [qPlus]; push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfl : (⌊(2 : ℝ) ^ n * y⌋ : ℝ) ≤ (2 : ℝ) ^ n * y := Int.floor_le _
  rw [div_le_iff₀' hpos, mul_add, mul_inv_cancel₀ hpos.ne']
  linarith

private lemma qPlus_anti (n : ℕ) (y : ℝ) : qPlus (n + 1) y ≤ qPlus n y := by
  dsimp only [qPlus]
  have hfl : ⌊(2 : ℝ) ^ (n + 1) * y⌋ ≤ 2 * ⌊(2 : ℝ) ^ n * y⌋ + 1 := by
    have h1 : (2 : ℝ) ^ (n + 1) * y < 2 * (⌊(2 : ℝ) ^ n * y⌋ : ℝ) + 2 := by
      have hlt := Int.lt_floor_add_one ((2 : ℝ) ^ n * y)
      rw [pow_succ']; linarith
    have h2 : ⌊(2 : ℝ) ^ (n + 1) * y⌋ < 2 * ⌊(2 : ℝ) ^ n * y⌋ + 2 := by
      rw [Int.floor_lt]; push_cast; exact h1
    omega
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (n + 1) := by positivity
  have hpow : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := by rw [pow_succ']
  rw [div_le_div_iff₀ hpos (by positivity), hpow]
  have hcast : ((⌊(2 : ℝ) ^ (n + 1) * y⌋ : ℚ) + 1) ≤ 2 * ((⌊(2 : ℝ) ^ n * y⌋ : ℚ) + 1) := by
    have : ⌊(2 : ℝ) ^ (n + 1) * y⌋ + 1 ≤ 2 * (⌊(2 : ℝ) ^ n * y⌋ + 1) := by omega
    exact_mod_cast this
  have h2n : (0 : ℚ) ≤ (2 : ℚ) ^ n := by positivity
  push_cast
  nlinarith

private lemma qMinus_lt (n : ℕ) (y : ℝ) : (qMinus n y : ℝ) < y := by
  dsimp only [qMinus]; push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_lt_iff₀' hpos]
  have hce := Int.ceil_lt_add_one ((2 : ℝ) ^ n * y)
  linarith

private lemma qMinus_ge (n : ℕ) (y : ℝ) : y - ((2 : ℝ) ^ n)⁻¹ ≤ (qMinus n y : ℝ) := by
  dsimp only [qMinus]; push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hce : (2 : ℝ) ^ n * y ≤ (⌈(2 : ℝ) ^ n * y⌉ : ℝ) := Int.le_ceil _
  rw [le_div_iff₀' hpos, mul_sub, mul_inv_cancel₀ hpos.ne']
  linarith

private lemma qMinus_mono (n : ℕ) (y : ℝ) : qMinus n y ≤ qMinus (n + 1) y := by
  dsimp only [qMinus]
  have hce : 2 * ⌈(2 : ℝ) ^ n * y⌉ - 1 ≤ ⌈(2 : ℝ) ^ (n + 1) * y⌉ := by
    have h1 : 2 * (⌈(2 : ℝ) ^ n * y⌉ : ℝ) - 2 < (2 : ℝ) ^ (n + 1) * y := by
      have hlt := Int.ceil_lt_add_one ((2 : ℝ) ^ n * y)
      rw [pow_succ']; linarith
    have h2 : 2 * ⌈(2 : ℝ) ^ n * y⌉ - 2 < ⌈(2 : ℝ) ^ (n + 1) * y⌉ := by
      have : ((2 * ⌈(2 : ℝ) ^ n * y⌉ - 2 : ℤ) : ℝ) < (⌈(2 : ℝ) ^ (n + 1) * y⌉ : ℝ) := by
        push_cast; exact h1.trans_le (Int.le_ceil _)
      exact_mod_cast this
    omega
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (n + 1) := by positivity
  have hpow : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := by rw [pow_succ']
  rw [div_le_div_iff₀ (by positivity) hpos, hpow]
  have hcast : 2 * ((⌈(2 : ℝ) ^ n * y⌉ : ℚ) - 1) ≤ ((⌈(2 : ℝ) ^ (n + 1) * y⌉ : ℚ) - 1) := by
    have : 2 * (⌈(2 : ℝ) ^ n * y⌉ - 1) ≤ ⌈(2 : ℝ) ^ (n + 1) * y⌉ - 1 := by omega
    exact_mod_cast this
  have h2n : (0 : ℚ) ≤ (2 : ℚ) ^ n := by positivity
  push_cast
  nlinarith

private lemma measurable_prod_comp {α β γ : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    {F : β × γ → ℝ} (hF : Measurable F)
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ F (f x, g x)) :=
  hF.comp (hf.prodMk hg)

private lemma measurable_qPlus (n : ℕ) : Measurable (qPlus n) := by
  have hfl : Measurable (fun y : ℝ ↦ ⌊(2 : ℝ) ^ n * y⌋) :=
    Int.measurable_floor.comp (measurable_const.mul measurable_id)
  have hd : Measurable (fun k : ℤ ↦ ((k + 1 : ℤ) : ℚ) / (2 : ℚ) ^ n) := Measurable.of_discrete
  exact hd.comp hfl

private lemma measurable_qMinus (n : ℕ) : Measurable (qMinus n) := by
  have hce : Measurable (fun y : ℝ ↦ ⌈(2 : ℝ) ^ n * y⌉) :=
    Int.measurable_ceil.comp (measurable_const.mul measurable_id)
  have hd : Measurable (fun k : ℤ ↦ ((k - 1 : ℤ) : ℚ) / (2 : ℚ) ^ n) := Measurable.of_discrete
  exact hd.comp hce

private def cdfRight {Ω : Type*} (F₁ : ℚ → Ω → ℝ) (x : Ω) (y : ℝ) : ℝ :=
  ⨅ n : ℕ, F₁ (qPlus n y) x

private def cdfLeft {Ω : Type*} (F₁ : ℚ → Ω → ℝ) (x : Ω) (y : ℝ) : ℝ :=
  ⨆ n : ℕ, F₁ (qMinus n y) x

private def cdfQuantileEn {Ω : Type*} (F₁ : ℚ → Ω → ℝ) (x : Ω) (u : ℝ) : ℝ≥0∞ :=
  ⨅ q : Set.Icc (-1 : ℚ) 1,
    if u ≤ F₁ q.val x then ENNReal.ofReal ((q.val : ℝ) + 1) else ENNReal.ofReal 2

private def cdfQuantile {Ω : Type*} (F₁ : ℚ → Ω → ℝ) (x : Ω) (u : ℝ) : ℝ :=
  (cdfQuantileEn F₁ x u).toReal - 1

private lemma cdfRight_tendsto {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x) (x : Ω) (y : ℝ) :
    Tendsto (fun n ↦ F₁ (qPlus n y) x) atTop (𝓝 (cdfRight F₁ x y)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ hF₁_mono x (qPlus_anti n y))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (hF₁_bdd _ x).1⟩

private lemma cdfLeft_tendsto {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x) (x : Ω) (y : ℝ) :
    Tendsto (fun n ↦ F₁ (qMinus n y) x) atTop (𝓝 (cdfLeft F₁ x y)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ hF₁_mono x (qMinus_mono n y))
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hF₁_bdd _ x).2⟩

private lemma cdfRight_le_rat {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (x : Ω) (y : ℝ) (q : ℚ) (hyq : y < (q : ℝ)) :
    cdfRight F₁ x y ≤ F₁ q x := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hyq) (by norm_num : (1 / 2 : ℝ) < 1)
  have hinv : ((2 : ℝ) ^ n)⁻¹ < (q : ℝ) - y := by simpa only [one_div, inv_pow] using hn
  have hqle : qPlus n y ≤ q := by
    have hreal : (qPlus n y : ℝ) ≤ (q : ℝ) := (qPlus_le n y).trans (by linarith)
    exact_mod_cast hreal
  exact (ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact (hF₁_bdd _ x).1⟩ n).trans (hF₁_mono x hqle)

private lemma cdfRight_ge_rat {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (x : Ω) (y : ℝ) (q : ℚ) (hqy : (q : ℝ) ≤ y) :
    F₁ q x ≤ cdfRight F₁ x y :=
  le_ciInf fun n ↦ hF₁_mono x (by exact_mod_cast (hqy.trans_lt (qPlus_gt n y)).le)

private lemma cdfLeft_ge_rat {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (x : Ω) (y : ℝ) (q : ℚ) (hqy : (q : ℝ) < y) :
    F₁ q x ≤ cdfLeft F₁ x y := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hqy) (by norm_num : (1 / 2 : ℝ) < 1)
  have hinv : ((2 : ℝ) ^ n)⁻¹ < y - (q : ℝ) := by simpa only [one_div, inv_pow] using hn
  have hqle : q ≤ qMinus n y := by
    have hreal : (q : ℝ) ≤ (qMinus n y : ℝ) :=
      le_trans (show (q : ℝ) ≤ y - ((2 : ℝ) ^ n)⁻¹ by linarith) (qMinus_ge n y)
    exact_mod_cast hreal
  exact (hF₁_mono x hqle).trans
    (le_ciSup (f := fun m ↦ F₁ (qMinus m y) x) ⟨1, by rintro _ ⟨m, rfl⟩; exact (hF₁_bdd _ x).2⟩ n)

private lemma cdfLeft_le_cdfRight {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x) (x : Ω) (y : ℝ) :
    cdfLeft F₁ x y ≤ cdfRight F₁ x y :=
  ciSup_le fun m ↦ le_ciInf fun n ↦
    hF₁_mono x (by exact_mod_cast ((qMinus_lt m y).trans (qPlus_gt n y)).le)

private lemma cdfRight_bdd {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1) (x : Ω) (y : ℝ) :
    cdfRight F₁ x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_ciInf fun n ↦ (hF₁_bdd _ x).1,
   (ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact (hF₁_bdd _ x).1⟩ 0).trans (hF₁_bdd _ x).2⟩

private lemma cdfLeft_bdd {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1) (x : Ω) (y : ℝ) :
    cdfLeft F₁ x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(hF₁_bdd _ x).1.trans
    (le_ciSup (f := fun m ↦ F₁ (qMinus m y) x) ⟨1, by rintro _ ⟨m, rfl⟩; exact (hF₁_bdd _ x).2⟩ 0),
   ciSup_le fun n ↦ (hF₁_bdd _ x).2⟩

private lemma cdfRight_one {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (hF₁_one : ∀ x, F₁ 1 x = 1) (x : Ω) :
    cdfRight F₁ x 1 = 1 := by
  have h1 := hF₁_one x
  exact le_antisymm (cdfRight_bdd hF₁_bdd x 1).2
    (h1 ▸ cdfRight_ge_rat hF₁_mono x 1 1 (by push_cast; rfl))

private lemma measurable_F1_prod {Ω : Type*} {ℳ : MeasurableSpace Ω} {F₁ : ℚ → Ω → ℝ}
    (hF₁_meas : ∀ q : ℚ, Measurable[ℳ] (F₁ q)) :
    Measurable[@Prod.instMeasurableSpace _ _ ℳ inferInstance]
      (fun p : Ω × ℚ ↦ F₁ p.2 p.1) := by
  intro s hs
  have hEq : (fun p : Ω × ℚ ↦ F₁ p.2 p.1) ⁻¹' s = ⋃ q : ℚ, (F₁ q ⁻¹' s) ×ˢ {q} := by
    ext ⟨x, q⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨q, h, rfl⟩, fun ⟨r, hr, hqr⟩ ↦ hqr ▸ hr⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun q ↦ (hF₁_meas q hs).prod (measurableSet_singleton q)

private lemma measurable_cdfRight {Ω : Type*} {ℳ : MeasurableSpace Ω} {F₁ : ℚ → Ω → ℝ}
    (hF₁_meas : ∀ q : ℚ, Measurable[ℳ] (F₁ q)) :
    Measurable[@Prod.instMeasurableSpace _ _ ℳ inferInstance]
      (Function.uncurry (cdfRight F₁)) :=
  Measurable.iInf fun n ↦
    (measurable_F1_prod hF₁_meas).comp
      (Measurable.prodMk (@measurable_fst _ _ ℳ inferInstance)
        ((measurable_qPlus n).comp (@measurable_snd _ _ ℳ inferInstance)))

private lemma measurable_cdfLeft {Ω : Type*} {ℳ : MeasurableSpace Ω} {F₁ : ℚ → Ω → ℝ}
    (hF₁_meas : ∀ q : ℚ, Measurable[ℳ] (F₁ q)) :
    Measurable[@Prod.instMeasurableSpace _ _ ℳ inferInstance]
      (Function.uncurry (cdfLeft F₁)) :=
  Measurable.iSup fun n ↦
    (measurable_F1_prod hF₁_meas).comp
      (Measurable.prodMk (@measurable_fst _ _ ℳ inferInstance)
        ((measurable_qMinus n).comp (@measurable_snd _ _ ℳ inferInstance)))

private lemma measurable_cdfQuantile {Ω : Type*} {ℳ : MeasurableSpace Ω} {F₁ : ℚ → Ω → ℝ}
    (hF₁_meas : ∀ q : ℚ, Measurable[ℳ] (F₁ q)) :
    Measurable[@Prod.instMeasurableSpace _ _ ℳ inferInstance]
      (Function.uncurry (cdfQuantile F₁)) := by
  have hQen : Measurable[@Prod.instMeasurableSpace _ _ ℳ inferInstance]
      (Function.uncurry (cdfQuantileEn F₁)) := by
    refine Measurable.iInf fun q ↦ ?_
    have hset : MeasurableSet[@Prod.instMeasurableSpace _ _ ℳ inferInstance]
        {p : Ω × ℝ | p.2 ≤ F₁ q.val p.1} :=
      measurableSet_le (@measurable_snd _ _ ℳ inferInstance)
        ((hF₁_meas q.val).comp (@measurable_fst _ _ ℳ inferInstance))
    exact Measurable.ite hset measurable_const measurable_const
  exact hQen.ennreal_toReal.sub measurable_const

private lemma cdfQuantile_le_rat {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (x : Ω) (u : ℝ) (q : ℚ) (hq : q ∈ Set.Icc (-1 : ℚ) 1) (hu : u ≤ F₁ q x) :
    cdfQuantile F₁ x u ≤ (q : ℝ) := by
  dsimp only [cdfQuantile]
  have hle : cdfQuantileEn F₁ x u ≤ ENNReal.ofReal ((q : ℝ) + 1) := by
    calc cdfQuantileEn F₁ x u
        ≤ if u ≤ F₁ q x then ENNReal.ofReal ((q : ℝ) + 1) else ENNReal.ofReal 2 :=
          iInf_le (fun r : Set.Icc (-1 : ℚ) 1 ↦
            if u ≤ F₁ r.val x then ENNReal.ofReal ((r.val : ℝ) + 1) else ENNReal.ofReal 2) ⟨q, hq⟩
      _ = ENNReal.ofReal ((q : ℝ) + 1) := by simp [hu]
  have hnn : 0 ≤ (q : ℝ) + 1 := by
    have : (-1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
    linarith
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hnn] at htr
  linarith

private lemma cdfQuantile_lt_rat {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (hF₁_one : ∀ x, F₁ 1 x = 1)
    (x : Ω) (u : ℝ) (q : ℚ) (hu1 : u ≤ 1) (hlt : cdfQuantile F₁ x u < (q : ℝ)) :
    u ≤ F₁ q x := by
  by_cases hq1 : (1 : ℚ) ≤ q
  · exact hu1.trans ((hF₁_one x).symm.trans_le (hF₁_mono x hq1))
  · have hqle1 : q ≤ 1 := le_of_not_ge hq1
    have hqgt_neg1 : (-1 : ℝ) < (q : ℝ) := by
      have hge : (-1 : ℝ) ≤ cdfQuantile F₁ x u := by
        dsimp only [cdfQuantile]; linarith [ENNReal.toReal_nonneg (a := cdfQuantileEn F₁ x u)]
      linarith
    have hle2 : cdfQuantileEn F₁ x u ≤ ENNReal.ofReal 2 := by
      refine (iInf_le _ ⟨1, by norm_num, le_rfl⟩).trans ?_
      by_cases h : u ≤ F₁ 1 x
      · simp only [h, ↓reduceIte]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      · simp [h]
    have hlt_en : cdfQuantileEn F₁ x u < ENNReal.ofReal ((q : ℝ) + 1) := by
      have hne_top : cdfQuantileEn F₁ x u ≠ ∞ := (hle2.trans_lt ENNReal.ofReal_lt_top).ne
      have h1 : (cdfQuantileEn F₁ x u).toReal < (q : ℝ) + 1 := by
        dsimp only [cdfQuantile] at hlt; linarith
      rwa [← ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith)]
    rcases iInf_lt_iff.mp hlt_en with ⟨⟨r, hr⟩, hrl⟩
    by_cases hur : u ≤ F₁ r x
    · simp only [hur, ↓reduceIte] at hrl
      have hr_lt_q : (r : ℝ) + 1 < (q : ℝ) + 1 :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hrl
      have hrq : r ≤ q := by exact_mod_cast (by linarith : (r : ℝ) ≤ (q : ℝ))
      exact hur.trans (hF₁_mono x hrq)
    · simp only [hur, ↓reduceIte] at hrl
      have h2lt : (2 : ℝ) < (q : ℝ) + 1 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hrl
      have : (q : ℝ) ≤ 1 := by exact_mod_cast hqle1
      linarith

private lemma cdfQuantile_le_iff {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (hF₁_one : ∀ x, F₁ 1 x = 1)
    (x : Ω) {u y : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    cdfQuantile F₁ x u ≤ y ↔ u ≤ cdfRight F₁ x y := by
  constructor
  · intro hle
    by_cases hy1 : y = 1
    · rw [hy1, cdfRight_one hF₁_bdd hF₁_mono hF₁_one x]; exact hu.2
    · refine le_ciInf fun n ↦ ?_
      exact cdfQuantile_lt_rat hF₁_mono hF₁_one x u (qPlus n y) hu.2
        (lt_of_le_of_lt hle (qPlus_gt n y))
  · intro huF
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hy1 : y = 1
    · have hq1 : cdfQuantile F₁ x u ≤ 1 := by
        simpa using cdfQuantile_le_rat x u 1 ⟨by norm_num, le_rfl⟩ (by rw [hF₁_one x]; exact hu.2)
      linarith
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
        (show y < min 1 (y + ε) from lt_min (lt_of_le_of_ne hy.2 hy1) (by linarith))
      have hrQ : r ∈ Set.Icc (-1 : ℚ) 1 :=
        ⟨by exact_mod_cast (by linarith [hy.1] : (-1 : ℝ) ≤ (r : ℝ)),
         by exact_mod_cast (hr2.trans_le (min_le_left _ _)).le⟩
      have hur : u ≤ F₁ r x := huF.trans (cdfRight_le_rat hF₁_bdd hF₁_mono x y r hr1)
      exact (cdfQuantile_le_rat x u r hrQ hur).trans (hr2.trans_le (min_le_right _ _)).le

private lemma cdfQuantile_lt_imp {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (hF₁_one : ∀ x, F₁ 1 x = 1)
    (x : Ω) {u y : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hlt : cdfQuantile F₁ x u < y) :
    u ≤ cdfLeft F₁ x y := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
  exact (cdfQuantile_lt_rat hF₁_mono hF₁_one x u r hu.2 hr1).trans
    (cdfLeft_ge_rat hF₁_bdd hF₁_mono x y r hr2)

private lemma cdfQuantile_pos_Icc {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (hF₁_neg : ∀ x (q : ℚ), q < 0 → F₁ q x = 0)
    (hF₁_one : ∀ x, F₁ 1 x = 1)
    (x : Ω) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    cdfQuantile F₁ x u ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, by
    simpa using cdfQuantile_le_rat x u 1 ⟨by norm_num, le_rfl⟩ (by rw [hF₁_one x]; exact hu1)⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hneg
  have hle : u ≤ F₁ r x := cdfQuantile_lt_rat hF₁_mono hF₁_one x u r hu1 hr1
  have h0 : F₁ r x = 0 := hF₁_neg x r (by exact_mod_cast hr2)
  linarith

private lemma cdfLeft_quantile_le {Ω : Type*} {F₁ : ℚ → Ω → ℝ}
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (hF₁_neg : ∀ x (q : ℚ), q < 0 → F₁ q x = 0)
    (hF₁_one : ∀ x, F₁ 1 x = 1)
    (x : Ω) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    cdfLeft F₁ x (cdfQuantile F₁ x u) ≤ u := by
  refine ciSup_le fun n ↦ ?_
  by_contra hgt
  push Not at hgt
  have hq_lt : (qMinus n (cdfQuantile F₁ x u) : ℝ) < cdfQuantile F₁ x u :=
    qMinus_lt n (cdfQuantile F₁ x u)
  have hq_ge : (-1 : ℚ) ≤ qMinus n (cdfQuantile F₁ x u) := by
    by_contra hlt
    push Not at hlt
    have h0 : F₁ (qMinus n (cdfQuantile F₁ x u)) x = 0 := hF₁_neg x _ (by linarith)
    linarith
  have hq_le1 : qMinus n (cdfQuantile F₁ x u) ≤ 1 := by
    have : (qMinus n (cdfQuantile F₁ x u) : ℝ) ≤ 1 :=
      hq_lt.le.trans (cdfQuantile_pos_Icc hF₁_mono hF₁_neg hF₁_one x hu0 hu1).2
    exact_mod_cast this
  have hQle := cdfQuantile_le_rat x u (qMinus n (cdfQuantile F₁ x u)) ⟨hq_ge, hq_le1⟩ hgt.le
  linarith

/-! ### Conditional indicator integration against `cdfRight` and `cdfLeft` -/

private lemma cond_indicator_rat_eq {Ω : Type*}
    {ℳ ℬ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hℳℬ : ℳ ≤ ℬ) (hℬ : ℬ ≤ mΩ)
    {Y : Ω → ℝ} (hY_amb : Measurable Y)
    {F₁ : ℚ → Ω → ℝ}
    (hF₁_meas : ∀ q : ℚ, Measurable[ℳ] (F₁ q))
    (hF₁_ae : ∀ q : ℚ, F₁ q =ᵐ[μ] μ[(Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) | ℬ])
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (qfn : ℝ → ℚ) (hqfn : Measurable qfn) (Z h : Ω → ℝ) (A : Set Ω)
    (hZ_m : Measurable[ℬ] Z) (hh_m : Measurable[ℬ] h) (hh_b : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (hA_m : MeasurableSet[ℬ] A) :
    ∫ x in A, h x * ({x | Y x ≤ (qfn (Z x) : ℝ)}).indicator (1 : Ω → ℝ) x ∂μ =
      ∫ x in A, h x * F₁ (qfn (Z x)) x ∂μ := by
  have hℳ : ℳ ≤ mΩ := hℳℬ.trans hℬ
  have hZ_amb : Measurable Z := hZ_m.mono hℬ le_rfl
  have hh_amb : Measurable h := hh_m.mono hℬ le_rfl
  let piece : ℚ → Set Ω := fun r ↦ A ∩ (fun x ↦ qfn (Z x)) ⁻¹' {r}
  have hpiece_m : ∀ r : ℚ, MeasurableSet[ℬ] (piece r) := fun r ↦
    hA_m.inter ((hqfn.comp hZ_m) (measurableSet_singleton r))
  have hpiece_amb : ∀ r : ℚ, MeasurableSet (piece r) := fun r ↦ hℬ _ (hpiece_m r)
  have hpiece_disj : Pairwise (Function.onFun Disjoint piece) := fun r₁ r₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hpiece_union : A = ⋃ r : ℚ, piece r := by
    ext x
    simp only [Set.mem_iUnion, piece, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨qfn (Z x), hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hIntL : Integrable (fun x ↦ h x *
      ({x | Y x ≤ (qfn (Z x) : ℝ)}).indicator (1 : Ω → ℝ) x) μ := by
    have hset : MeasurableSet {x | Y x ≤ (qfn (Z x) : ℝ)} :=
      measurableSet_le hY_amb (Measurable.of_discrete.comp (hqfn.comp hZ_amb))
    refine Integrable.of_bound
      (hh_amb.mul (measurable_const.indicator hset)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_b x).1]
    by_cases hx : Y x ≤ (qfn (Z x) : ℝ) <;> simp [hx, (hh_b x).2]
  have hIntR : Integrable (fun x ↦ h x * F₁ (qfn (Z x)) x) μ := by
    have hF1q : Measurable (fun x ↦ F₁ (qfn (Z x)) x) :=
      @measurable_prod_comp Ω Ω ℚ mΩ ℳ inferInstance _ (measurable_F1_prod hF₁_meas) id _
        ((@measurable_id Ω ℳ).mono hℳ le_rfl) (hqfn.comp hZ_amb)
    refine Integrable.of_bound (hh_amb.mul hF1q).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_b x).1, abs_of_nonneg (hF₁_bdd _ x).1]
    nlinarith [(hh_b x).1, (hh_b x).2, (hF₁_bdd (qfn (Z x)) x).1, (hF₁_bdd (qfn (Z x)) x).2]
  rw [hpiece_union, integral_iUnion hpiece_amb hpiece_disj hIntL.integrableOn,
    integral_iUnion hpiece_amb hpiece_disj hIntR.integrableOn]
  refine tsum_congr fun r ↦ ?_
  have hEqL : Set.EqOn (fun x ↦ h x * ({x | Y x ≤ (qfn (Z x) : ℝ)}).indicator (1 : Ω → ℝ) x)
      (fun x ↦ h x * (Y ⁻¹' Set.Iic (r : ℝ)).indicator (1 : Ω → ℝ) x) (piece r) := by
    intro x hx
    have hxr : qfn (Z x) = r := hx.2
    by_cases hy : Y x ≤ (r : ℝ)
    · have h1 : x ∈ {y | Y y ≤ (qfn (Z y) : ℝ)} := by simpa [hxr] using hy
      have h2 : x ∈ Y ⁻¹' Set.Iic (r : ℝ) := hy
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : x ∉ {y | Y y ≤ (qfn (Z y) : ℝ)} := by simpa [hxr] using hy
      have h2 : x ∉ Y ⁻¹' Set.Iic (r : ℝ) := hy
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hEqR : Set.EqOn (fun x ↦ h x * F₁ (qfn (Z x)) x)
      (fun x ↦ h x * F₁ r x) (piece r) := by
    intro x hx; have hxr : qfn (Z x) = r := hx.2; simp [hxr]
  rw [setIntegral_congr_fun (hpiece_amb r) hEqL, setIntegral_congr_fun (hpiece_amb r) hEqR]
  have hIntInd : Integrable ((Y ⁻¹' Set.Iic (r : ℝ)).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hY_amb measurableSet_Iic)
  have hIntProd : Integrable (fun x ↦ h x * (Y ⁻¹' Set.Iic (r : ℝ)).indicator (1 : Ω → ℝ) x) μ :=
    Integrable.of_bound (hh_amb.mul (measurable_const.indicator
      (hY_amb measurableSet_Iic))).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_b x).1]
        by_cases hx : Y x ≤ (r : ℝ) <;> simp [hx, (hh_b x).2])
  have hpull : μ[fun x ↦ h x * (Y ⁻¹' Set.Iic (r : ℝ)).indicator (1 : Ω → ℝ) x | ℬ] =ᵐ[μ]
      fun x ↦ h x * F₁ r x := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (hh_m.stronglyMeasurable) hIntProd hIntInd
    filter_upwards [h1, hF₁_ae r] with x hx1 hx2
    change μ[h * (Y ⁻¹' Set.Iic (r : ℝ)).indicator (1 : Ω → ℝ) | ℬ] x = h x * F₁ r x
    rw [hx1, Pi.mul_apply, hx2]
  rw [← setIntegral_condExp hℬ hIntProd (hpiece_m r)]
  exact setIntegral_congr_ae (hpiece_amb r) (hpull.mono fun x hx _ ↦ hx)

private lemma cond_indicator_le_eq {Ω : Type*}
    {ℳ ℬ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hℳℬ : ℳ ≤ ℬ) (hℬ : ℬ ≤ mΩ)
    {Y : Ω → ℝ} (hY_amb : Measurable Y)
    {F₁ : ℚ → Ω → ℝ}
    (hF₁_meas : ∀ q : ℚ, Measurable[ℳ] (F₁ q))
    (hF₁_ae : ∀ q : ℚ, F₁ q =ᵐ[μ] μ[(Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) | ℬ])
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (Z h : Ω → ℝ) (A : Set Ω)
    (hZ_m : Measurable[ℬ] Z) (hh_m : Measurable[ℬ] h) (hh_b : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (hA_m : MeasurableSet[ℬ] A) :
    ∫ x in A, h x * ({x | Y x ≤ Z x}).indicator (1 : Ω → ℝ) x ∂μ =
      ∫ x in A, h x * cdfRight F₁ x (Z x) ∂μ := by
  have hℳ : ℳ ≤ mΩ := hℳℬ.trans hℬ
  have hZ_amb : Measurable Z := hZ_m.mono hℬ le_rfl
  have hh_amb : Measurable h := hh_m.mono hℬ le_rfl
  have htendL : Tendsto (fun n ↦ ∫ x in A,
      h x * ({x | Y x ≤ (qPlus n (Z x) : ℝ)}).indicator (1 : Ω → ℝ) x ∂μ) atTop
      (𝓝 (∫ x in A, h x * ({x | Y x ≤ Z x}).indicator (1 : Ω → ℝ) x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ integrableOn_const ?_ ?_
    · intro n
      have hset : MeasurableSet {x | Y x ≤ (qPlus n (Z x) : ℝ)} :=
        measurableSet_le hY_amb (Measurable.of_discrete.comp ((measurable_qPlus n).comp hZ_amb))
      exact (hh_amb.mul (measurable_const.indicator hset)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_b x).1]
      by_cases hx : Y x ≤ (qPlus n (Z x) : ℝ) <;> simp [hx, (hh_b x).2]
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hYZ : Y x ≤ Z x
      · have hall : ∀ n, Y x ≤ (qPlus n (Z x) : ℝ) := fun n ↦ hYZ.trans (qPlus_gt n (Z x)).le
        simp only [Set.indicator_of_mem (show x ∈ {x | Y x ≤ Z x} from hYZ), Pi.one_apply, mul_one]
        exact tendsto_const_nhds.congr fun n ↦ by simp [hall n]
      · have hgt : Z x < Y x := lt_of_not_ge hYZ
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hgt) (by norm_num : (1 / 2 : ℝ) < 1)
        have hinv : ((2 : ℝ) ^ N)⁻¹ < Y x - Z x := by simpa only [one_div, inv_pow] using hN
        simp only [Set.indicator_of_notMem (show x ∉ {x | Y x ≤ Z x} from hYZ), mul_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hqlt : (qPlus n (Z x) : ℝ) < Y x := by
          have hpow : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ N)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
          linarith [qPlus_le n (Z x)]
        simp [not_le.mpr hqlt]
  have htendR : Tendsto (fun n ↦ ∫ x in A, h x * F₁ (qPlus n (Z x)) x ∂μ) atTop
      (𝓝 (∫ x in A, h x * cdfRight F₁ x (Z x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ integrableOn_const ?_ ?_
    · intro n
      have hF1q : Measurable (fun x ↦ F₁ (qPlus n (Z x)) x) :=
        @measurable_prod_comp Ω Ω ℚ mΩ ℳ inferInstance _ (measurable_F1_prod hF₁_meas) id _
          ((@measurable_id Ω ℳ).mono hℳ le_rfl) ((measurable_qPlus n).comp hZ_amb)
      exact (hh_amb.mul hF1q).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_b x).1, abs_of_nonneg (hF₁_bdd _ x).1]
      nlinarith [(hh_b x).1, (hh_b x).2,
        (hF₁_bdd (qPlus n (Z x)) x).1, (hF₁_bdd (qPlus n (Z x)) x).2]
    · refine Eventually.of_forall fun x ↦
        (cdfRight_tendsto hF₁_bdd hF₁_mono x (Z x)).const_mul (h x)
  exact tendsto_nhds_unique
    (htendL.congr fun n ↦
      cond_indicator_rat_eq hℳℬ hℬ hY_amb hF₁_meas hF₁_ae hF₁_bdd (qPlus n) (measurable_qPlus n)
        Z h A hZ_m hh_m hh_b hA_m)
    htendR

private lemma cond_indicator_lt_eq {Ω : Type*}
    {ℳ ℬ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hℳℬ : ℳ ≤ ℬ) (hℬ : ℬ ≤ mΩ)
    {Y : Ω → ℝ} (hY_amb : Measurable Y)
    {F₁ : ℚ → Ω → ℝ}
    (hF₁_meas : ∀ q : ℚ, Measurable[ℳ] (F₁ q))
    (hF₁_ae : ∀ q : ℚ, F₁ q =ᵐ[μ] μ[(Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) | ℬ])
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (Z h : Ω → ℝ) (A : Set Ω)
    (hZ_m : Measurable[ℬ] Z) (hh_m : Measurable[ℬ] h) (hh_b : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (hA_m : MeasurableSet[ℬ] A) :
    ∫ x in A, h x * ({x | Y x < Z x}).indicator (1 : Ω → ℝ) x ∂μ =
      ∫ x in A, h x * cdfLeft F₁ x (Z x) ∂μ := by
  have hℳ : ℳ ≤ mΩ := hℳℬ.trans hℬ
  have hZ_amb : Measurable Z := hZ_m.mono hℬ le_rfl
  have hh_amb : Measurable h := hh_m.mono hℬ le_rfl
  have htendL : Tendsto (fun n ↦ ∫ x in A,
      h x * ({x | Y x ≤ (qMinus n (Z x) : ℝ)}).indicator (1 : Ω → ℝ) x ∂μ) atTop
      (𝓝 (∫ x in A, h x * ({x | Y x < Z x}).indicator (1 : Ω → ℝ) x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ integrableOn_const ?_ ?_
    · intro n
      have hset : MeasurableSet {x | Y x ≤ (qMinus n (Z x) : ℝ)} :=
        measurableSet_le hY_amb (Measurable.of_discrete.comp ((measurable_qMinus n).comp hZ_amb))
      exact (hh_amb.mul (measurable_const.indicator hset)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_b x).1]
      by_cases hx : Y x ≤ (qMinus n (Z x) : ℝ) <;> simp [hx, (hh_b x).2]
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hYZ : Y x < Z x
      · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hYZ) (by norm_num : (1 / 2 : ℝ) < 1)
        have hinv : ((2 : ℝ) ^ N)⁻¹ < Z x - Y x := by simpa only [one_div, inv_pow] using hN
        simp only [Set.indicator_of_mem (show x ∈ {x | Y x < Z x} from hYZ), Pi.one_apply, mul_one]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hqge : Y x ≤ (qMinus n (Z x) : ℝ) := by
          have hpow : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ N)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
          linarith [qMinus_ge n (Z x)]
        simp [hqge]
      · have hall : ∀ n, ¬ (Y x ≤ (qMinus n (Z x) : ℝ)) := fun n ↦
          not_le.mpr ((qMinus_lt n (Z x)).trans_le (not_lt.mp hYZ))
        simp only [Set.indicator_of_notMem (show x ∉ {x | Y x < Z x} from hYZ), mul_zero]
        exact tendsto_const_nhds.congr fun n ↦ by simp [hall n]
  have htendR : Tendsto (fun n ↦ ∫ x in A, h x * F₁ (qMinus n (Z x)) x ∂μ) atTop
      (𝓝 (∫ x in A, h x * cdfLeft F₁ x (Z x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ integrableOn_const ?_ ?_
    · intro n
      have hF1q : Measurable (fun x ↦ F₁ (qMinus n (Z x)) x) :=
        @measurable_prod_comp Ω Ω ℚ mΩ ℳ inferInstance _ (measurable_F1_prod hF₁_meas) id _
          ((@measurable_id Ω ℳ).mono hℳ le_rfl) ((measurable_qMinus n).comp hZ_amb)
      exact (hh_amb.mul hF1q).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_b x).1, abs_of_nonneg (hF₁_bdd _ x).1]
      nlinarith [(hh_b x).1, (hh_b x).2,
        (hF₁_bdd (qMinus n (Z x)) x).1, (hF₁_bdd (qMinus n (Z x)) x).2]
    · refine Eventually.of_forall fun x ↦ (cdfLeft_tendsto hF₁_bdd hF₁_mono x (Z x)).const_mul (h x)
  exact tendsto_nhds_unique
    (htendL.congr fun n ↦
      cond_indicator_rat_eq hℳℬ hℬ hY_amb hF₁_meas hF₁_ae hF₁_bdd (qMinus n) (measurable_qMinus n)
        Z h A hZ_m hh_m hh_b hA_m)
    htendR

private lemma transform_inter_Iio_Icc {Ω : Type*}
    {ℳ ℬ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hℳℬ : ℳ ≤ ℬ) (hℬ : ℬ ≤ mΩ)
    {Y W : Ω → ℝ} (hY_amb : Measurable Y) (hY_bdd : ∀ x, Y x ∈ Set.Icc (0 : ℝ) 1)
    (hW_amb : Measurable W) (hW_dist : μ.map W = unitIntervalMeasure)
    (hW_indep : Indep (MeasurableSpace.comap W inferInstance)
      (ℬ ⊔ MeasurableSpace.comap Y inferInstance) μ)
    {F₁ : ℚ → Ω → ℝ}
    (hF₁_meas : ∀ q : ℚ, Measurable[ℳ] (F₁ q))
    (hF₁_ae : ∀ q : ℚ, F₁ q =ᵐ[μ] μ[(Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) | ℬ])
    (hF₁_bdd : ∀ q x, F₁ q x ∈ Set.Icc (0 : ℝ) 1)
    (hF₁_mono : ∀ x {q₁ q₂ : ℚ}, q₁ ≤ q₂ → F₁ q₁ x ≤ F₁ q₂ x)
    (hF₁_neg : ∀ x (q : ℚ), q < 0 → F₁ q x = 0)
    (hF₁_one : ∀ x, F₁ 1 x = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (A : Set Ω) (hA : MeasurableSet[ℬ] A) :
    let U : Ω → ℝ := fun x ↦
      cdfLeft F₁ x (Y x) + W x * (cdfRight F₁ x (Y x) - cdfLeft F₁ x (Y x))
    μ (A ∩ U ⁻¹' Set.Iio t) = ENNReal.ofReal t * μ A := by
  intro U
  have hℳ : ℳ ≤ mΩ := hℳℬ.trans hℬ
  have hW_inCube : ∀ᵐ x ∂μ, W x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [ae_iff]
    have : {x | ¬ W x ∈ Set.Ico (0 : ℝ) 1} = W ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ := rfl
    rw [this, ← Measure.map_apply hW_amb measurableSet_Ico.compl, hW_dist,
      unitIntervalMeasure_Ico_compl]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [ENNReal.ofReal_zero, zero_mul]
    refine measure_mono_null (fun x ⟨_, hxU⟩ ↦ ?_) (ae_iff.mp hW_inCube)
    intro hW01
    have hUge0 : 0 ≤ U x := by
      dsimp only [U]
      have h1 := (cdfLeft_bdd hF₁_bdd x (Y x)).1
      have h2 : 0 ≤ cdfRight F₁ x (Y x) - cdfLeft F₁ x (Y x) :=
        sub_nonneg.mpr (cdfLeft_le_cdfRight hF₁_mono x (Y x))
      nlinarith [hW01.1]
    exact not_lt.mpr hUge0 hxU
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hA_amb : MeasurableSet A := hℬ A hA
  let q₀ : Ω → ℝ := fun x ↦ cdfQuantile F₁ x t
  have hq₀_meas_ℳ : Measurable[ℳ] q₀ :=
    @measurable_prod_comp Ω Ω ℝ ℳ ℳ inferInstance _ (measurable_cdfQuantile hF₁_meas) id _
      (@measurable_id Ω ℳ) (@measurable_const ℝ Ω _ ℳ t)
  have hq₀_meas_ℬ : Measurable[ℬ] q₀ := hq₀_meas_ℳ.mono hℳℬ le_rfl
  have hq₀_amb : Measurable q₀ := hq₀_meas_ℬ.mono hℬ le_rfl
  have hq₀_Icc : ∀ x, q₀ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    cdfQuantile_pos_Icc hF₁_mono hF₁_neg hF₁_one x htpos ht.2
  have hF_q₀_ge : ∀ x, t ≤ cdfRight F₁ x (q₀ x) := fun x ↦
    (cdfQuantile_le_iff hF₁_bdd hF₁_mono hF₁_one x ht (hq₀_Icc x)).mp le_rfl
  have hFminus_q₀_le : ∀ x, cdfLeft F₁ x (q₀ x) ≤ t := fun x ↦
    cdfLeft_quantile_le hF₁_mono hF₁_neg hF₁_one x htpos ht.2
  let p : Ω → ℝ := fun x ↦
    if cdfLeft F₁ x (q₀ x) < cdfRight F₁ x (q₀ x) then
      (t - cdfLeft F₁ x (q₀ x)) / (cdfRight F₁ x (q₀ x) - cdfLeft F₁ x (q₀ x))
    else 0
  have hFq₀_meas_ℳ : Measurable[ℳ] (fun x ↦ cdfRight F₁ x (q₀ x)) :=
    @measurable_prod_comp Ω Ω ℝ ℳ ℳ inferInstance _ (measurable_cdfRight hF₁_meas) id _
      (@measurable_id Ω ℳ) hq₀_meas_ℳ
  have hFmq₀_meas_ℳ : Measurable[ℳ] (fun x ↦ cdfLeft F₁ x (q₀ x)) :=
    @measurable_prod_comp Ω Ω ℝ ℳ ℳ inferInstance _ (measurable_cdfLeft hF₁_meas) id _
      (@measurable_id Ω ℳ) hq₀_meas_ℳ
  have hp_meas_ℳ : Measurable[ℳ] p :=
    Measurable.ite (measurableSet_lt hFmq₀_meas_ℳ hFq₀_meas_ℳ)
      (((@measurable_const ℝ Ω _ ℳ t).sub hFmq₀_meas_ℳ).div (hFq₀_meas_ℳ.sub hFmq₀_meas_ℳ))
      (@measurable_const ℝ Ω _ ℳ 0)
  have hp_meas_ℬ : Measurable[ℬ] p := hp_meas_ℳ.mono hℳℬ le_rfl
  have hp_amb : Measurable p := hp_meas_ℬ.mono hℬ le_rfl
  have hp_bdd : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp only [p]
    by_cases hlt : cdfLeft F₁ x (q₀ x) < cdfRight F₁ x (q₀ x)
    · simp only [hlt, ↓reduceIte]
      have hpos : 0 < cdfRight F₁ x (q₀ x) - cdfLeft F₁ x (q₀ x) := sub_pos.mpr hlt
      exact ⟨div_nonneg (sub_nonneg.mpr (hFminus_q₀_le x)) hpos.le,
        (div_le_one hpos).mpr (by linarith [hF_q₀_ge x])⟩
    · simp [hlt]
  have hset_ae : (A ∩ U ⁻¹' Set.Iio t : Set Ω) =ᵐ[μ]
      (A ∩ {x | Y x < q₀ x}) ∪ (A ∩ {x | Y x = q₀ x} ∩ {x | W x < p x}) := by
    filter_upwards [hW_inCube] with x hW01
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_union,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨hxA, hxU⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_trichotomy (Y x) (q₀ x) with hlt | heq | hgt
      · exact Or.inl ⟨hxA, hlt⟩
      · refine Or.inr ⟨⟨hxA, heq⟩, ?_⟩
        dsimp only [U] at hxU
        rw [heq] at hxU
        by_cases hgap : cdfLeft F₁ x (q₀ x) < cdfRight F₁ x (q₀ x)
        · have hpos : 0 < cdfRight F₁ x (q₀ x) - cdfLeft F₁ x (q₀ x) := sub_pos.mpr hgap
          dsimp only [p]; simp only [hgap, ↓reduceIte]
          exact (lt_div_iff₀ hpos).mpr (by linarith)
        · have heq' : cdfLeft F₁ x (q₀ x) = cdfRight F₁ x (q₀ x) :=
            le_antisymm (cdfLeft_le_cdfRight hF₁_mono x (q₀ x)) (not_lt.mp hgap)
          have ht_eq : cdfLeft F₁ x (q₀ x) = t :=
            le_antisymm (hFminus_q₀_le x) (heq' ▸ hF_q₀_ge x)
          rw [← heq', sub_self, mul_zero, add_zero, ht_eq] at hxU
          exact (lt_irrefl t hxU).elim
      · have hle : t ≤ cdfLeft F₁ x (Y x) := cdfQuantile_lt_imp hF₁_bdd hF₁_mono hF₁_one x ht hgt
        have hUge : cdfLeft F₁ x (Y x) ≤ U x := by
          dsimp only [U]
          have := sub_nonneg.mpr (cdfLeft_le_cdfRight hF₁_mono x (Y x))
          nlinarith [hW01.1]
        linarith
    · rcases h with ⟨hxA, hlt⟩ | ⟨⟨hxA, heq⟩, hWp⟩
      · refine ⟨hxA, ?_⟩
        have hFlt : cdfRight F₁ x (Y x) < t := by
          by_contra hge
          have hQle : q₀ x ≤ Y x :=
            (cdfQuantile_le_iff hF₁_bdd hF₁_mono hF₁_one x ht (hY_bdd x)).mpr (not_lt.mp hge)
          linarith
        have hUle : U x ≤ cdfRight F₁ x (Y x) := by
          dsimp only [U]
          have := sub_nonneg.mpr (cdfLeft_le_cdfRight hF₁_mono x (Y x))
          nlinarith [hW01.2]
        linarith
      · refine ⟨hxA, ?_⟩
        dsimp only [U]; rw [heq]
        by_cases hgap : cdfLeft F₁ x (q₀ x) < cdfRight F₁ x (q₀ x)
        · have hpos : 0 < cdfRight F₁ x (q₀ x) - cdfLeft F₁ x (q₀ x) := sub_pos.mpr hgap
          dsimp only [p] at hWp; simp only [hgap, ↓reduceIte] at hWp
          have hmul := (lt_div_iff₀ hpos).mp hWp
          linarith
        · dsimp only [p] at hWp; simp only [hgap, ↓reduceIte] at hWp
          linarith [hW01.1]
  have hdisj : Disjoint (A ∩ {x | Y x < q₀ x}) (A ∩ {x | Y x = q₀ x} ∩ {x | W x < p x}) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ ne_of_lt h1.2 h2.1.2
  have hmeas2 : MeasurableSet (A ∩ {x | Y x = q₀ x} ∩ {x | W x < p x}) :=
    (hA_amb.inter (measurableSet_eq_fun hY_amb hq₀_amb)).inter (measurableSet_lt hW_amb hp_amb)
  have hreal_split : μ.real (A ∩ U ⁻¹' Set.Iio t) =
      μ.real (A ∩ {x | Y x < q₀ x}) + μ.real (A ∩ {x | Y x = q₀ x} ∩ {x | W x < p x}) := by
    rw [Measure.real_def, measure_congr hset_ae, measure_union hdisj hmeas2,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← Measure.real_def, ← Measure.real_def]
  have hterm1 : μ.real (A ∩ {x | Y x < q₀ x}) = ∫ x in A, cdfLeft F₁ x (q₀ x) ∂μ := by
    have h1 := cond_indicator_lt_eq hℳℬ hℬ hY_amb hF₁_meas hF₁_ae hF₁_bdd hF₁_mono
      q₀ (fun _ ↦ (1 : ℝ)) A hq₀_meas_ℬ measurable_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hA
    simp only [one_mul] at h1
    rw [← h1, setIntegral_indicator (measurableSet_lt hY_amb hq₀_amb)]
    simp
  have hterm2 : μ.real (A ∩ {x | Y x = q₀ x} ∩ {x | W x < p x}) =
      ∫ x in A, p x * (cdfRight F₁ x (q₀ x) - cdfLeft F₁ x (q₀ x)) ∂μ := by
    have hBY_le : ℬ ⊔ MeasurableSpace.comap Y inferInstance ≤ mΩ :=
      sup_le hℬ (hY_amb.comap_le)
    have hY_BY : Measurable[ℬ ⊔ MeasurableSpace.comap Y inferInstance] Y :=
      (Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
    have hq₀_BY : Measurable[ℬ ⊔ MeasurableSpace.comap Y inferInstance] q₀ :=
      hq₀_meas_ℬ.mono le_sup_left le_rfl
    have hE_BY : MeasurableSet[ℬ ⊔ MeasurableSpace.comap Y inferInstance]
        (A ∩ {x | Y x = q₀ x}) :=
      ((le_sup_left : ℬ ≤ ℬ ⊔ MeasurableSpace.comap Y inferInstance) A hA).inter
        (measurableSet_eq_fun hY_BY hq₀_BY)
    have hp_BY : Measurable[ℬ ⊔ MeasurableSpace.comap Y inferInstance] p :=
      hp_meas_ℬ.mono le_sup_left le_rfl
    rw [measure_real_inter_lt_of_indep hBY_le hW_amb hW_dist hW_indep hp_BY hp_bdd hE_BY]
    have hEq_ind : ∫ x in A ∩ {x | Y x = q₀ x}, p x ∂μ =
        ∫ x in A, p x * ({x | Y x ≤ q₀ x}).indicator (1 : Ω → ℝ) x ∂μ -
          ∫ x in A, p x * ({x | Y x < q₀ x}).indicator (1 : Ω → ℝ) x ∂μ := by
      have hInt_le : Integrable (fun x ↦ p x * ({x | Y x ≤ q₀ x}).indicator (1 : Ω → ℝ) x) μ :=
        Integrable.of_bound
          (hp_amb.mul (measurable_const.indicator
            (measurableSet_le hY_amb hq₀_amb))).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_bdd x).1]
            by_cases hx : Y x ≤ q₀ x <;> simp [hx, (hp_bdd x).2])
      have hInt_lt : Integrable (fun x ↦ p x * ({x | Y x < q₀ x}).indicator (1 : Ω → ℝ) x) μ :=
        Integrable.of_bound
          (hp_amb.mul (measurable_const.indicator
            (measurableSet_lt hY_amb hq₀_amb))).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_bdd x).1]
            by_cases hx : Y x < q₀ x <;> simp [hx, (hp_bdd x).2])
      rw [← integral_sub hInt_le.integrableOn hInt_lt.integrableOn,
        ← setIntegral_indicator (measurableSet_eq_fun hY_amb hq₀_amb)]
      refine setIntegral_congr_fun hA_amb fun x _ ↦ ?_
      rcases lt_trichotomy (Y x) (q₀ x) with hlt | heq | hgt
      · simp [hlt, hlt.le, ne_of_lt hlt]
      · simp [heq]
      · simp [not_lt.mpr hgt.le, not_le.mpr hgt, ne_of_gt hgt]
    rw [hEq_ind,
      cond_indicator_le_eq hℳℬ hℬ hY_amb hF₁_meas hF₁_ae hF₁_bdd hF₁_mono
        q₀ p A hq₀_meas_ℬ hp_meas_ℬ hp_bdd hA,
      cond_indicator_lt_eq hℳℬ hℬ hY_amb hF₁_meas hF₁_ae hF₁_bdd hF₁_mono
        q₀ p A hq₀_meas_ℬ hp_meas_ℬ hp_bdd hA]
    have hInt_pF : Integrable (fun x ↦ p x * cdfRight F₁ x (q₀ x)) μ :=
      Integrable.of_bound
        (hp_amb.mul (hFq₀_meas_ℳ.mono hℳ le_rfl)).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_bdd x).1,
            abs_of_nonneg (cdfRight_bdd hF₁_bdd x (q₀ x)).1]
          nlinarith [(hp_bdd x).1, (hp_bdd x).2, (cdfRight_bdd hF₁_bdd x (q₀ x)).1,
            (cdfRight_bdd hF₁_bdd x (q₀ x)).2])
    have hInt_pFm : Integrable (fun x ↦ p x * cdfLeft F₁ x (q₀ x)) μ :=
      Integrable.of_bound
        (hp_amb.mul (hFmq₀_meas_ℳ.mono hℳ le_rfl)).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_bdd x).1,
            abs_of_nonneg (cdfLeft_bdd hF₁_bdd x (q₀ x)).1]
          nlinarith [(hp_bdd x).1, (hp_bdd x).2, (cdfLeft_bdd hF₁_bdd x (q₀ x)).1,
            (cdfLeft_bdd hF₁_bdd x (q₀ x)).2])
    rw [← integral_sub hInt_pF.integrableOn hInt_pFm.integrableOn]
    refine setIntegral_congr_fun hA_amb fun x _ ↦ by ring
  have hInt_Fm : Integrable (fun x ↦ cdfLeft F₁ x (q₀ x)) μ :=
    Integrable.of_bound (hFmq₀_meas_ℳ.mono hℳ le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdfLeft_bdd hF₁_bdd x (q₀ x)).1]
        exact (cdfLeft_bdd hF₁_bdd x (q₀ x)).2)
  have hInt_pd : Integrable (fun x ↦ p x * (cdfRight F₁ x (q₀ x) - cdfLeft F₁ x (q₀ x))) μ :=
    Integrable.of_bound
      (hp_amb.mul ((hFq₀_meas_ℳ.mono hℳ le_rfl).sub
        (hFmq₀_meas_ℳ.mono hℳ le_rfl))).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        have hdn : 0 ≤ cdfRight F₁ x (q₀ x) - cdfLeft F₁ x (q₀ x) :=
          sub_nonneg.mpr (cdfLeft_le_cdfRight hF₁_mono x (q₀ x))
        have hd1 : cdfRight F₁ x (q₀ x) - cdfLeft F₁ x (q₀ x) ≤ 1 := by
          linarith [(cdfRight_bdd hF₁_bdd x (q₀ x)).2, (cdfLeft_bdd hF₁_bdd x (q₀ x)).1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_bdd x).1, abs_of_nonneg hdn]
        nlinarith [(hp_bdd x).1, (hp_bdd x).2, hdn, hd1])
  have hreal_eq : μ.real (A ∩ U ⁻¹' Set.Iio t) = t * μ.real A := by
    rw [hreal_split, hterm1, hterm2, ← integral_add hInt_Fm.integrableOn hInt_pd.integrableOn]
    have hconst : Set.EqOn
        (fun x ↦ cdfLeft F₁ x (q₀ x) + p x * (cdfRight F₁ x (q₀ x) - cdfLeft F₁ x (q₀ x)))
        (fun _ ↦ t) A := fun x _ ↦ by
      dsimp only [p]
      by_cases hgap : cdfLeft F₁ x (q₀ x) < cdfRight F₁ x (q₀ x)
      · simp only [hgap, ↓reduceIte]
        have hne : cdfRight F₁ x (q₀ x) - cdfLeft F₁ x (q₀ x) ≠ 0 := (sub_pos.mpr hgap).ne'
        rw [div_mul_cancel₀ _ hne]; ring
      · simp only [hgap, ↓reduceIte, zero_mul, add_zero]
        have heq' : cdfLeft F₁ x (q₀ x) = cdfRight F₁ x (q₀ x) :=
          le_antisymm (cdfLeft_le_cdfRight hF₁_mono x (q₀ x)) (not_lt.mp hgap)
        exact le_antisymm (hFminus_q₀_le x) (heq' ▸ hF_q₀_ge x)
    rw [setIntegral_congr_fun hA_amb hconst, setIntegral_const, smul_eq_mul, mul_comm]
  have h1 : (μ (A ∩ U ⁻¹' Set.Iio t)).toReal = (ENNReal.ofReal t * μ A).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1, ← Measure.real_def, ← Measure.real_def]
    exact hreal_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp h1

/-- **Conditional Distributional Transform**: given a `[0, 1]`-valued `ℒ`-measurable random
variable `Y`, an independent uniform `W` (independent of `ℬ ⊔ comap Y`), and an `ℳ`-measurable
version of the conditional CDF `μ[1_{Y ≤ q} | ℬ]` for every `q : ℚ` (with `ℳ ≤ ℬ ≤ ℒ`), there
exist an `ℒ`-measurable uniform variable `U` independent of `ℬ` and an `ℳ ⊗ borel ℝ`-measurable
quantile map `Q : Ω → ℝ → ℝ` satisfying `Y =ᵐ[μ] fun x ↦ Q x (U x)`. -/
theorem exists_distributional_transform {Ω : Type*}
    {ℳ ℬ ℒ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hℳℬ : ℳ ≤ ℬ) (hℬℒ : ℬ ≤ ℒ) (hℒ : ℒ ≤ mΩ)
    {Y W : Ω → ℝ} (hY_meas : Measurable[ℒ] Y) (hY_bdd : ∀ x, Y x ∈ Set.Icc (0 : ℝ) 1)
    (hW_meas : Measurable[ℒ] W) (hW_dist : μ.map W = unitIntervalMeasure)
    (hW_indep : Indep (MeasurableSpace.comap W inferInstance)
      (ℬ ⊔ MeasurableSpace.comap Y inferInstance) μ)
    (hCDF : ∀ q : ℚ, ∃ F₀ : Ω → ℝ, Measurable[ℳ] F₀ ∧
      F₀ =ᵐ[μ] μ[(Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : Ω → ℝ) | ℬ]) :
    ∃ (U : Ω → ℝ) (Q : Ω → ℝ → ℝ),
      Measurable[ℒ] U ∧
      μ.map U = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap U inferInstance) ℬ μ ∧
      Measurable[@Prod.instMeasurableSpace _ _ ℳ inferInstance] (Function.uncurry Q) ∧
      Y =ᵐ[μ] fun x ↦ Q x (U x) := by
  have hℬ : ℬ ≤ mΩ := hℬℒ.trans hℒ
  have hY_amb : Measurable Y := hY_meas.mono hℒ le_rfl
  have hW_amb : Measurable W := hW_meas.mono hℒ le_rfl
  obtain ⟨F₁, hF₁_meas, hF₁_ae, hF₁_bdd, hF₁_mono, hF₁_neg, hF₁_one⟩ :=
    exists_clean_condCDF hℬℒ hℒ hY_meas hY_bdd hCDF
  let U : Ω → ℝ := fun x ↦
    cdfLeft F₁ x (Y x) + W x * (cdfRight F₁ x (Y x) - cdfLeft F₁ x (Y x))
  let Q : Ω → ℝ → ℝ := cdfQuantile F₁
  have hFY_meas : Measurable[ℒ] (fun x ↦ cdfRight F₁ x (Y x)) :=
    @measurable_prod_comp Ω Ω ℝ ℒ ℳ inferInstance _ (measurable_cdfRight hF₁_meas) id _
      ((@measurable_id Ω ℳ).mono (hℳℬ.trans hℬℒ) le_rfl) hY_meas
  have hFminusY_meas : Measurable[ℒ] (fun x ↦ cdfLeft F₁ x (Y x)) :=
    @measurable_prod_comp Ω Ω ℝ ℒ ℳ inferInstance _ (measurable_cdfLeft hF₁_meas) id _
      ((@measurable_id Ω ℳ).mono (hℳℬ.trans hℬℒ) le_rfl) hY_meas
  have hU_meas : Measurable[ℒ] U :=
    hFminusY_meas.add (hW_meas.mul (hFY_meas.sub hFminusY_meas))
  have hU_amb : Measurable U := hU_meas.mono hℒ le_rfl
  have hQ_meas : Measurable[@Prod.instMeasurableSpace _ _ ℳ inferInstance] (Function.uncurry Q) :=
    measurable_cdfQuantile hF₁_meas
  have hU_key : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ A : Set Ω, MeasurableSet[ℬ] A →
      μ (A ∩ U ⁻¹' Set.Iio t) = ENNReal.ofReal t * μ A := fun {t} ht A hA ↦
    transform_inter_Iio_Icc hℳℬ hℬ hY_amb hY_bdd hW_amb hW_dist hW_indep
      hF₁_meas hF₁_ae hF₁_bdd hF₁_mono hF₁_neg hF₁_one ht A hA
  have hU_all : ∀ (t : ℝ) (A : Set Ω), MeasurableSet[ℬ] A →
      μ (A ∩ U ⁻¹' Set.Iio t) = unitIntervalMeasure (Set.Iio t) * μ A := fun t A hA ↦ by
    by_cases ht0 : t ≤ 0
    · have h0 : unitIntervalMeasure (Set.Iio t) = 0 := by
        rw [unitIntervalMeasure_Iio (ht0.trans zero_le_one), ENNReal.ofReal_of_nonpos ht0]
      rw [h0, zero_mul]
      have hsub : A ∩ U ⁻¹' Set.Iio t ⊆ A ∩ U ⁻¹' Set.Iio 0 :=
        Set.inter_subset_inter_right A (Set.preimage_mono (Set.Iio_subset_Iio ht0))
      have hzero : μ (A ∩ U ⁻¹' Set.Iio 0) = 0 := by
        simpa using hU_key ⟨le_rfl, zero_le_one⟩ A hA
      exact measure_mono_null hsub hzero
    · push Not at ht0
      by_cases ht1 : t ≤ 1
      · rw [hU_key ⟨ht0.le, ht1⟩ A hA, unitIntervalMeasure_Iio ht1]
      · push Not at ht1
        have hI1 : unitIntervalMeasure (Set.Iio t) = 1 := by
          have hle : unitIntervalMeasure (Set.Iio 1) ≤ unitIntervalMeasure (Set.Iio t) :=
            measure_mono (Set.Iio_subset_Iio ht1.le)
          rw [unitIntervalMeasure_Iio le_rfl, ENNReal.ofReal_one] at hle
          exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hle
        rw [hI1, one_mul]
        have hge : μ A ≤ μ (A ∩ U ⁻¹' Set.Iio t) := by
          have h1 := hU_key ⟨zero_le_one, le_rfl⟩ A hA
          rw [ENNReal.ofReal_one, one_mul] at h1
          rw [← h1]
          exact measure_mono (Set.inter_subset_inter_right A
            (Set.preimage_mono (Set.Iio_subset_Iio ht1.le)))
        exact le_antisymm (measure_mono Set.inter_subset_left) hge
  have hU_dist : μ.map U = unitIntervalMeasure := by
    refine ext_of_generate_finite (Set.range Set.Iio)
      ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iio ℝ)) isPiSystem_Iio ?_ ?_
    · rintro _ ⟨t, rfl⟩
      rw [Measure.map_apply hU_amb measurableSet_Iio]
      simpa using hU_all t Set.univ MeasurableSet.univ
    · rw [Measure.map_apply hU_amb MeasurableSet.univ, Set.preimage_univ,
        measure_univ, measure_univ]
  have hU_indep : Indep (MeasurableSpace.comap U inferInstance) ℬ μ := by
    have hgenU : MeasurableSpace.comap U inferInstance =
        MeasurableSpace.generateFrom ((fun s ↦ U ⁻¹' s) '' Set.range Set.Iio) := by
      rw [← MeasurableSpace.comap_generateFrom, ← borel_eq_generateFrom_Iio ℝ,
        ← BorelSpace.measurable_eq (α := ℝ)]
    have hpiU : IsPiSystem ((fun s ↦ U ⁻¹' s) '' Set.range Set.Iio) :=
      isPiSystem_Iio.comap U
    have hgenB : ℬ = MeasurableSpace.generateFrom {A | MeasurableSet[ℬ] A} :=
      (@MeasurableSpace.generateFrom_measurableSet Ω ℬ).symm
    have hpiB : IsPiSystem {A | MeasurableSet[ℬ] A} := fun s hs t ht _ ↦ hs.inter ht
    refine IndepSets.indep (m1 := MeasurableSpace.comap U inferInstance) (m2 := ℬ)
      hU_amb.comap_le hℬ hpiU hpiB hgenU hgenB ?_
    rw [IndepSets_iff]
    rintro _ _ ⟨_, ⟨t, rfl⟩, rfl⟩ hA
    rw [Set.inter_comm, hU_all t _ hA, ← hU_dist, Measure.map_apply hU_amb measurableSet_Iio]
  have hW_inCube : ∀ᵐ x ∂μ, W x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [ae_iff]
    have : {x | ¬ W x ∈ Set.Ico (0 : ℝ) 1} = W ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ := rfl
    rw [this, ← Measure.map_apply hW_amb measurableSet_Ico.compl, hW_dist,
      unitIntervalMeasure_Ico_compl]
  have hY_eq : Y =ᵐ[μ] fun x ↦ Q x (U x) := by
    have hnull_q : ∀ q : ℚ, μ {x | U x = F₁ q x} = 0 := fun q ↦
      measure_eq_zero_of_indep_uniform hℬ hU_amb hU_dist hU_indep
        ((hF₁_meas q).mono hℳℬ le_rfl)
    have hU_ne_F1 : ∀ᵐ x ∂μ, ∀ q : ℚ, U x ≠ F₁ q x :=
      ae_all_iff.mpr fun q ↦ by rw [ae_iff]; simpa using hnull_q q
    filter_upwards [hW_inCube, hU_ne_F1] with x hW01 hne
    have hU_Icc : U x ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [U]
      have hgap : 0 ≤ cdfRight F₁ x (Y x) - cdfLeft F₁ x (Y x) :=
        sub_nonneg.mpr (cdfLeft_le_cdfRight hF₁_mono x (Y x))
      refine ⟨by nlinarith [(cdfLeft_bdd hF₁_bdd x (Y x)).1, hW01.1],
        by nlinarith [(cdfRight_bdd hF₁_bdd x (Y x)).2, hW01.2]⟩
    have hU_le_F : U x ≤ cdfRight F₁ x (Y x) := by
      dsimp only [U]
      have hgap : 0 ≤ cdfRight F₁ x (Y x) - cdfLeft F₁ x (Y x) :=
        sub_nonneg.mpr (cdfLeft_le_cdfRight hF₁_mono x (Y x))
      nlinarith [hW01.2]
    have hQ_le : Q x (U x) ≤ Y x :=
      (cdfQuantile_le_iff hF₁_bdd hF₁_mono hF₁_one x hU_Icc (hY_bdd x)).mpr hU_le_F
    refine le_antisymm ?_ hQ_le
    by_contra hlt
    push Not at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have h1 : U x ≤ F₁ q x := cdfQuantile_lt_rat hF₁_mono hF₁_one x (U x) q hU_Icc.2 hq1
    have h2 : F₁ q x ≤ cdfLeft F₁ x (Y x) := cdfLeft_ge_rat hF₁_bdd hF₁_mono x (Y x) q hq2
    have h3 : cdfLeft F₁ x (Y x) ≤ U x := by
      dsimp only [U]
      have hgap : 0 ≤ cdfRight F₁ x (Y x) - cdfLeft F₁ x (Y x) :=
        sub_nonneg.mpr (cdfLeft_le_cdfRight hF₁_mono x (Y x))
      nlinarith [hW01.1]
    exact hne q (le_antisymm h1 (h2.trans h3))
  exact ⟨U, Q, hU_meas, hU_dist, hU_indep, hQ_meas, hY_eq⟩

end TauCeti.UniformHypergraph
